import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128682__k13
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
def AC {R} (u:Bool) (pool:List (Wire R)) (v:Wire R):Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u:Bool) (pool xs:List (Wire R)) := ∀ a ∈ xs,AC u pool a
def Reach {R} (u:Bool) (roots:List (Wire R)):Nat → List (Wire R) → Prop
  | 0,b=>b = roots
  | p + 1,c => ∃ (op:Bool) (bank:List (Wire R)) (a b:Wire R),Reach u roots p bank ∧ AC u bank a ∧
      AC u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots:List (Wire R)}:Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots:List (Wire R)} {p bank a b} (op:Bool) (h:Reach u roots p bank)
    (ha:AC u bank a) (hb:AC u bank b):Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots:List (Wire R)} {motive:∀ p bank,Reach u roots p bank → Prop}
    (start:motive 0 roots Reach.start)
    (two:∀ {p bank a b} (op:Bool) (h:Reach u roots p bank) (ha:AC u bank a)
      (hb:AC u bank b),motive p bank h →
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
theorem AT {R u} {bank:List (Wire R)} {a} (hu:u = true) (h:AC u bank a):AC u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (AZ h))
  · exact Or.inl h
theorem Ba {R} {a b:Wire R} (op) (h:Constant a) (g:Constant b):Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem Bc {R u} (op) {a b:Wire R} {bank}
    (h:Constant a ∨ Constant b) (ha:AC u bank a) (hb:AC u bank b):AC u bank (combine op a b):=by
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
theorem AM {R u} {bank v} (w:Wire R) (h:AC u bank v):AC u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem CK {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
    (ha:AC u bank a) (hb:AC u bank b) :
    ∃ q next,Reach u roots q next ∧ AC u next (combine op a b) ∧
      (∀ v,AC u bank v → AC u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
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
theorem Bb {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:AC u bank a) (hb:AC u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ AC u bank x ∧ AC u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases AI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,AT hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,AT hu ha,hb,cost_inv a,rfl⟩
theorem CD {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:AC u bank a) (hb:AC u bank b) :
    ∃ q next,Reach u roots q next ∧ AC u next (comb d a b) ∧
      (∀ v,AC u bank v → AC u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=Bb hd ha hb
  rw [e,← cx,← cy]
  exact CK roots op hp hx hy
theorem mem_kept {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ kept k a xs):x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem BK {R u} {goal:Wire R} (nc:¬Constant goal) {s ws}
    (h:Run u goal s ws) (roots:List (Wire R)) {p bank}
    (hp:Reach u roots p bank) (hs:supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ AC u next goal ∧ q + mass ws ≤ p + s:=by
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
theorem Ac {u} {bank:List (Wire Row)} {a} (h:AC u bank a) :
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
    (h:Reach u (roots.map observe) p bank) (hit:AC u bank (observe T)) :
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
  ∀ p bank,Reach u (roots.map observe) p bank → AC u bank (observe T) → L ≤ p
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
def AE {R S:Type} (rows:S → R) (a:Wire R):Wire S:=fun r=>a (rows r)
theorem Bi {R S:Type} (rows:S → R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (AE rows) = kept k (AE rows a) (ws.map (AE rows)):=by cases k <;> rfl
theorem Au {R S:Type} (rows:S → R) (d) (a b:Wire R) :
    AE rows (comb d a b) = comb d (AE rows a) (AE rows b):=by unfold comb; split_ifs <;> rfl
theorem Br {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
    Run u (AE rows goal) s (ws.map (AE rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,Bi,Au] at ih ⊢; exact Run.two op hd ka kb ih
theorem BJ {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
    (nc:¬Constant (AE rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (AE rows)))
    (hl:∀ q bs,Reach u roots q bs → AC u bs (AE rows goal) → L ≤ q) :
    L + mass (ws.map (AE rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=BK nc (Br rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def Ag (u:Bool) (R:List Nat) (T:Nat) (s:SliceD):Prop :=
  (∃ (f:Row → Row) (roots:List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,AC u (roots.map observe) (AE f (observe a))) ∧
    ¬Constant (AE f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → AC u bank (AE f (observe (W T))) → s.2.1 ≤ p) ∧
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
abbrev RF (f:Row → Row) (v:Nat):Wire Row:=AE f (observe (W v))
def PS (u:Bool) (f:Row → Row) (bank:List (Wire Row)) (P:List Nat):Prop := ∀ v ∈ P,AC u bank (RF f v)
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
    (h:av u d P v = true):AC u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := AT hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f:Row → Row} {roots bank p P} (o a b:Nat) (ho:opOK u o = true) (hr:Reach u roots p bank) (hP:PS u f bank P)
    (ha:AC u bank (RF f a)) (hb:AC u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ AC u next (RF f (nb o a b)) ∧ ∀ v,AC u bank v → AC u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn:RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,Au]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=Bb (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>AM _ (hP v hv),?_,fun v hv=>AM _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f:Row → Row} {bank P} (hP:PS u f bank P) (i:Nat):AC u bank (RF f (P.getD i 0)):=by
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
    AC u bank (RF f v):=by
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
      (∀ v ∈ l,AC u bank (RF f v)) ∧ acc + sumc d l = s0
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
    ((kidW rest a b z ka kb).map observe).map (AE f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u:Bool) (_R:List Nat) (T:Nat) (c:CutV):Prop :=
  ∃ (f:Row → Row) (roots:List Sig) (bank:List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (AE f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → AC u bank (AE f (observe (W T))) → c.2.1 ≤ p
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
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ AC u bank' (RF f (nb o a b)) ∧
        (∀ v,AC u bank v → AC u bank' v) ∧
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
    have supp:supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (AE f)):=by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb':∀ v ∈ kept kb (RF f b) (rest.map (RF f)),AC u bank' v:=by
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
theorem AD {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB:baseOK T R E = true) (ht:TabsP u R T t)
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
  have hs:∀ a ∈ rootsW R,AC true ((rootsW R').map observe) (AE f (observe a)):=by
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
      have av:AC true ((rootsW R').map observe) (observe (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:AE f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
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
  have e:AE f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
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
      change AC true bank (inv (observe (W G))) at ha
      have hh:=AT rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
theorem Bq {R T d k vs fl} (h:Ag true R T (d,k,vs,fl)) :
    LowN true R T k:=by
  obtain ⟨⟨f,roots,_,hs,_,hlo⟩,_⟩:=h
  intro p bank hp ha
  have liftAvailable {src dst} (h:∀ a ∈ src,AC true dst (AE f a)) {a}
      (ha:AC true src a):AC true dst (AE f a):=by
    rcases ha with h1 | ⟨b,rfl⟩ | ⟨_,h1⟩
    · exact h a h1
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · have hi:=AT rfl (h (inv a) h1)
      change AC true dst (inv (inv (AE f a))) at hi
      rwa [inv_inv'] at hi
  have liftReach:∀ q ws,Reach true ((rootsW R).map observe) q ws →
      ∃ dst,Reach true (roots.map observe) q dst ∧
        ∀ a ∈ ws,AC true dst (AE f a):=by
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
      · have eq:AE f (combine op a b) = combine op (AE f a) (AE f b):=by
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
def PX (radix len b n:Nat) (ws:List Nat):Nat × PackedIx :=
  (radix,WX len b n ws)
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
theorem AB (z b):Index.flatten (cutIndex z b) = (Index.flatten b).map (mkCut true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [cutIndex,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:PackedIx:=WX 496 18446744073709551616 32 [0xfff0fff0fff00000ffcc0000ffcc0000ffaa0000ffaa0000ff00ff00ff000000ff000000ff000000fcfc0000fcfc0000f2f2fafaf2f20000f0f0f0f0f0f00000f0f00000f0f00000f000f000f0000000eeee0000eeee0000ccccffffcccc0000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000aa00ff00ff000000aa00aa00aa000000a0a0f0f0f0f00000a0a0aaaaaaaa0000a0a0a0a0a0a00000a0a00000a0a00000888888888888000050505050505000002222ffff222200002222aaaa2222000022222222222200000aaa0aaa0aaa00000a0aaaaaaaaa00000a0a0a0a0a0a000000f0000000f000000000ffff0000,0xff00aa00ff00aa00ff000000ff000000ff00000000000000fc00fc00fc00fc00fa00fa00fa00fa00f800f800f800f800f400f400f400f400f300f000f300f000f0f0f0f0f0f0f000f0f0f000f0f0f000f000f000f000f000eeeeee00eeeeee00ee00ee00ee00ee00ec00ec00ec00ec00ea00ea00ea00ea00e0e0e000e0e0e000cc00cc00cc00cc00c400c400c400c400ae00ae00ae00ae00aaaaaaaaaaaaaa00aaaaaa00aaaaaa00aa00aa00aa00aa00a0a0a0a0a0a0a00050005000500050004444440044444400330030003300300033000000330000000f002200ff0022000e0e0e000e0e0e000c000c000c000c000a000a000a000a0000ffff00000000,0xace0ace0ace0ace0aaa0aaa0aaa0aaa0aaa00000aaa00000a2a0a2a0a2a0a2a0a0e0a0e0a0e0a0e0a0affff0a0a0a0a0a0affaa0a0affaa0a0aff0aff0aff0a0a0aff0a0a0aff0a0a0aff000a0aff000a0aaaaaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0aaaaa0000aaaa0a0aaa0a0a0aaa0a0a0a2222aaaa22220a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0202aaaa22220a0a00aa00aa00aa0a0a0000ffff00000a0a0000aaaaaaaa0a0a0000aaaa00000a0a00000a0a0000084c084c084c084c020222220202222200ffff0000ffff0000ff00ff0000000000ff00fc00ff00fc00ff00f000ff00f000ff00ee00ff00ee00ff00cc00ff00cc,0x11110000111100000fff00000fff00000ffa0ffa0ffa0ffa0ff00ff00ff00ff00faa0faa0faa0faa0f0fffff000000000f0fccccffffcccc0f0fcccc0f0fcccc0f0fafaf0000aaaa0f0f2222ffff22220f0f0f0f000000000f0f0c0c0f0f0c0c0f0f0000ffff00000f0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f080f080f080f080f040f040f040f040f00ff00ff00ff000f00ff000f00ff000f002200ff0022000f000f000f000f000e0e0e0e0e0e0e0e0e0a0e0a0e0a0e0a0ccc0ccc0ccc0ccc0cae0cae0cae0cae0c4c0c4c0c4c0c4c0c0ccccc0000cccc0c0c0c0c0c0c0c0c0afa0afa0afa0afa,0x550055005500550050f0f0f050f0f0f050f050f050f050f050dc50dc50dc50dc5050f0f0f0f0f0f05050f0f05050f0f05050d0d05050d0d050505050505050504f444f444f444f444c4c4c4c4c4c4c4c484848484848484844f444f444f444f44444cccc4444cccc44444444444444443f2a3f2a3f2a3f2a33333300333333003333303033333030333322223333222233330000333300003330333033303330332233223322332232fa32fa32fa32fa323232323232323230f030f030f030f030303030303030302f2f22222f2f22222f222f222f222f222a2a2a2a2a2a2a2a22a222a222a222a2222222222222222220202222202022221212121212121212,0x7722772277227722727272727272727270707070707070705fff5fff000000005fff00005fff00005fff0000000000005f5fffff000000005f5fa0a05f5fa0a05f5f5f5f000000005f5f0000ffff00005f5f00005f5f00005f5f0000000000005f505f505f505f505f4c5f4c5f4c5f4c5f00ff00ff00ff005f00ff005f00ff005f005f005f005f005d0c5d0c5d0c5d0c5a5af0f05a5af0f05a5a5a5a5a5a5a5a55ff000055ff000055f055f055f055f0555a555a555a555a5555ffff000000005555f0f0f5f5f0f05555ccccffffcccc55555500555555005555444455554444555500005555000055505550555055505500ff00ff00ff005500ff005500ff00,0xa0a0ffff00000000a0a0ffa0a0a0ffa0a0a0ff00ff00ff00a0a0ff00a0a0ff00a0a0aaaaaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa0a0aaa0aaa0aaa0a0a0aa00aa00aa00a0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a000a0a0a000a0a0a00000ffff0000a0a00000f0f0f0f0a0a00000aaaaaaaaa0a00000aaaa0000a0a00000a0a0a0a0a0a00000a0a00000a0a0000000000000a000ff00ff00ff00a000ff00a000ff00a000aa00a000aa00a000a000a000a0008f888f888f888f888c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a88f888f888f888f888cc88cc88cc88cc88c888c888c888c888888888888888887770777077707770,0xaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0aaaaa0a0a00000000aaaa02020a0a0202aaaa00fa00fa00faaaaa00aaaaaa00aaaaaa00aa00aa00aaaaaa0000ffaa0000aaaa0000fafa0000aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa000000000000aaa2aaa2aaa2aaa2aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa0a0a0aaa0a0a0aaa0a0a0a0a0a0a0aaa00ff00aa00ff00aa00aa00aa00aa00aa000000aa000000a8a8a8a8a8a8a8a8a8a88888a8a88888a0ff0000a0ff0000a0f0a0f0a0f0a0f0a0f000f0a0f000f0a0eca0eca0eca0eca0aaa0aaa0aaa0aaa0aa00aaa0aa00aaa0aa0000a0aa0000a0a0ffffa0a0a0a0,0xafaf0f0f00000000afaaafaaafaaafaaafaa0f00afaa0f00afa0afa0afa0afa0af0f0000af0f0000af00af00af00af00af000f00af000f00aeaeaeaeaeaeaeaeae0cae0cae0cae0caaffaaaaaaffaaaaaafaaafaaafaaafaaaeeaaeeaaeeaaeeaaaeaaaeaaaeaaaeaaaaffaaffaaffaaaaaaffaaaaaaffaaaaaaff00ff00ff00aaaafafafafafafaaaaaf0f0f0f0f0f0aaaaeeeeaaaaeeeeaaaaaafaaaaaaafaaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0aaaaa0a000000000aaaaa000a000a000aaaa8888aaaa8888aaaa888888888888aaaa2222aaaa2222aaaa222222222222aaaa222200002222aaaa0f0a0f0a0f0a,0xeac0eac0eac0eac0e0e0e0e0e0e0e0e0dfdfccccdfdfccccddddccccddddccccdc50dc50dc50dc50d5c0d5c0d5c0d5c0cfcfccccffffcccccfcfcccccfcfcccccecececececececece0ace0ace0ace0accffccfcccffccfcccfcccfcccfcccfccceecceecceecceeccccccccccccccccccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc44cc44cc44cc44cc0ccc0ccc0ccc0ccc08cc08cc08cc08cc00cc00cc00cc00c8c8c8c8c8c8c8c8c888c888c888c888c4c4c4c4c4c4c4c4c0eac0eac0eac0eac0c0cccc0000ccccc0c0c0c0c0c0c0c0bbbbaaaabbbbaaaabbb0bbb0bbb0bbb0b2b2b2b2b2b2b2b2b0b0b0b0b0b0b0b0afaf0f0faaaa0000,0xf0f0d0d05050d0d0f0f0ccccffffccccf0f0cccc0000ccccf0f0aaaaf0f0aaaaf0f0a0a0a0a0a0a0f0f0a000a000a000f0f05050f0f05050f0f0505050505050f0f02222ffff2222f0f000f0f0f000f0f0f00000ffff0000f0f00000f0f0f0f0f0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f050f050f050f050f030f030f030f030f000ff00ff00ff00f000f000f000f000f0000000f0000000eeeeeeeeeeeeeeeeeeeeee00eeeeee00eeeecccceeeecccceeee00eeeeee00eeeeee0000eeee0000eeaaeeaaeeaaeeaaee00eeeeee00eeeeececececececececececccccececcccceca0eca0eca0eca0eaeaeaeaeaeaeaea,0xfaaaf000faaaf000fa50fa50fa50fa50fa32fa32fa32fa32fa0afa0afa0afa0afa00fa00fa00fa00f8f8f8f8f8f8f8f8f888f888f888f888f5f5f5f500000000f5f50000f5f50000f5f5000055550000f5f0f5f0f5f0f5f0f5c4f5c4f5c4f5c4f5a0f5a0f5a0f5a0f500f500f500f500f4f4f4f4f4f4f4f4f444f444f444f444f3f3f0f0f3f3f0f0f3a2f3a2f3a2f3a2f2f2f2f2f2f2f2f2f2f22222f2f22222f0ffc0ccf0ffc0ccf0ff0000f0ff0000f0fcf0fcf0fcf0fcf0faf0faf0faf0faf0f4f0f4f0f4f0f4f0f0ffff00000000f0f0fff0fff0fff0f0f0ff00ff00ff00f0f0fafa0000aaaaf0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f000f0f0f000,0xff0cff0cff0cff0cff0aff0aff0aff0aff0a0a0a0a0a0a0aff00fff0ff00fff0ff00ffeeff00ffeeff00ff00ff00ff00ff00ff0000000000ff00f0f0f0f0f0f0ff00cc00ff00cc00ff00aa00ff00aa00ff00a0a0a0a0a0a0ff000f00ff000f00ff000000ff000000ff00000000000000fefefefefefefefefdfdccccfdfdccccfdecfdecfdecfdecfcfcfcfcfcfcfcfcfcfcccccffffccccfcfcccccfcfcccccfcf0fcf0fcf0fcf0fcccfcccfcccfcccfafafafafafafafafafaf2f2fafaf2f2fafaf0f0fafaf0f0fafaf0f0aaaa0000fafaf0f000000000fafa2222fafa2222fafa2200fa002200faf0faf0faf0faf0fabafabafabafabafaaafaaafaaafaaa,0xfff0ff00fff0ff00fff0ff00ff00ff00ffeeffeeffeeffeeffeeff00ffeeff00ffeeeeeeffeeeeeeffee5500ffee5500ffe0e0e0ffe0e0e0ffccffccffccffccffccf0c0ffccf0c0ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffb0ffb0ffb0ffb0ffaaffaaffaaffaaffaaaaaaffaaaaaaffaa0a0affaa0a0affaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ff00ff00ff00ffa0a0a0a0a0a0a0ff88ff88ff88ff88ff70ff70ff70ff70ff55ff00ff55ff00ff50ff50ff50ff50ff44ff44ff44ff44ff30ff30ff30ff30ff22ff22ff22ff22ff222222ff222222ff11ff00ff11ff00ff110000ff110000ff0fff00ff0fff00ff0eae0eff0eae0eff0e0e0eff0e0e0e,0xffffccccccccccccffffcccc0000ccccffffaaeeffffaaeeffffaaaaffffaaaaffffaaaaaaaaaaaaffffaa00aa00aa00ffffa0a0ffffa0a0ffffa0a0a0a0a0a0ffffa0a000000000ffffa000a000a000ffff888888888888ffff5f5f00000000ffff555500000000ffff5500ffff5500ffff50f050f050f0ffff2222ffff2222ffff222222222222ffff0f0f00000000ffff0a0affff0a0affff0a0a0a0a0a0affff00ff00000000ffff00f0ffff00f0ffff00eeffff00eeffff0000ffff0000ffff00000f0f0000ffff000000000000fffcfffcfffcfffcfffcf0f0fffcf0f0fffafffafffafffafff8fff8fff8fff8fff4fff4fff4fff4fff0fff0fff0fff0,0xffffffff00000000ffffffccffffffccffffffaaffffffaaffffff55ff00ff00ffffff00ffffff00ffffff00ff00ff00fffffcfcfffffcfcfffff5f5f0f0f0f0fffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000f000f000ffffeeeeffffeeeeffffccccffffcccc]
def n0T:=0x2e2e2e2e2e2e2e2e
def n0R:List Nat:=[0,1,2]
def n0E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n0B:Bp n0T n0R n0E:=by decide +kernel
def n0Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok:AA n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t:Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp:TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg:Cf n0R n0T n0E n0t 0 4 4 n0X:=AD n0B n0tp (AB _ _) (by decide +kernel)
def n0d2:=F Wd 496 ((U 512 56 [0x58a650b]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L:Lo n0R n0T 3:=by
  have f2:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 1) rfl rfl
  have q2:L n0T 2 n0d2:=(f2 n0d2 (U 2 512 []) (by decide +kernel))
  exact AF n0B q2 (by decide +kernel)
def n1T:=0xaee0aee0aee0aee
def n1R:List Nat:=[0,1,2,3]
def n1E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n1B:Bp n1T n1R n1E:=by decide +kernel
def n1Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok:AA n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp:TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg:Cf n1R n1T n1E n1t 0 8 8 n1X:=AD n1B n1tp (AB _ _) (by decide +kernel)
def n1d3:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L:Lo n1R n1T 4:=by
  have f3:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 2) rfl rfl
  have q3:L n1T 3 n1d3:=(f3 n1d3 (U 2 512 []) (by decide +kernel))
  exact AF n1B q3 (by decide +kernel)
def n2T:=0x1a1a1a1a1a1a1a1a
def n2R:List Nat:=[0,1,2]
def n2E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n2B:Bp n2T n2R n2E:=by decide +kernel
def n2Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok:AA n2R n2T n2Z :=
  zNil
def n2C:=(BC [])
def n2X:=cutIndex n2Z n2C
def n2t:Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp:TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg:Cf n2R n2T n2E n2t 0 3 5 n2X:=AD n2B n2tp (AB _ _) (by decide +kernel)
def n2w:Code:=K 23 0x7c9868 1024 409 [0x501324952124887801627c1f15290b]
def n2d1:=F Wd 496 ((U 512 56 [0x162a07c2430b]).take 5)
def n2x1:=(B n2d1)
def n2d2:=F Wd 496 (Y n2w 512 512 [0xa54dcc9bc8b])
def n2x2:=(B n2d2)
def n2d3:=F Wd 496 ((U 512 56 [0x58a650b]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L:Lo n2R n2T 4:=by
  have f1:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 0) rfl rfl
  have q1:L n2T 1 n2d1:=(f1 n2d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n2d1.length:=by decide +kernel
  have f2:=S n2cfg (nx:=n2x1) q1 e1 rfl
  have q2:L n2T 2 n2d2:=(f2 n2d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = n2d2.length:=by decide +kernel
  have f3:=S n2cfg (nx:=n2x2) q2 e2 rfl
  have q3:L n2T 3 n2d3:=(f3 n2d3 (U 4 256 [0x27]) (by decide +kernel))
  exact AF n2B q3 (by decide +kernel)
def n3T:=0x1e1e1e1e1e1e1e1e
def n3R:List Nat:=[0,1,2]
def n3E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n3B:Bp n3T n3R n3E:=by decide +kernel
def n3Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok:AA n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t:Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp:TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg:Cf n3R n3T n3E n3t 0 4 4 n3X:=AD n3B n3tp (AB _ _) (by decide +kernel)
def n3w:Code:=K 13 0x1b18 1024 409 [0x162800827c13242d4a]
def n3d1:=F Wd 496 ((U 512 56 [0x2c54a]).take 2)
def n3x1:=(B n3d1)
def n3d2:=F Wd 496 (Y n3w 512 512 [0x70e23e5])
def n3x2:=(B n3d2)
def n3d3:=F Wd 496 ((U 512 56 [0x58a650b]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L:Lo n3R n3T 4:=by
  have f1:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 0) rfl rfl
  have q1:L n3T 1 n3d1:=(f1 n3d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n3d1.length:=by decide +kernel
  have f2:=S n3cfg (nx:=n3x1) q1 e1 rfl
  have q2:L n3T 2 n3d2:=(f2 n3d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = n3d2.length:=by decide +kernel
  have f3:=S n3cfg (nx:=n3x2) q2 e2 rfl
  have q3:L n3T 3 n3d3:=(f3 n3d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact AF n3B q3 (by decide +kernel)
def n4T:=0x7f207f207f207f2
def n4R:List Nat:=[0,1,2,3]
def n4E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n4B:Bp n4T n4R n4E:=by decide +kernel
def n4z0:List SliceD:=[(0xaaaa,3,[1,2,3],false),(0x3333,4,[3,0,2],true),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false),(0xaa55,4,[2,1,0],false)]
def n4Z:List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok:AA n4R n4T n4Z :=
  (show AA n4R n4T n4z0 from zCons (mkMap (m:=0x6431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6214) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6246) n2B n2L (by decide +kernel)) (zNil))))))
def n4C:=(BC (JC 64 10 0x44458518a23451896a234a0408600))
def n4X:=cutIndex n4Z n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp:TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg:Cf n4R n4T n4E n4t 10 8 8 n4X:=AD n4B n4tp (AB _ _) (by decide +kernel)
def n4w:Code:=K 29 0x1dc926c8 1024 409 [0x132679893ac685c84e6690b7c2007cdf170162]
def n4d3:=F Wd 496 ((U 512 56 [0x5cac53285fc33df3b958a644e]).take 11)
def n4x3:=(B n4d3)
def n4d4:=F Wd 496 (Y n4w 512 512 [0x35b3e1539d4e6bd4e4bd4f2a723])
def n4x4:=(B n4d4)
def n4d5:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L:Lo n4R n4T 6:=by
  have f3:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 2) rfl rfl
  have q3:L n4T 3 n4d3:=(f3 n4d3 (U 16 128 [0x585]) (by decide +kernel))
  have e3:3 = n4d3.length:=by decide +kernel
  have f4:=S n4cfg (nx:=n4x3) q3 e3 rfl
  have q4:L n4T 4 n4d4:=(f4 n4d4 (U 16 128 [0x10011911ab0076076c432]) (by decide +kernel))
  have e4:6 = n4d4.length:=by decide +kernel
  have f5:=S n4cfg (nx:=n4x4) q4 e4 rfl
  have q5:L n4T 5 n4d5:=(f5 n4d5 (U 16 128 [0xc1e12222122321040d0baf01032022]) (by decide +kernel))
  exact AF n4B q5 (by decide +kernel)
def n5T:=0x2fe02fe02fe02fe
def n5R:List Nat:=[0,1,2,3]
def n5E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n5B:Bp n5T n5R n5E:=by decide +kernel
def n5z0:List SliceD:=[(0x3333,3,[0,2,3],false)]
def n5Z:List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok:AA n5R n5T n5Z :=
  (show AA n5R n5T n5z0 from zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zNil))
def n5C:=(BC (JC 16 1 0x0))
def n5X:=cutIndex n5Z n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg:Cf n5R n5T n5E n5t 1 8 8 n5X:=AD n5B n5tp (AB _ _) (by decide +kernel)
def n5d3:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 4:=by
  have f3:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 2) rfl rfl
  have q3:L n5T 3 n5d3:=(f3 n5d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n5B q3 (by decide +kernel)
def n6T:=0x606060606060606
def n6R:List Nat:=[0,1,2]
def n6E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n6B:Bp n6T n6R n6E:=by decide +kernel
def n6Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok:AA n6R n6T n6Z :=
  zNil
def n6C:=(BC [])
def n6X:=cutIndex n6Z n6C
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg:Cf n6R n6T n6E n6t 0 2 6 n6X:=AD n6B n6tp (AB _ _) (by decide +kernel)
def n6d1:=F Wd 496 ((U 512 56 [0x18ec4fc0c24e]).take 5)
def n6x1:=(B n6d1)
def n6d2:=F Wd 496 ((U 512 56 [0x63ac50bf858a644e]).take 7)
def n6x2:=(B n6d2)
def n6d3:=F Wd 496 ((U 512 56 [0x58a650b]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 4:=by
  have f1:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 0) rfl rfl
  have q1:L n6T 1 n6d1:=(f1 n6d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n6d1.length:=by decide +kernel
  have f2:=S n6cfg (nx:=n6x1) q1 e1 rfl
  have q2:L n6T 2 n6d2:=(f2 n6d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = n6d2.length:=by decide +kernel
  have f3:=S n6cfg (nx:=n6x2) q2 e2 rfl
  have q3:L n6T 3 n6d3:=(f3 n6d3 (U 4 256 [0x93]) (by decide +kernel))
  exact AF n6B q3 (by decide +kernel)
def n7T:=0x246024602460246
def n7R:List Nat:=[0,1,2,3]
def n7E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n7B:Bp n7T n7R n7E:=by decide +kernel
def n7z0:List SliceD:=[(0xf0f,4,[0,3,1],false)]
def n7Z:List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok:AA n7R n7T n7Z :=
  (show AA n7R n7T n7z0 from zCons (mkMap (m:=0x4062) n2B n2L (by decide +kernel)) (zNil))
def n7C:=(BC (JC 16 5 0x4714412312110))
def n7X:=cutIndex n7Z n7C
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp:TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg:Cf n7R n7T n7E n7t 5 4 12 n7X:=AD n7B n7tp (AB _ _) (by decide +kernel)
def n7d4:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L:Lo n7R n7T 5:=by
  have f4:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 3) rfl rfl
  have q4:L n7T 4 n7d4:=(f4 n7d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact AF n7B q4 (by decide +kernel)
def n8T:=0x2e002e002e002e
def n8R:List Nat:=[0,1,2,3]
def n8E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n8B:Bp n8T n8R n8E:=by decide +kernel
def n8Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok:AA n8R n8T n8Z :=
  zNil
def n8C:=(BC [])
def n8X:=cutIndex n8Z n8C
def n8t:Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp:TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg:Cf n8R n8T n8E n8t 0 4 12 n8X:=AD n8B n8tp (AB _ _) (by decide +kernel)
def n8d3:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 4:=by
  have f3:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 2) rfl rfl
  have q3:L n8T 3 n8d3:=(f3 n8d3 (U 2 512 []) (by decide +kernel))
  exact AF n8B q3 (by decide +kernel)
def n9T:=0x3ee03ee03ee03ee
def n9R:List Nat:=[0,1,2,3]
def n9E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n9B:Bp n9T n9R n9E:=by decide +kernel
def n9z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n9Z:List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:AA n9R n9T n9Z :=
  (show AA n9R n9T n9z0 from zCons (mkMap (m:=0x6420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zNil)))
def n9C:=(BC (JC 16 4 0x47144108))
def n9X:=cutIndex n9Z n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg:Cf n9R n9T n9E n9t 4 8 8 n9X:=AD n9B n9tp (AB _ _) (by decide +kernel)
def n9d4:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 5:=by
  have f4:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 3) rfl rfl
  have q4:L n9T 4 n9d4:=(f4 n9d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact AF n9B q4 (by decide +kernel)
def n10T:=0x25e025e025e025e
def n10R:List Nat:=[0,1,2,3]
def n10E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n10B:Bp n10T n10R n10E:=by decide +kernel
def n10z0:List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true),(0x9999,4,[0,2,3],false),(0xcc33,4,[0,2,1],false)]
def n10Z:List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok:AA n10R n10T n10Z :=
  (show AA n10R n10T n10z0 from zCons (mkMap (m:=0x4602) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x247) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n6B n6L (by decide +kernel)) (zNil))))))
def n10C:=(BC (JC 64 6 0x80851418008))
def n10X:=cutIndex n10Z n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp:TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg:Cf n10R n10T n10E n10t 6 6 10 n10X:=AD n10B n10tp (AB _ _) (by decide +kernel)
def n10w:Code:=K 21 0x1ce498 1024 409 [0x16242e007c5890f1f01398e4c99a]
def n10d3:=F Wd 496 ((U 512 56 [0x19ac742c9df0c758a163c]).take 9)
def n10x3:=(B n10d3)
def n10d4:=F Wd 496 (Y n10w 512 512 [0x137695e9c9d31])
def n10x4:=(B n10d4)
def n10d5:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L:Lo n10R n10T 6:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3:L n10T 3 n10d3:=(f3 n10d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n10d3.length:=by decide +kernel
  have f4:=S n10cfg (nx:=n10x3) q3 e3 rfl
  have q4:L n10T 4 n10d4:=(f4 n10d4 (U 8 170 [0x68211c7]) (by decide +kernel))
  have e4:3 = n10d4.length:=by decide +kernel
  have f5:=S n10cfg (nx:=n10x4) q4 e4 rfl
  have q5:L n10T 5 n10d5:=(f5 n10d5 (U 16 128 [0x30305511011810333306702211]) (by decide +kernel))
  exact AF n10B q5 (by decide +kernel)
def n11T:=0x6f606f606f606f6
def n11R:List Nat:=[0,1,2,3]
def n11E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n11B:Bp n11T n11R n11E:=by decide +kernel
def n11z0:List SliceD:=[(0x5555,3,[1,2,3],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xff,4,[0,1,2],true),(0xff00,4,[0,1,2],false)]
def n11Z:List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:AA n11R n11T n11Z :=
  (show AA n11R n11T n11z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6413) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x643) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n6B n6L (by decide +kernel)) (zNil)))))))
def n11C:=(BC (JC 64 13 0x2842a50a14642a91694585150a24541aa0418008))
def n11X:=cutIndex n11Z n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[],[0]],[1,2,4,5,6,7,9,10],[0,3,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 13 8 8 n11X:=AD n11B n11tp (AB _ _) (by decide +kernel)
def n11w:Code:=K 21 0x1f24c4 1024 409 [0x2007c589185f04c90b1398e66962]
def n11d3:=F Wd 496 (Y n11w 512 512 [0x31b9711f075])
def n11x3:=(B n11d3)
def n11d4:=F Wd 496 ((U 512 56 [0x19ac758a17f0cd58a644e]).take 9)
def n11x4:=(B n11d4)
def n11d5:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 6:=by
  have f3:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 2) rfl rfl
  have q3:L n11T 3 n11d3:=(f3 n11d3 (U 16 128 [0x569]) (by decide +kernel))
  have e3:3 = n11d3.length:=by decide +kernel
  have f4:=S n11cfg (nx:=n11x3) q3 e3 rfl
  have q4:L n11T 4 n11d4:=(f4 n11d4 (U 16 128 [0x228733efbade1101]) (by decide +kernel))
  have e4:2 = n11d4.length:=by decide +kernel
  have f5:=S n11cfg (nx:=n11x4) q4 e4 rfl
  have q5:L n11T 5 n11d5:=(f5 n11d5 (U 32 102 [0x8c2108410c4313c6e10c010040d0c00100401]) (by decide +kernel))
  exact AF n11B q5 (by decide +kernel)
def n12T:=0x246f7e60246f7e6
def n12R:List Nat:=[0,1,2,3,4]
def n12E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8),(4,5,21)]
theorem n12B:Bp n12T n12R n12E:=by decide +kernel
def n12z0:List SliceD:=[(0x5050505,3,[1,3,4],false),(0xaa00aa,3,[1,2,4],false),(0x33333333,4,[0,3,2,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,6,[3,4,0,1],false),(0xf0f0f0f0,4,[1,0,3,4],false),(0xff00ff,6,[2,4,0,1],false),(0xff00ff00,4,[1,0,2,4],false)]
def n12z1:List SliceD:=[(0xffff,5,[0,1,3,2],true),(0xffff0000,5,[0,1,2,3],false),(0x99999999,4,[3,0,2,4],false),(0x50505050,3,[1,3,4],false),(0xaa55aa55,6,[2,4,0,1],false),(0xaa00aa00,3,[1,2,4],false),(0xc3c3c3c3,6,[1,3,0,4],true),(0xf00ff00f,6,[0,1,2,4],false)]
def n12z2:List SliceD:=[(0xf000f0,3,[1,0,4],false),(0xf000f00,3,[4,0,1],true),(0xf0f,4,[1,3,0],true),(0xff,4,[0,2,1],true),(0xf00f,4,[0,1,2],true),(0xf00f0000,4,[0,1,2],false)]
def n12Z:List SliceD:=(n12z0 ++ (n12z1 ++ n12z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok:AA n12R n12T n12Z :=
  (zAppend (show AA n12R n12T n12z0 from zCons (mkMap (m:=0x64020) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x60431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x84602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86413) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x42086) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x86124) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x40297) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x81635) n5B n5L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n12R n12T n12z1 from zCons (mkMap (m:=0x6843) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x82744) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x64120) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x47297) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x61431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x94336) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x86642) n11B n11L (by decide +kernel)) (zNil))))))))) (show AA n12R n12T n12z2 from zCons (mkMap (m:=0x60124) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x21074) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4027) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x463) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6643) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x16642) n6B n6L (by decide +kernel)) (zNil)))))))))
def n12C:=(IC 16 (BC (JC 256 16 0x5058684048609808412120901810382800)) (IC 16 (BC (JC 256 16 0x4542a24145aaa041624241a161424a42a162414241a9452980624142494331463970)) (BC (JC 256 11 0x7888614941413042614a4179427942a94246aa4146a2))))
def n12X:=cutIndex n12Z n12C
def n12t:Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[]],[1,2,5,6,7,8,9,10,12,13,14,15,17,18,22,25],[0,3,4,11,16,19,20,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp:TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg:Cf n12R n12T n12E n12t 43 16 16 n12X:=AD n12B n12tp (AB _ _) (by decide +kernel)
def n12w:Code:=K 63 0x7e472c2c6674c9c8 1024 409 [0x735b05dd377c12f4a08b164478010b4c84e7c99a721b3589f1075b16798f5cd4a304922086e19df3]
def n12d3:=F Wd 496 (Y n12w 512 512 [0xfe8faeafadbe5a1158a8fdad15cbcbe594b7bde78])
def n12x3:=(B n12d3)
def n12d4:=F Wd 496 (Y n12w 512 512 [0x1fc4fa837d6cddfca75bfe929f4abd39284e47d4caf69956d32b5e5f2f668ae78])
def n12x4:=(B n12d4)
def n12d5:=F Wd 496 (Y n12w 512 512 [0x53f9532cbd9be594eb7ca9d07c34c83e553206300fc40378309f5386b6797594f8])
def n12x5:=(B n12d5)
def n12d6:=F Wd 496 (Y n12w 512 512 [0x72c4e1c914df0e5310f8729f07c394d83e1a79])
def n12x6:=(B n12d6)
def n12d7:=F Wd 496 ((U 512 56 [0x1c8cd58a650b]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L:Lo n12R n12T 8:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3:L n12T 3 n12d3:=(f3 n12d3 (U 64 85 [0x7de65b860]) (by decide +kernel))
  have e3:8 = n12d3.length:=by decide +kernel
  have f4:=S n12cfg (nx:=n12x3) q3 e3 rfl
  have q4:L n12T 4 n12d4:=(f4 n12d4 (U 64 85 [0xcb1b9abd8597596c9172e451658bed71b5985b15a265a72cc1b5f2af1bab46b46245c96d]) (by decide +kernel))
  have e4:13 = n12d4.length:=by decide +kernel
  have f5:=S n12cfg (nx:=n12x4) q4 e4 rfl
  have q5:L n12T 5 n12d5:=(f5 n12d5 (U 64 85 [0x185b4956923c6e5b058820800800800800800001d2000000111d1001048040040034540501041077001000c95001054076040070deed82082b0222ba482080a7,0x29c20b5082233a48208b2fd6d0820880800161c0588200051ada47371c69a72d451bf2]) (by decide +kernel))
  have e5:13 = n12d5.length:=by decide +kernel
  have f6:=S n12cfg (nx:=n12x5) q5 e5 rfl
  have q6:L n12T 6 n12d6:=(f6 n12d6 (U 64 85 [0x10c30c31033440000000cf1033042c42481042821040040441040c33483485134d420d348200200488480c92c4800800802e501bd3052201c0d06c06d045140,0x80042c4304084204cc110414010e1041082082030c31030033400000030c300c0cb0c92030ca0830c00c10c30c40c33882082033c30cc0cb0c80c20c50030d0,0xaba02de7380380d0e0821c09e8a27d420b600e380200200249200c87c401c01c0200]) (by decide +kernel))
  have e6:6 = n12d6.length:=by decide +kernel
  have f7:=S n12cfg (nx:=n12x6) q6 e6 rfl
  have q7:L n12T 7 n12d7:=(f7 n12d7 (U 64 85 [0x30b2cc30b2ccaaa18530b2cc26698914618530b2cc9899b098916b186185b6cbee]) (by decide +kernel))
  exact AF n12B q7 (by decide +kernel)
def n13T:=0x676067606760676
def n13R:List Nat:=[0,1,2,3]
def n13E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n13B:Bp n13T n13R n13E:=by decide +kernel
def n13z0:List SliceD:=[(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[1,2,0],true),(0xff00,4,[0,1,2],false),(0xa5a5,4,[1,3,0],false),(0xc3c3,4,[0,3,1],false),(0xf00f,4,[0,1,2],false)]
def n13Z:List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok:AA n13R n13T n13Z :=
  (show AA n13R n13T n13z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x427) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n6B n6L (by decide +kernel)) (zNil))))))))
def n13C:=(BC (JC 64 8 0x42883045448018))
def n13X:=cutIndex n13Z n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 8 7 9 n13X:=AD n13B n13tp (AB _ _) (by decide +kernel)
def n13d4:=F Wd 496 ((U 512 56 [0x19ac4d8be59ab152a650b]).take 9)
def n13x4:=(B n13d4)
def n13d5:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 6:=by
  have f4:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 3) rfl rfl
  have q4:L n13T 4 n13d4:=(f4 n13d4 (U 8 170 [0x119]) (by decide +kernel))
  have e4:2 = n13d4.length:=by decide +kernel
  have f5:=S n13cfg (nx:=n13x4) q4 e4 rfl
  have q5:L n13T 5 n13d5:=(f5 n13d5 (U 16 128 [0x70020262b2010151912181]) (by decide +kernel))
  exact AF n13B q5 (by decide +kernel)
def n14T:=0x2ee02ee02ee02ee
def n14R:List Nat:=[0,1,2,3]
def n14E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n14B:Bp n14T n14R n14E:=by decide +kernel
def n14Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok:AA n14R n14T n14Z :=
  zNil
def n14C:=(BC [])
def n14X:=cutIndex n14Z n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp:TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg:Cf n14R n14T n14E n14t 0 7 9 n14X:=AD n14B n14tp (AB _ _) (by decide +kernel)
def n14d3:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L:Lo n14R n14T 4:=by
  have f3:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 2) rfl rfl
  have q3:L n14T 3 n14d3:=(f3 n14d3 (U 2 512 []) (by decide +kernel))
  exact AF n14B q3 (by decide +kernel)
def n15T:=0x1aa01aa01aa01aa
def n15R:List Nat:=[0,1,2,3]
def n15E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n15B:Bp n15T n15R n15E:=by decide +kernel
def n15z0:List SliceD:=[(0x3333,4,[0,2,3],false)]
def n15Z:List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok:AA n15R n15T n15Z :=
  (show AA n15R n15T n15z0 from zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zNil))
def n15C:=(BC (JC 16 5 0x4714412312110))
def n15X:=cutIndex n15Z n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp:TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg:Cf n15R n15T n15E n15t 5 5 11 n15X:=AD n15B n15tp (AB _ _) (by decide +kernel)
def n15d4:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L:Lo n15R n15T 5:=by
  have f4:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 3) rfl rfl
  have q4:L n15T 4 n15d4:=(f4 n15d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact AF n15B q4 (by decide +kernel)
def n16T:=0x1818181818181818
def n16R:List Nat:=[0,1,2]
def n16E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n16B:Bp n16T n16R n16E:=by decide +kernel
def n16Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok:AA n16R n16T n16Z :=
  zNil
def n16C:=(BC [])
def n16X:=cutIndex n16Z n16C
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp:TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg:Cf n16R n16T n16E n16t 0 2 6 n16X:=AD n16B n16tp (AB _ _) (by decide +kernel)
def n16w:Code:=K 41 0x1cb9327c4c8 1024 409 [0x1327c10b5b543484e93549822487210827c54a3044e801f262562]
def n16d2:=F Wd 496 (Y n16w 512 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n16x2:=(B n16d2)
def n16d3:=F Wd 496 (Y n16w 512 512 [0x11122deb3dc59e999e82cf5e67ba])
def n16x3:=(B n16d3)
def n16d4:=F Wd 496 ((U 512 56 [0x58a650b]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L:Lo n16R n16T 5:=by
  have f2:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 1) rfl rfl
  have q2:L n16T 2 n16d2:=(f2 n16d2 (U 2 512 []) (by decide +kernel))
  have e2:8 = n16d2.length:=by decide +kernel
  have f3:=S n16cfg (nx:=n16x2) q2 e2 rfl
  have q3:L n16T 3 n16d3:=(f3 n16d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3:7 = n16d3.length:=by decide +kernel
  have f4:=S n16cfg (nx:=n16x3) q3 e3 rfl
  have q4:L n16T 4 n16d4:=(f4 n16d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact AF n16B q4 (by decide +kernel)
def n17T:=0x18a018a018a018a
def n17R:List Nat:=[0,1,2,3]
def n17E:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem n17B:Bp n17T n17R n17E:=by decide +kernel
def n17z0:List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,5,[0,1,3],false)]
def n17Z:List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:AA n17R n17T n17Z :=
  (show AA n17R n17T n17z0 from zCons (mkMap (m:=0x4602) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n16B n16L (by decide +kernel)) (zNil)))))
def n17C:=(BC (JC 32 5 0x879c4100))
def n17X:=cutIndex n17Z n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[[]],[1,3,7,8],[0,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 5 4 12 n17X:=AD n17B n17tp (AB _ _) (by decide +kernel)
def n17w:Code:=K 21 0x1cb270 1024 409 [0x19a4c90b801b33ac8b27c2a7c162]
def n17d3:=F Wd 496 ((U 512 56 [0x19ab142d17f0b14c93e2a]).take 9)
def n17x3:=(B n17d3)
def n17d4:=F Wd 496 (Y n17w 512 512 [0xa78eae3b15c77971d6])
def n17x4:=(B n17d4)
def n17d5:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 6:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3:L n17T 3 n17d3:=(f3 n17d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n17d3.length:=by decide +kernel
  have f4:=S n17cfg (nx:=n17x3) q3 e3 rfl
  have q4:L n17T 4 n17d4:=(f4 n17d4 (U 8 170 [0x21c0b0ad]) (by decide +kernel))
  have e4:4 = n17d4.length:=by decide +kernel
  have f5:=S n17cfg (nx:=n17x4) q4 e4 rfl
  have q5:L n17T 5 n17d5:=(f5 n17d5 (U 16 128 [0x11110000000000658711110000]) (by decide +kernel))
  exact AF n17B q5 (by decide +kernel)
def n18T:=0x2ae02ae02ae02ae
def n18R:List Nat:=[0,1,2,3]
def n18E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n18B:Bp n18T n18R n18E:=by decide +kernel
def n18z0:List SliceD:=[(0xf0f,3,[0,1,3],false)]
def n18Z:List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok:AA n18R n18T n18Z :=
  (show AA n18R n18T n18z0 from zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zNil))
def n18C:=(BC (JC 16 1 0x0))
def n18X:=cutIndex n18Z n18C
def n18t:Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,2,3,5,7,9],[0,4,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp:TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg:Cf n18R n18T n18E n18t 1 6 10 n18X:=AD n18B n18tp (AB _ _) (by decide +kernel)
def n18d4:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L:Lo n18R n18T 5:=by
  have f4:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 3) rfl rfl
  have q4:L n18T 4 n18d4:=(f4 n18d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n18B q4 (by decide +kernel)
def n19T:=0x3ce03ce03ce03ce
def n19R:List Nat:=[0,1,2,3]
def n19E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n19B:Bp n19T n19R n19E:=by decide +kernel
def n19z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n19Z:List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok:AA n19R n19T n19Z :=
  (show AA n19R n19T n19z0 from zCons (mkMap (m:=0x6420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n0B n0L (by decide +kernel)) (zNil)))
def n19C:=(BC (JC 16 4 0x23121108))
def n19X:=cutIndex n19Z n19C
def n19t:Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp:TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg:Cf n19R n19T n19E n19t 4 7 9 n19X:=AD n19B n19tp (AB _ _) (by decide +kernel)
def n19d4:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L:Lo n19R n19T 5:=by
  have f4:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 3) rfl rfl
  have q4:L n19T 4 n19d4:=(f4 n19d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact AF n19B q4 (by decide +kernel)
def n20T:=0x8e8e8e8e8e8e8e8e
def n20R:List Nat:=[0,1,2]
def n20E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n20B:Bp n20T n20R n20E:=by decide +kernel
def n20Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok:AA n20R n20T n20Z :=
  zNil
def n20C:=(BC [])
def n20X:=cutIndex n20Z n20C
def n20t:Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp:TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg:Cf n20R n20T n20E n20t 0 4 4 n20X:=AD n20B n20tp (AB _ _) (by decide +kernel)
def n20d3:=F Wd 496 ((U 512 56 [0x58a650b]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L:Lo n20R n20T 4:=by
  have f3:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 2) rfl rfl
  have q3:L n20T 3 n20d3:=(f3 n20d3 (U 2 512 []) (by decide +kernel))
  exact AF n20B q3 (by decide +kernel)
def n21T:=0x26e026e026e026e
def n21R:List Nat:=[0,1,2,3]
def n21E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
theorem n21B:Bp n21T n21R n21E:=by decide +kernel
def n21z0:List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true),(0xaa55,4,[1,2,0],false)]
def n21Z:List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok:AA n21R n21T n21Z :=
  (show AA n21R n21T n21z0 from zCons (mkMap (m:=0x4271) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x563) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n2B n2L (by decide +kernel)) (zNil))))))
def n21C:=(BC (JC 64 12 0x46451194544899424481941460610008))
def n21X:=cutIndex n21Z n21C
def n21t:Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp:TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg:Cf n21R n21T n21E n21t 12 6 10 n21X:=AD n21B n21tp (AB _ _) (by decide +kernel)
def n21w:Code:=K 85 0x1de8c5a26ec8b9327e4990 1024 409 [0x19a30432801f27cd437d0d50a9b56b04e4c96242c2f69da65d1346e0824cd2e4b5253c4ef31487210831bc5c6bd513c0b2258357c5f0]
def n21d2:=F Wd 496 ((U 512 56 [0x6696482f83550432]).take 7)
def n21x2:=(B n21d2)
def n21d3:=F Wd 496 (Y n21w 512 512 [0x7cd5c3dd931ee5839af815dbeae69cb7e73243dc780dc974eec1cb93ce5d0326e87d63])
def n21x3:=(B n21d3)
def n21d4:=F Wd 496 (Y n21w 512 512 [0x7087376c1cdc84145dcfafabba639ba082b9dec73727ba7307377e057393ebe6cd39bee415eebc0af706146e4f74d39ded39d24f70686e19d0e6c93d0d0ddd63,0x68cbb859197b45ad72da8be71be55b7c8d37cf154e6b127368b0e6e])
def n21x4:=(B n21d4)
def n21d5:=F Wd 496 (Y n21w 512 512 [0x1573539a4587d7cdd31cddec737010e6e90f70639b860e6ee873763])
def n21x5:=(B n21d5)
def n21d6:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L:Lo n21R n21T 7:=by
  have f2:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 1) rfl rfl
  have q2:L n21T 2 n21d2:=(f2 n21d2 (U 2 512 []) (by decide +kernel))
  have e2:2 = n21d2.length:=by decide +kernel
  have f3:=S n21cfg (nx:=n21x2) q2 e2 rfl
  have q3:L n21T 3 n21d3:=(f3 n21d3 (U 16 128 [0xddcc]) (by decide +kernel))
  have e3:15 = n21d3.length:=by decide +kernel
  have f4:=S n21cfg (nx:=n21x3) q3 e3 rfl
  have q4:L n21T 4 n21d4:=(f4 n21d4 (U 32 102 [0x2880f13d4004811180020804305c2206401b60002c0c20d4000d002988200d82375a7508442a08400684f03b21085ae62c4d1b107384203b1a1]) (by decide +kernel))
  have e4:38 = n21d4.length:=by decide +kernel
  have f5:=S n21cfg (nx:=n21x4) q4 e4 rfl
  have q5:L n21T 5 n21d5:=(f5 n21d5 (U 64 85 [0x108208208208204204200000f0c008200200002602902300100f0c30d40cb2cc0d04d14835000820030e404110c0c10410cd1c10413810410020809c4a04043,0x740a8004049e0410570410c4bc30020800410570020020000800c0b800000807c004045a3810416580410415c312d0c00820010415c8415201341041041041,0x2bb000c30d40c324904406556269e0800000020c0c4000008008001b040193886041041059041041180840700800042042002000082000080040058043030000,0x140c2582002]) (by decide +kernel))
  have e5:11 = n21d5.length:=by decide +kernel
  have f6:=S n21cfg (nx:=n21x5) q5 e5 rfl
  have q6:L n21T 6 n21d6:=(f6 n21d6 (U 32 102 [0x4e10c6db0e221542c08c2f106930c032]) (by decide +kernel))
  exact AF n21B q6 (by decide +kernel)
def n22T:=0x7b207b207b207b2
def n22R:List Nat:=[0,1,2,3]
def n22E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n22B:Bp n22T n22R n22E:=by decide +kernel
def n22z0:List SliceD:=[(0x5555,4,[3,1,2],false),(0xaaaa,3,[1,2,3],false),(0x3333,4,[3,0,2],true),(0xcccc,5,[0,2,3],false),(0xf0f,3,[3,0,1],false),(0xff,4,[0,2,1],false),(0x9999,4,[2,0,3],false),(0xaa55,4,[0,2,1],false)]
def n22Z:List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok:AA n22R n22T n22Z :=
  (show AA n22R n22T n22z0 from zCons (mkMap (m:=0x2640) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x462) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x6244) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2462) n6B n6L (by decide +kernel)) (zNil)))))))))
def n22C:=(IC 16 (BC (JC 64 16 0x21051c167416905921450b963456915121678610a20200)) (IC 16 (BC (JC 64 16 0x466511944051d945648d920648481a6923488d12265851926922691f14645099)) (BC (JC 32 14 0x11d1b4c08ba6244d30a2690f2c28826441d206599034ca81a6923d3511688c2d4462))))
def n22X:=cutIndex n22Z n22C
def n22t:Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[[]],[1,4,5,7,8,9,10],[0,2,3,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp:TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg:Cf n22R n22T n22E n22t 46 7 9 n22X:=AD n22B n22tp (AB _ _) (by decide +kernel)
def n22w:Code:=K 129 0x1d7724e4c9ca6529b6c992e5269d91724 1024 409 [0x19a42d4c5c131308606b19f5c9505391e460eb25865494d51842f6d5c32889862d7b589f07c5327c9f553d214507d601715a5687cd2b138350a97e4a892801f46cd9e6a5a85e915701892b09f2246e30468]
def n22h:Code:=K 93 0x1cebe24c7d16271ac9e49914 64 682 [0x10c518f25950d7dc31e6d5aa92d680e6887614c7450b6ba2795848ab2692389702e084]
def n22j:Code:=K 125 0x1f2b61a7491db593c93235e246f059d0 256 512 [0xedee04f116200e1a08eff2f31d2113fb07f4f52e03f811102d2b28272518120a2c26242322170605f60f0919140d1f1c02010c1e1bfaf000fcf7152a290bf9]
def n22g:Nat × PackedIx:=PX 8 16 64 341 [0x31a94ab192112d24c190901b]
def n22d3:=F Wd 496 (Y n22w 512 512 [0x1d7153c3c56cee7d85c13ee54e4f1721cfbc095c9e22a3ef0504fbc080c9bac553ac54413e113013c5b09c92e2ce493184961092d663ac543af5a06b0220a2,0x24ece8912b9e925e70a7c2c8b27a7764e788ad7167c])
def n22x3:=(B n22d3)
def n22d4_0:=F Wd 496 (Y n22w 512 512 [0x1bad558375a1892e0424a7a5a6b20125dad6018a8a7dd631c9e2eb91cf1758bb27dd62dc9e9575ed0330f9785843ee181f74a8447758fb90c7c2d048a7dc8621c,0x58a514f76bd8563ee803ee043edd00dd6007793eeb1d64fbac7392485c24b8607cc4bc54b854b0e84a4ce9c52eb964469ed7b0b5714ec4973bf07dbacc497401,0x28e7ae8e7dd659cfbacbf93eea32f64fbacb793b1458f2f95744bcf5ed1730fb8a63eec98f8a97a9eb1f7218fb613])
def n22d4_1:=F Wd 496 (Y n22w 512 512 [0xd3d95e7ac7dd007dc08827dd66dc9f759b327a54962833a7176bd85af95563e198c7db89809f7599b27c2d84e7dd664c927b663c9f9570f0a9714e9d97d56ba3,0x646775b04fbad3993e07ae0e7dd697c9f0a28f6e273eeb4a64f12e3cb855d12f3c0a7dd691c9f75a2b2780ed8f8563a09f0d688c9452eb3e6492eb3de4a3cb8,0xdd6e4c9f0b087dd2a1f15ad8e7dd6c7c9f75b13270fcbe55d12f3c3ee298fb86204fbad81924f72ff27c2e5f64a3eb5ee4fbad6793eeb5764f9785dc1379eb43,0xf])
def n22d4_2:=F Wd 496 (Y n22w 512 512 [0x7d9fe6bd9de6bd9d66bd9b66147ad98f174b3078bb8851e5c0775ef3843ee93e0f0a9714e9ddc63ee91e0fba3983ee8be5ca3dcf3c9c3f73cb27dd93111dd693,0x19f038691e6348f15a470ad216248a10672c3a238970b29c1ca6d329abca6c797bee4bdf325ef392fd9cbdbb2e91da7a47d5691ea7ae952c3a4ce9c5e7af6839a,0x75f9499d3628b1e1af81cd7808b44f31a27b9e689d2a8f834c490bcf493d853f2ae94e4f86554a3dd13c])
def n22d4:=(n22d4_0 ++ (n22d4_1 ++ n22d4_2))
def n22x4:=(I 64 (B n22d4_0) (I 64 (B n22d4_1) (B n22d4_2)))
def n22d5_0:=F Wd 496 (Y n22w 512 512 [0x2086eb003eeba31f75b1514a3513d3c2eb1f75b18fbae0c7dd6c43eeba291cf85c28f76bddc763ee043eeba31f75d10fbae47229f758a3251eeb1164a3dd621c,0x6eb01473ee2f6493dc28f65ef3daf7716bddc763ee831f7021f75801f75d1b14fa785d63bc94509446a26af4f0bb5ee96e6bdc3163eeb77e0fbae00dd6c03eeb,0xf85ba09f75a23249abdd6413e176bddc763eeb631f75c01f75c18fbac1009f6c2728d44f4f0b2f79eb1f75a4c7dd6c63eeb601f75c18f])
def n22d5_1:=F Wd 496 (Y n22w 512 512 [0xddc56c73edb0f249e5e170a3d97bcf5c09f75af7251abdd6873eee3b609f75a7727c2e146ad8d5eed7bb8b5ee8d658fbad8d9073edc4e49e5e170a3d97bcf582,0x6179ebda2e6bda066147ba61824f74bf07c2ee21f2f0baf0ba10a3513d3c2ee31f72a87dc531f764c7dc303ee955ca3dd6f2c9f771da4e7dd6e6c9f0b851eed7,0x1e3cbc0e48d5e12f82c97ca97800e5e625eeb92e9cba54bc54b855d1357ad3d7baad7b53d2284a7])
def n22d5_2:=F Wd 496 ((U 512 56 [0xd9e6b13f2cd602c532f867be7c3fa70febc0fa6d7e9c0faecfe9affa6b3e9a9fa6a3e99fcd58a650b]).take 36)
def n22d5:=(n22d5_0 ++ (n22d5_1 ++ n22d5_2))
def n22x5:=(I 64 (B n22d5_0) (I 64 (B n22d5_1) (B n22d5_2)))
def n22d6:=F Wd 496 (Y n22w 512 512 [0x28a13cbc2ebde787ddc43eee3b9f75a4e7dd6c73eeb813eeb609f75c1cfbac14fbac04fbae8e7dd6c53eeba29f75c8e7dd722])
def n22x6:=(B n22d6)
def n22d7:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L:Lo n22R n22T 8:=by
  have f3:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 2) rfl rfl
  have q3:L n22T 3 n22d3:=(f3 n22d3 (U 64 85 [0x20]) (by decide +kernel))
  have e3:28 = n22d3.length:=by decide +kernel
  have f4:=S n22cfg (nx:=n22x3) q3 e3 rfl
  have q4:L n22T 4 n22d4:=(A (f4 n22d4_0 (U 128 73 [0x3040c0830c181838b10081410903e06d80813a15c81661993460198060cc01b066c192f680170072b97b862d58210d0a221850c09d2c580812c0d4013af1f3f,0x1a830a10103]) (by decide +kernel)) (A (f4 n22d4_1 (U 128 73 [0x808442010a24280140408802e9ebb80202370400146100841328509800048bc892040bb8c101b002c1806601978d00b86800a1809d02ddb863c101970c50045,0x140]) (by decide +kernel)) (f4 n22d4_2 (U 128 73 [0x204d63813ace3810204102040c18102180810c4e0be02f808102044060c041010524102022c24802e42006c4c006040431402740840f1ce813a740ac08b1f96,0x4101020408204f1a01062c1c80208081]) (by decide +kernel))))
  have e4:191 = n22d4.length:=by decide +kernel
  have f5:=S n22cfg (nx:=n22x4) q4 e4 rfl
  have q5:L n22T 5 n22d5:=(A (f5 n22d5_0 (G 237 n22g (Y n22j 46 256 [0x8792ed3c62f38364add235c258f56fe39bb154f20c63e3c63e3c372e2dd433a26e319a9c9283865c4accc64ed86d180d0700c359b69b6c3b6d8bbc9726cd5769,0x2789ebc9896d8f6b6d8b21db54411b354a07cf7779f62aa62ad2bd6a5b46ef30e59f1d36766c0b0bacfbb5a6d89452d8bef2f71cd53471f7cec161e0c136826,0x7f50708174d39acbb968a374d3d8a49551ce432f5c9ec5232a6c068ef2624022bc9a9292a451b0550d34b7e9cf7cc6e44509daa0e4d0f2b1e25fd212e21acb74,0x2fd68d683c618de7b70d08f6b4312deb83b4fa857575dacab4e06682d948d0dac2b6a13d686a7bd5967ca0a7ea7a94fcf554509455e98a7a6fc23aa69bf4d012,0x16a52b53fc756f27bde59eacaeb6b72b1f7f6d042fb1c6cfeaabcf032b0ccf6239cc323d78f45fbdccbb56d9e7cc993425eb13f738946b706b33a5bdf24c8b1b,0x79f5795f9a909650a74ff5af2ead3fd642211b553b6fec3b20cb777ed767503d53d4da96cd4b9315b457bd7b27b623edd32c6ef3ae16ca0adb9f1edbf4e9feb,0x1c51cbdcdee2dcc0993caee5c535d65dcae5507b41729c4e7ca027ec330692895b816092834cf857b7b2804eaef053d2f0d4854d09e17742acdda2918ea97a79,0x1c587231])) (by decide +kernel)) (A (f5 n22d5_1 (Y n22h 46 256 [0xf7ff25e7f06ffe85fd5ebbd252849309958c000804249e606e8547ddeebfbae35fffbfffe48f59bf3eaff552fe9bbfffbf4ff9e7da5f4eef661d8f8f98f4f997,0xf69634d3c5a1cda49f84864734692083933f910e2eb943a6a30bafdde6f7f42f3be3f7fe3b3e05dc9e15931c7e413b0ff3cfff54ff9eafb39ffd54ffbfa179c7,0xd5924f529068eb98746dbedbeff2fe56db000e5ff94982a9e45a9675fdd5d71b8d75a18b679afd6aa789aa97a96ad5aa96a9eba82327fd069ea2add48cfdb90,0x3ff38bbfdf39e3d7cc57e3feb977cf9fbdfc0e677f3d1df83d7f7bed379cfedf32bfabbf1ffb6c2eeba8f0a8e7ee39f89d87f8f14322eaca3859d94e5374fe56,0x25786e5795e5795e57addeeae57bd29a5fffeb2feaa5ffbeaf309bd11d7f1d4fe8fad5f1e69048e6953f2641279bf4e9aa6be1ecf1227df7e12f3f78ed8efe92,0x169d36db65b8a2cb71f52cf1a6c91b733ac978a87f7df76bc3f8ed92fff1ceeef9f025e7f1c1b5fcfff1c06f7fefe7a236fdc55bb1ef524d775cc0000a81cd6,0x3095adcec6f3e654e19fc08b041d9d9e71d3f85cf264cfe85246ea41d969864ee39e4c89cec90412471c11829cc3d14f11a1c88a269236d249ab1a920ec6a1e,0xb4b9bffa3a1be7cfdb6db6db815be816d66db6c924925aada737eb1efe104037b92e7cfdf7b146db808c3039e586aa9ae5e285b55b6f47438d6f77d93211fd2a,0xb0dbbb9eb977cf7f7f1c1ffff3f3e36db7d1d182e0adfb7927becff3bf8efbffb35e7bd7d35fae5195d5cf6ad6a4d4adc890952ce000940079ae79249712e6db,0xdb6c253c7b932d5b12e8e8653a996f2f39b6d26462e36db6dc0001cf32f6ededed76]) (by decide +kernel)) (f5 n22d5_2 (Y n22h 46 256 [0x64e8e8f6f3693d95b6c0535289b62cfb007b79b49ebbf71c93a3a105417beff68baafdfe9a747db6676b200a2f7dfecf74df37e681d9d8f96c4e3007b7999b5e,0x1249264a2493d72f0927d8d77f7f1c7fe9eb5764fa1a0dbebd85236e39d1d1ede6471c91860001bede4c6ae8347b794ea1acab9ee12fe274fbf8fff7cfe647dc,0x3cfefffdfff8ef152e2b9f57fe1bbaf7db8e335fc6dbbd7fe0a3957ac85932d6b126539996f66570996dab6d]) (by decide +kernel))))
  have e5:142 = n22d5.length:=by decide +kernel
  have f6:=S n22cfg (nx:=n22x5) q5 e5 rfl
  have q6:L n22T 6 n22d6:=(f6 n22d6 (Y n22h 46 256 [0x1319c47d36180d803a03318f66751cc791dc3a001d027600514006d900454086651b4d98d4574533a8a6b3b592d924de24d2249367133d136d0c4da09b7a4dadb,0x92b112a712492a51249a49924dcd5b12cd544824f4924968334d92e719c54d7102a6c43999499254e1fc91442a9b4d44ada4d92e6e047bb3b4d10a2c6148b91a,0x16489a4d669b76d361b7d6d96dc6cdb5a9026297e00740e80000b919cc32f4b7284c12ec00e80c015d063a0000802320428c7f2bcad7d4e6faaadf550beaa91,0x4f2dd230bd84ef3e4c0e777f46a3d54f376490a6f9ba00000740e69171b9ea5170b9048e4b03d7c1f8e80f4701c93d1da0cdb6db6c9ab5135a26db659466999e,0x4926062492412c9363165fa24d344904925a1cdb6db67aae47abdced6fb7cf3cf2db879bf4b37e0e0dbfdeb6fd9cfb2d1e28353a86aeb45b86b39e54e25e6e67,0x57a216226db65924924b6dea6dd4cdb0dbeb6cb6cf485a39a7739b0945d9cd84926130d12492c9965171da31ca0499de9261259a44a027f801d03a000093051,0x5b8dd2351aff36db6db0c001b6d936eb26d86db6dd655a56848001b2e666db452468000201d01812d60e744003dc6b48511454a3e83a00021131031b6db6c85,0x2494a792595badb7528fdf2949c24a4ac1258fb9bc6eee5e676bbcdc9868970b9f0316dc73936da4ce36dc5f91b1c63987d7d6e36e6e6e2b5354716665dd4ea2,0x4dab49bc4af55d0b37c1a1b01125aa6b8c2f7179fa82699255694dcfb8d1fbc4b4cf6c6bc6b0d8d909bef92cbeb11bbb971b9f0517d3e4eae2ee9e69922aba6a,0x5364992e6db69b25ce727d0d05f74344bccfa0d61ac506c8cf93ec4bab8ade3133]) (by decide +kernel))
  have e6:18 = n22d6.length:=by decide +kernel
  have f7:=S n22cfg (nx:=n22x6) q6 e6 rfl
  have q7:L n22T 7 n22d7:=(f7 n22d7 (U 64 85 [0xcf0ffc16f17b17217adaefb9d71f78d05177]) (by decide +kernel))
  exact AF n22B q7 (by decide +kernel)
def n23T:=0x1ae01ae01ae01ae
def n23R:List Nat:=[0,1,2,3]
def n23E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n23B:Bp n23T n23R n23E:=by decide +kernel
def n23z0:List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
def n23Z:List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok:AA n23R n23T n23Z :=
  (show AA n23R n23T n23z0 from zCons (mkMap (m:=0x4620) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zNil))))
def n23C:=(BC (JC 32 3 0x4100))
def n23X:=cutIndex n23Z n23C
def n23t:Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[1,2,3,5,7,8],[0,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp:TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg:Cf n23R n23T n23E n23t 3 6 10 n23X:=AD n23B n23tp (AB _ _) (by decide +kernel)
def n23d5:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L:Lo n23R n23T 6:=by
  have f5:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 4) rfl rfl
  have q5:L n23T 5 n23d5:=(f5 n23d5 (U 4 256 [0xaa5556500000000]) (by decide +kernel))
  exact AF n23B q5 (by decide +kernel)
def n24T:=0x1fe01fe01fe01fe
def n24R:List Nat:=[0,1,2,3]
def n24E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n24B:Bp n24T n24R n24E:=by decide +kernel
def n24z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n24Z:List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok:AA n24R n24T n24Z :=
  (show AA n24R n24T n24z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zNil))
def n24C:=(BC (JC 16 4 0x2312212110))
def n24X:=cutIndex n24Z n24C
def n24t:Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[1,2,3,4,5,6,7,8],[0,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp:TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg:Cf n24R n24T n24E n24t 4 8 8 n24X:=AD n24B n24tp (AB _ _) (by decide +kernel)
def n24d4:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L:Lo n24R n24T 5:=by
  have f4:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 3) rfl rfl
  have q4:L n24T 4 n24d4:=(f4 n24d4 (U 4 256 [0x39500000]) (by decide +kernel))
  exact AF n24B q4 (by decide +kernel)
def n25T:=0x1fbf0e001fbf0e
def n25R:List Nat:=[0,1,2,3,4]
def n25E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
theorem n25B:Bp n25T n25R n25E:=by decide +kernel
def n25z0:List SliceD:=[(0x55555555,6,[3,4,1,2],false),(0x22222222,3,[2,3,4],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,4,[4,3,0,2],false),(0xf0f0f0f,5,[4,0,1,3],true),(0xf0f0f0f0,6,[3,0,1,4],false),(0xff00ff,4,[4,0,1,2],false),(0xffff,5,[2,1,0,3],true)]
def n25z1:List SliceD:=[(0x88888888,3,[2,3,4],false),(0xa5a5a5a5,5,[1,3,0,4],false),(0x5050505,4,[4,1,3],true),(0x50505050,4,[3,4,1],false),(0xaa55aa55,6,[1,2,0,4],false),(0x550055,3,[4,1,2],false),(0x5555,3,[3,1,2],false),(0xc3c3c3c3,7,[4,3,0,1],false)]
def n25z2:List SliceD:=[(0x3030303,4,[4,0,3],true),(0x30303030,4,[3,0,4],false),(0xcc33cc33,8,[0,2,1,4],false),(0x330033,3,[4,0,2],false),(0xcccc3333,5,[0,3,2,1],false),(0xf0f00f0f,5,[0,1,3,2],false),(0xa050a05,4,[4,1,0],true),(0x22221111,4,[3,2,0],false)]
def n25z3:List SliceD:=[(0xc3c3,4,[0,3,1],false),(0x44114411,4,[4,2,1],false),(0xc030c030,5,[0,1,4],false),(0xcc33,4,[0,1,2],false),(0x44441111,4,[3,2,1],false),(0xf00f,4,[1,2,0],true),(0xf0000f,4,[0,1,2],false)]
def n25Z:List SliceD:=((n25z0 ++ n25z1) ++ (n25z2 ++ n25z3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok:AA n25R n25T n25Z :=
  (zAppend (zAppend (show AA n25R n25T n25z0 from zCons (mkMap (m:=0x42860) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x64301) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x35817) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x29064) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x82164) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x20864) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x8256) n18B n18L (by decide +kernel)) (zNil))))))))) (show AA n25R n25T n25z1 from zCons (mkMap (m:=0x64311) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x84626) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x27040) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x42160) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x86426) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x20640) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2640) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x35887) n21B n21L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n25R n25T n25z2 from zCons (mkMap (m:=0x27004) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x62104) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86462) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x20604) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x84682) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x86842) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x27047) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x62406) n2B n2L (by decide +kernel)) (zNil))))))))) (show AA n25R n25T n25z3 from zCons (mkMap (m:=0x4662) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x26460) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x64142) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x4642) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x62460) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4436) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x60642) n3B n3L (by decide +kernel)) (zNil))))))))))
def n25C:=(IC 48 (IC 16 (BC (JC 256 16 0x45316a916991d010388000612970203068580818)) (IC 16 (BC (JC 256 16 0x6b419261237a42699261794121450141915041237ac04261924179212140984521)) (BC (JC 256 16 0x42118e4212b89028448923896a238a8878238123214681614682844192694192)))) (IC 32 (IC 16 (BC (JC 256 16 0x63296b11622923798960922179691160298f41922351e08962928b6192218160114291)) (BC (JC 256 16 0x6923522151814522465144c94161922101c86146b2410146b141618345228f4522614652412392))) (IC 16 (BC (JC 256 16 0x6b91d887692a8963926929e8b060816622662165214847218a62924111874192)) (BC (JC 256 7 0x63622a87612a85602aa8f0a06b29)))))
def n25X:=cutIndex n25Z n25C
def n25t:Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[[]],[1,2,3,8,9,10,11,12,13,15,16,17,18,19,20],[0,4,5,6,7,14,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp:TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg:Cf n25R n25T n25E n25t 103 15 17 n25X:=AD n25B n25tp (AB _ _) (by decide +kernel)
def n25w:Code:=K 129 0x1fbc98c9cc3d148af5187b0973a64e4c8 1024 409 [0x1f31003f0c02307417659474908d105b35183e7d9a37ac3453035724986c8a47d13e669c852892055a1681e174833781f27709f19e007c10b7c5627d59306ded775ca6719b525444f116444a528c8e1fd32]
def n25h:Code:=K 207 0x74fcd23b646793272641fbe49939320bdc4c9c1ce99c993e4c60 128 585 [0x20015a0f629b57c649485f9b2e3bb3161ab95aa52a13e6ca8d01db36480f9d1e1b3c9365ca94c95e3bc6ed182e509d324447880a0a1159c1d389e2b745eb84a320ad304448b72d8b0dc382fd9ab161c274c552946865c47f78403]
def n25j:Code:=K 247 0x7fb642c55e4c9c99397c93272648e5dc43c2d9387d39135e4c9c987f066918 256 512 [0x482f6665635d4cd7122c1adc0f49e15c565452504f4d4a46403b3332201f1de2dfdb1b1715146457473c3734302e28272624221ed31067000a022b1c0e4e1362ddd4dedad6d003d95b513d38250c412d18e30b3936160dd8110905d561605f59554543423a312a2923214b01443f5ee0085a075853353e1904d2d106]
def n25g:Nat × PackedIx:=PX 32 20 1024 204 [0xc08c190458198c6210261083208c2200461104200006329421]
def n25d3:=F Wd 496 ((U 512 56 [0x723439aa57c3bbf3ee727353ef8773353ef8f7334671a7c3b99a1a0c3e1dccd0d047f09f42c821b]).take 35)
def n25x3:=(B n25d3)
def n25d4:=F Wd 496 (Y n25w 512 512 [0x3e70bce4979c026339170358f455cae55d2ef76f56395705d45abaf7b7dabaf737dbce4727253e4c58f44e48b979cae293fc0a0ff437bff5639563ee2f38a371,0x1fe8e2e49bfedeff650c2c5b016f397b90d79f0d7c81c9bb1c299b1245d9bce5ee4ee66f397b935db46b0d65f0f9b124de72f721ac5016f397b0a5cd58f41f6,0x4d13f9bff7747392de7273eda3586b2f87cd891daee4e])
def n25x4:=(B n25d4)
def n25d5_0:=F Wd 496 (Y n25w 512 512 [0x6470b173f7190017013f44e050b957243e702b93815082726a3e4e4d020ab9a5c446057bfd0de9fd5c92affae470d638515727715726b9573fd614b8ab94a371,0x19ae57bdcf12ae6976bdab81ae486b815eedeae4931ae06bfeb91c358e14567ae4ee2ae4d72ae7fac29728b597704e735702bebede9fd5c92f39204c7822e486b,0x27d7fd6c492ae4b7979b102bb1f7bffb2ee157091e2deae48faffad890d72de1adbc28ab9dcb98fe1c0a229cd5c9a0fb5702bbbed5c8f455c9dc55c])
def n25d5_1:=F Wd 496 (Y n25w 512 512 [0x17fb1e08b624957245055c9cf95727904c6b09f5ff5b121ae5bc723eaa3f3f50ff62d8816fc17b921ae67c298fe2b93886ae49362050bb1f5c92ae4b795723ee,0x1bbb3a5dc63fd3e8dfecbb0d65f0f9b125bce4b7b7ab91db46bffcd8920d5c94fb572690c7d7021873379dbd9eef0e9ee90e9cbe7b28])
def n25d5:=(n25d5_0 ++ n25d5_1)
def n25x5:=(I 64 (B n25d5_0) (B n25d5_1))
def n25d6_0:=F Wd 496 (Y n25w 512 512 [0x2d5c0ad7dab9213f823c7b83d5e455feae7f5cab1dfd724289c0a4415702ab9572bc49c0a8f93815af2ae051dfa18fae052bed5c90d73fae4855c58fae05004e,0x2d5c9a8fb5726810d5c0a351cd5c86b90a5cc46b815efb57029df6ae486f7b9fd72effd72428ab815b8ab8155cab95e3af6ac286c731f5c0a3bb572435c90a51,0x6b809f2ae0520ab8048a6ae053b0e63d5f5c0ac43570285dab9255c9023eb815b9ab925eb3def7008fae7ad88155daf7b847d7fd6c4af163eb8149039ab81508,0x9f5cf5b12435c96f0d72386b8c802])
def n25d6_1:=F Wd 496 (Y n25w 512 512 [0x418fe18f046bfeb62495725bcab91cad1c5a0fe3c6770c783fdc68f1a8b3ddf9d39f7be7b2f3dd51d3d543feb2fff5e50efcfe08f1e6c409f5cb01c13eb9770a,0xfab92debdffd9770bd5c9])
def n25d6:=(n25d6_0 ++ n25d6_1)
def n25x6:=(I 64 (B n25d6_0) (B n25d6_1))
def n25d7:=F Wd 496 (Y n25w 512 512 [0x6b9247f0478f59ef7bfeb6206b9533835cbb86b9214d5c0a4435702b735702abb572bc5ab8151f6ae056bdab814776ae05743570295f])
def n25x7:=(B n25d7)
def n25d8:=F Wd 496 ((U 512 56 [0x1c8cd58a650b]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L:Lo n25R n25T 9:=by
  have f3:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 2) rfl rfl
  have q3:L n25T 3 n25d3:=(f3 n25d3 (U 2 512 []) (by decide +kernel))
  have e3:8 = n25d3.length:=by decide +kernel
  have f4:=S n25cfg (nx:=n25x3) q3 e3 rfl
  have q4:L n25T 4 n25d4:=(f4 n25d4 (U 128 73 [0x36ec4a05190d7060c1db1e0c182060ec9e8a081451e0aa53bb54150a33c103a34ead7af501d9a7467839d283]) (by decide +kernel))
  have e4:55 = n25d4.length:=by decide +kernel
  have f5:=S n25cfg (nx:=n25x4) q4 e4 rfl
  have q5:L n25T 5 n25d5:=(A (f5 n25d5_0 (G 208 n25g (Y n25j 103 256 [0x16b605c1b731eb7de65dc1b836d75259d925a9b7259c3e7bb4b65b9b89b9a9b4b2686dd25495382a49d4ee09370bc1a85e08a85da181037c9554b755d67606d1,0x1c2aba31f529ffffbef2ffbd4abe25c53e0f12ad0ee21d472388a3fc138367114fee018b85294b76d6e2dbe269c6f8df7bcbb636f6dcffc0bb7326f6e2e39f6a,0x16f7deeee20f4dc9b9b2b32f4dd9bc37c760a8ecbcb7b760aeba96ccedd58779c67f7463e7f3f9fdd5a9493f894250281528e4d82a7ae7f2310285c2a3dc83abf,0x4e1eaeed27578a5291594a453a15b6b846949d57605d4ecfb08eb54ab2a28e168a24c3339355586c6fccbfef232f1afa74fa8ec3eb])) (by decide +kernel)) (f5 n25d5_1 (G 208 n25g (Y n25j 103 256 [0x7ab28ab2a565290f0576a916f0fa3cb397673711d3c038c605fdd7317022db184df3efbc724b738b73ba39c535f78e53c5b7c0be6db432529293a659c64a472,0x6fee94183728d0641819d714ffe21ff810326ef20338d901fbcbcf98271efcc4b08760c5c249b3fef4e45c5b7975d16e05b31cffe69daf28d6cf5b9f9f5bdc8b,0x30ce65e1bef65294de1785f78f78f7df796ff7eff7df0ae61b7c61f5c5f1e211cbb24b7c23e74c37172ed296a6d2c92ead2391cf6eb9c184f3e1befef3e1386f,0x38537de966f6e17df7df7de38e058a])) (by decide +kernel)))
  have e5:105 = n25d5.length:=by decide +kernel
  have f6:=S n25cfg (nx:=n25x5) q5 e5 rfl
  have q6:L n25T 6 n25d6:=(A (f6 n25d6_0 (Y n25h 103 256 [0x5c0b79ed64bd6a25e9225763b6f4878cde550ce4b9824b76a4a5f1a1a7fd2e9122f6ee890bea6336eb6764b8fc5db416c377c92fbbfcff58ec8d99b4f93f619,0x800383b1772c67fd1d28000039c1cfc00af418303d01e071cfc743ce71ce792abfbb95ada053b9c02aa60baaa864e36363afdb32b76ace65f1a3496e268da792,0x1e3c17b3c7d2c6739f9cfce75003a97b2e003b1004097f20d40000002ba9492b8e24bba24b5a0e802b5e97d51b9eccc95f3a17d2fe795c6eebddffc00073d10e,0x1bbfcdb6bcd81af77f9c075dfe08803fa029818f77c570a00732fc5c8be10204c01069aee4707e003c0c5c9bb0349cde60d75738000cfb554e279ce3b9ce03e,0x114050b80420accb4cd5c66e0661fa6c6c6aeb22ce6308bb06d853164db147b634c41873ff6c31eddb76dedbe2bdbdb84704f6addbc66f0063b7f4fda2ee10c49,0x1952ab28564cacf540fcaf29adc1bb530bf10f5004911f81df549a93d17d76beef9f943fa4c9fea7d42859233d9eacf40fcb5ea9a8fc759ef5a752f18b5ce5285,0x79cd1e7ccc9f1f3333333311999f3e76d06e6cdc21b695fbf7efdd9fe77c9f5fbbed67eef9fbb71375c65922850ebbfcb1555a00d557f6535f77ebf0a14489,0x1f62d0b6deb3b3bbbbbb376ef14fbb732ab77776bfaf5beb62efcd89ebb33bbbbc53ed69aab94005a7daaa6a6af7742bd4897233c674db49b9c370a6f4b799cf9,0x3c5cf80aaa141d7a75ef1c7ea2369ed3feb401428000857a60c0007302848e178381839968e71ce125f752befafbf7eeafdfbf777efdba155bbbbb575d5756dd,0xf763467ce5fce47f9fffafff9affe08fee5bf14ff143ff99ffeabfa1ff3f4c4f9f63eed193f4a6b9d71c4911444198311887e008c2cbacbacbf597eb21d65c,0x79bd86f3fffbbdde6f74d77bbfff8e79deecffffcdece6d495932ee698d2979e79e79e78de7bb51f487c31ec5bcdeef3cf3dcdee6f779eef3cf1ffdefd1f4b1,0x1e7fddffde0d5177f75de4bab78b6ff7566f8ecf5fcb69b9ff7ecffbb9426d4934c46234466f6b3ea09b1061cfd21be689fa722d2690dcd3a434ccd78469bc6f4,0x1feeffeabfafbc537eec0a1d697d75ebeeff55fd7fc43fffc7143d71c7bbe3d571407ffea96ab80b4fb554d475eee857a1fbd69007effbab6ffeb0fe2bf7aeea6,0xd0cb516ecdfbf8c4ff2ee6cea12bbbf7f9f792db0dea5c49b590ecefdfbf7eeefdf17e2bfde65fbbef45d7efdfbabf7effbbf764bfbbfede4af778eb4bebaf53,0x364ae8b5f7e4bf7f9da08d6c4dc71b]) (by decide +kernel)) (f6 n25d6_1 (Y n25h 103 256 [0x354d4d4d56caed2abaa3a1bdaf402d4c1993555fb555ce55002aa80e727bce739c55e719cfcfa9caa36279ce5d90140002d890140060014640194718867d3afd,0x8e284fff30ffc507d35728728fcd8dafdf24ee3d7ffbf299d0e56659a95999afdfe3810a95696aaa9a98e8ea9db6576955d5557aa0eaf40659e0afd5a3aaaa6a,0x58dafdfe38fc94defefd9a71cfe663a3afdb22b4cccd7effeb38e3f44212d3eaaaaab3ed333335fbe48ce3810842e38038a23c702bd0fc5b3f1efbfc715543d7,0x1e74e79f11b05dee7de7b8ea01fed7efffff7e005ffaa969f6aa95999999f6fdfe3810ac9116ddd3d9b1276776d6d777fddfbff0b7dd0ea157ae71aa5a7daaa3,0x1194541a6f303308e2948e0b55b9c3686ec2e010f29a97abd724afa82b4855e45e6a3a2f12a5f0db1b536dc5b4db9bb43716628ac96b209e13c2784f199f11e41,0x6e30ddddb95caeacdf56feadeadbf7e0b6ec3e9bb2776f5ddd9ddddad816dddf72fbebab37eeedd56baeab5d65ba02850001078c185bc372044791e8b13a6d48,0xe31ef7ecfff5f77dff3be9cbf67fff77bbddeef77bbff0155428378debedbba33c6d8d61ad3c73fc3f671a93fa98feb4fd65ecb9bb0fc6f09d9dd8adebbbb5,0x7f795446a6231767fd3f702de7e495f1a7896f9f27f208b8f4efff5febd01d7e29e72fffe385a750af4a4a5be51f8afdb7d4ef77f833f3cff5dda77bbf9fe3f9,0x13355d27f9655604c01ce394555e]) (by decide +kernel)))
  have e6:93 = n25d6.length:=by decide +kernel
  have f7:=S n25cfg (nx:=n25x6) q6 e6 rfl
  have q7:L n25T 7 n25d7:=(f7 n25d7 (G 208 n25g (Y n25j 103 256 [0x18973cb766d6a69cdd52b21d21acc14cfd8c958e624fb8d51a32b5b6cbfe9084239506318c6318c843c78f1e211f7d7beae8ac7a457342106d20da45748fb48,0x3a472a3efaf3c6e9166f48ae90836906d22ba47da435b5b5e5bb36a4846590b51b1c851b9b6cf0dd5d92d6452f690d9c5b62eedd1c5308e0e3218b7bb45e9b93,0x6ca8caeae7e4679f304c215840b07e04038c086706c1ad02e6b74da855f9a0335a05cd30541a140c2a1b1b1bf3d9a472a362108d8636c318c6d72a11b2af1e3c,0x4de5795e537a60ebe74ddaee9af85f0be17c2f85f03d7fb1afb7cc60cfb5bd2e6b7ba357b572b5d3cded6fb7b42efd7ad6d6d6b5be5afc0d9b1f908c1ad07c7c,0x48eaf2aead587a09071d2ecc7548a91522a416907688ed55a2806dee45c83bd7af5e72ae55c72b24dcad7ae78c78c78c78cf2f3879c06e6d6b7c99ca0d9b1ca,0x2930d2f5e4788e5ca47a3972cb265563995232cb84e14d3996e25b9998968f31a95d34f12be90c4c14cf9191ccc2816e0e51c9bd2108aa2fc7c7c7c7c7a6bcb3,0x4ab8ae5701d532c8e72a6238d53188f19caba6af7716d6b7cbc0aecbce5cb972e5c81a836a0efdfbf7712e26b84f36b4abdb5a5af8eafa23134a899189c69413,0x14d4751d2563f4749f5a3f7d1836e4e99d2bbd7af5e6f5a5b43b67d6d2360f78bbe30cee7c335de5ac4bafdc2faa37f46be9e2bd7d3c419d3c419d3c5f76b577e,0x62da02c9a034803181f1f0c6d21006d1901e7cfc1f068341a0a87c1a0fbe0fbe084694ed3484223950d425bb425749a41ac6b25ac9ab6ada4358d6d27d1fa298,0x826c10a551fdb74de56d443a4685aa9b412d646a1e69ad9f6e7ec64aeb086cd6f52dba611a8e36b1c16db071aa49b8886320ed1bc74ae20d686811ca8422ba0,0x14b49edc6e593630ae362e35e3578f23a23b5879172e78b9188308d1f1f1f1e972384d9cc70b32a8b958cab2c2e4649a85c4b84e1341a8dab6d6b41b2b501a21,0x1be9fbfa1be63d7fb7afb7eb843b0cc2b9655afcbbb7476aea585434476bcbc0bd7a39918ad99189cb972e5cb96b49b5036a3ee0613ef2cc87dc0709c2c3780dc,0x7ba7dfba673cc6359510d83d2eee7cb9af0dd5975536d743aed7ba3684da13684da1335bd6f4c6698dd3c62ee9bb2f743d3c69b77ebdb67dadfbe9fbedbe9f,0x16b5af2dd9b6adb6ab34ceeab3550d635b58d58fcd653bb2a3d9bb8b8b8ddcdee2e697771777714b16774e39d759f72ee1d67b67dab6cc39f62e7ca358b27c8b,0x619bd3bf778ef5ebd7a31b53be776c31f586067d14ebdd3f9c72b86dcacd372ae3959775aee54f38e3cb6caecdad])) (by decide +kernel))
  have e7:18 = n25d7.length:=by decide +kernel
  have f8:=S n25cfg (nx:=n25x7) q7 e7 rfl
  have q8:L n25T 8 n25d8:=(f8 n25d8 (U 128 73 [0x3568efcd5e757c95e957c758bec2d60b582d32b562f788ea23708e8236ab562360b11e3808]) (by decide +kernel))
  exact AF n25B q8 (by decide +kernel)
def n26T:=0x1ee01ee01ee01ee
def n26R:List Nat:=[0,1,2,3]
def n26E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n26B:Bp n26T n26R n26E:=by decide +kernel
def n26z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n26Z:List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok:AA n26R n26T n26Z :=
  (show AA n26R n26T n26z0 from zCons (mkMap (m:=0x6420) n2B n2L (by decide +kernel)) (zNil))
def n26C:=(BC (JC 16 5 0x4714412312110))
def n26X:=cutIndex n26Z n26C
def n26t:Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp:TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg:Cf n26R n26T n26E n26t 5 7 9 n26X:=AD n26B n26tp (AB _ _) (by decide +kernel)
def n26d4:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L:Lo n26R n26T 5:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4:L n26T 4 n26d4:=(f4 n26d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact AF n26B q4 (by decide +kernel)
def n27T:=0x3dc03dc03dc03dc
def n27R:List Nat:=[0,1,2,3]
def n27E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem n27B:Bp n27T n27R n27E:=by decide +kernel
def n27z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xa5a5,4,[1,0,3],false)]
def n27Z:List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok:AA n27R n27T n27Z :=
  (show AA n27R n27T n27z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6424) n2B n2L (by decide +kernel)) (zNil)))))
def n27C:=(BC (JC 32 7 0x23a70c288a4448208))
def n27X:=cutIndex n27Z n27C
def n27t:Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp:TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg:Cf n27R n27T n27E n27t 7 7 9 n27X:=AD n27B n27tp (AB _ _) (by decide +kernel)
def n27w:Code:=K 23 0x7c8e44 1024 409 [0x7c2007c9c042d8a530680d53266962]
def n27d3:=F Wd 496 ((U 512 56 [0xcd62ac50b]).take 4)
def n27x3:=(B n27d3)
def n27d4:=F Wd 496 (Y n27w 512 512 [0x278bc34bfc175fc165])
def n27x4:=(B n27d4)
def n27d5:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L:Lo n27R n27T 6:=by
  have f3:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 2) rfl rfl
  have q3:L n27T 3 n27d3:=(f3 n27d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3:1 = n27d3.length:=by decide +kernel
  have f4:=S n27cfg (nx:=n27x3) q3 e3 rfl
  have q4:L n27T 4 n27d4:=(f4 n27d4 (U 8 170 [0x14f686a02]) (by decide +kernel))
  have e4:4 = n27d4.length:=by decide +kernel
  have f5:=S n27cfg (nx:=n27x4) q4 e4 rfl
  have q5:L n27T 5 n27d5:=(f5 n27d5 (U 16 128 [0x87a91111111111020000000020010000]) (by decide +kernel))
  exact AF n27B q5 (by decide +kernel)
def n28T:=0x7f7f20007f7f2
def n28R:List Nat:=[0,1,2,3,4]
def n28E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
theorem n28B:Bp n28T n28R n28E:=by decide +kernel
def n28z0:List SliceD:=[(0x11111111,4,[2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,5,[2,3,0,4],true),(0xcccccccc,6,[2,3,0,4],false),(0xf0f0f0f,6,[3,4,0,1],false),(0xff00ff,6,[0,1,2,4],false),(0xffff,4,[1,0,3,2],true),(0xaa00aa,3,[1,2,4],false)]
def n28z1:List SliceD:=[(0xaaaa5555,5,[2,3,1,0],false),(0x3030303,4,[4,0,3],true),(0xc0c0c0c,4,[3,4,0],false),(0x330033,4,[4,0,2],true),(0xf000f,3,[4,0,1],false),(0xf0f,3,[3,0,1],false)]
def n28Z:List SliceD:=(n28z0 ++ n28z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok:AA n28R n28T n28Z :=
  (zAppend (show AA n28R n28T n28z0 from zCons (mkMap (m:=0x64200) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86431) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x94206) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x84216) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x42086) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6825) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x60431) n0B n0L (by decide +kernel)) (zNil))))))))) (show AA n28R n28T n28z1 from zCons (mkMap (m:=0x84268) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x27004) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x42016) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x20704) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x20064) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n0B n0L (by decide +kernel)) (zNil))))))))
def n28C:=(IC 16 (BC (JC 128 16 0x4061a88b491219202c48d10185020e3008)) (BC (JC 64 3 0x116169668)))
def n28X:=cutIndex n28Z n28C
def n28t:Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[[]],[1,4,5,6,7,8,9,10,12,13,14,15,16,17,18],[0,2,3,11,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp:TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg:Cf n28R n28T n28E n28t 19 15 17 n28X:=AD n28B n28tp (AB _ _) (by decide +kernel)
def n28w:Code:=K 19 0x73898 1024 409 [0x66962800a37c1dc3050b4c9c8]
def n28d5:=F Wd 496 ((U 512 56 [0x1dce466ac4c1]).take 5)
def n28x5:=(B n28d5)
def n28d6:=F Wd 496 (Y n28w 512 512 [0x193b594ef0a9dacd])
def n28x6:=(B n28d6)
def n28d7:=F Wd 496 ((U 512 56 [0x1c8cd58a650b]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L:Lo n28R n28T 8:=by
  have f5:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 4) rfl rfl
  have q5:L n28T 5 n28d5:=(f5 n28d5 (U 16 128 [0xd20b02b0c2ccb]) (by decide +kernel))
  have e5:1 = n28d5.length:=by decide +kernel
  have f6:=S n28cfg (nx:=n28x5) q5 e5 rfl
  have q6:L n28T 6 n28d6:=(f6 n28d6 (U 32 102 [0x354400000a0101400026c0244912088220444204052a6050122480404210020c6318c4318c4318d031906311ce728000380002804010020380630008400000,0x610002900011488020003]) (by decide +kernel))
  have e6:3 = n28d6.length:=by decide +kernel
  have f7:=S n28cfg (nx:=n28x6) q6 e6 rfl
  have q7:L n28T 7 n28d7:=(f7 n28d7 (U 32 102 [0x82609791e47a48f7908320c8320c8f1b8839aaaa4aa0923d4f7906e21283]) (by decide +kernel))
  exact AF n28B q7 (by decide +kernel)
def n29T:=0xaee00000aee
def n29R:List Nat:=[0,1,2,3,4]
def n29E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10),(4,1,17)]
theorem n29B:Bp n29T n29R n29E:=by decide +kernel
def n29Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok:AA n29R n29T n29Z :=
  zNil
def n29C:=(BC [])
def n29X:=cutIndex n29Z n29C
def n29t:Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp:TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg:Cf n29R n29T n29E n29t 0 8 24 n29X:=AD n29B n29tp (AB _ _) (by decide +kernel)
def n29d4:=F Wd 496 ((U 512 56 [0x1c8cd58a650b]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L:Lo n29R n29T 5:=by
  have f4:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 3) rfl rfl
  have q4:L n29T 4 n29d4:=(f4 n29d4 (U 2 512 []) (by decide +kernel))
  exact AF n29B q4 (by decide +kernel)
def n30T:=0x22e022e022e022e
def n30R:List Nat:=[0,1,2,3]
def n30E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n30B:Bp n30T n30R n30E:=by decide +kernel
def n30z0:List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false),(0xaa55,4,[0,1,2],false)]
def n30Z:List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok:AA n30R n30T n30Z :=
  (show AA n30R n30T n30z0 from zCons (mkMap (m:=0x4271) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x642) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n6B n6L (by decide +kernel)) (zNil)))))
def n30C:=(BC (JC 32 4 0xc4100))
def n30X:=cutIndex n30Z n30C
def n30t:Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp:TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg:Cf n30R n30T n30E n30t 4 5 11 n30X:=AD n30B n30tp (AB _ _) (by decide +kernel)
def n30w:Code:=K 23 0x7391c4 1024 409 [0x5899a0be007cdc04c98e0f1f042c82]
def n30d2:=F Wd 496 ((U 512 56 [0x589043c]).take 3)
def n30x2:=(B n30d2)
def n30d3:=F Wd 496 (Y n30w 512 512 [0x5f70b98c9f1d])
def n30x3:=(B n30d3)
def n30d4:=F Wd 496 (Y n30w 512 512 [0x12babee627c84f99d])
def n30x4:=(B n30d4)
def n30d5:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L:Lo n30R n30T 6:=by
  have f2:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 1) rfl rfl
  have q2:L n30T 2 n30d2:=(f2 n30d2 (U 2 512 []) (by decide +kernel))
  have e2:1 = n30d2.length:=by decide +kernel
  have f3:=S n30cfg (nx:=n30x2) q2 e2 rfl
  have q3:L n30T 3 n30d3:=(f3 n30d3 (U 8 170 [0x24]) (by decide +kernel))
  have e3:3 = n30d3.length:=by decide +kernel
  have f4:=S n30cfg (nx:=n30x3) q3 e3 rfl
  have q4:L n30T 4 n30d4:=(f4 n30d4 (U 16 128 [0x1526497600430]) (by decide +kernel))
  have e4:4 = n30d4.length:=by decide +kernel
  have f5:=S n30cfg (nx:=n30x4) q4 e4 rfl
  have q5:L n30T 5 n30d5:=(f5 n30d5 (U 16 128 [0x217124a2186120021001050000]) (by decide +kernel))
  exact AF n30B q5 (by decide +kernel)
def n31T:=0xa22ee000a22ee
def n31R:List Nat:=[0,1,2,3,4]
def n31E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,17,21),(3,2,10),(4,2,18)]
theorem n31B:Bp n31T n31R n31E:=by decide +kernel
def n31z0:List SliceD:=[(0xaaaaaaaa,4,[3,1,2,4],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xf0f,3,[0,1,3],false),(0xc3c3c3c3,6,[0,1,3,4],false),(0xf0f0,3,[0,1,3],false),(0xa050a05,4,[0,1,4],false)]
def n31Z:List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok:AA n31R n31T n31Z :=
  (show AA n31R n31T n31z0 from zCons (mkMap (m:=0x83651) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86442) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x62042) n6B n6L (by decide +kernel)) (zNil)))))))))
def n31C:=(BC (JC 64 8 0xe30208a9610800))
def n31X:=cutIndex n31Z n31C
def n31t:Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[[]],[1,2,3,5,6,7,9,13,17,19],[0,4,8,10,11,12,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp:TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg:Cf n31R n31T n31E n31t 8 10 22 n31X:=AD n31B n31tp (AB _ _) (by decide +kernel)
def n31w:Code:=K 61 0x1ea89f9327263924 1024 409 [0x1f078012801f57219a589f47cdb86899e65d0d3c8da304821c84e101eb701030bc107c9f142d32]
def n31d4:=F Wd 496 (Y n31w 512 512 [0x11af6576b8899e7cf7513dd21af7441dee89dbeecc991137be84abdd33857a609d2d4ff4c9ca])
def n31x4:=(B n31d4)
def n31d5:=F Wd 496 (Y n31w 512 512 [0x377489f564307bbfcef5227ba446dee912b7ba216f744cdee912af74c9d224fee910a])
def n31x5:=(B n31d5)
def n31d6:=F Wd 496 ((U 512 56 [0x1c8cd58a650b]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L:Lo n31R n31T 7:=by
  have f4:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 3) rfl rfl
  have q4:L n31T 4 n31d4:=(f4 n31d4 (U 8 170 [0x36]) (by decide +kernel))
  have e4:14 = n31d4.length:=by decide +kernel
  have f5:=S n31cfg (nx:=n31x4) q4 e4 rfl
  have q5:L n31T 5 n31d5:=(f5 n31d5 (U 32 102 [0x1417503530421098c11046610cc660c50104d568c415102108853109e2318c020022148026042132026085413256a08a2041822]) (by decide +kernel))
  have e5:13 = n31d5.length:=by decide +kernel
  have f6:=S n31cfg (nx:=n31x5) q5 e5 rfl
  have q6:L n31T 6 n31d6:=(f6 n31d6 (U 32 102 [0x8e4368822284450cc430a9348846b80c22104080040700c0c100a10380f]) (by decide +kernel))
  exact AF n31B q6 (by decide +kernel)
def n32T:=0x3dcdc0003dcdc
def n32R:List Nat:=[0,1,2,3,4]
def n32E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
theorem n32B:Bp n32T n32R n32E:=by decide +kernel
def n32z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[2,4,0,3],false),(0x5050505,4,[1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xaa00aa,4,[1,2,4],false)]
def n32Z:List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok:AA n32R n32T n32Z :=
  (show AA n32R n32T n32z0 from zCons (mkMap (m:=0x86420) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x48206) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x60421) n2B n2L (by decide +kernel)) (zNil)))))))
def n32C:=(BC (JC 64 6 0x828608400))
def n32X:=cutIndex n32Z n32C
def n32t:Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[2,3,4,6,7,10,11,12,14,15,16,17],[0,1,5,8,9,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp:TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg:Cf n32R n32T n32E n32t 6 12 20 n32X:=AD n32B n32tp (AB _ _) (by decide +kernel)
def n32d6:=F Wd 496 ((U 512 56 [0x1c8cd58a650b]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L:Lo n32R n32T 7:=by
  have f6:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 5) rfl rfl
  have q6:L n32T 6 n32d6:=(f6 n32d6 (U 8 170 [0x2c9246db6db6c9249249249240080000400000040]) (by decide +kernel))
  exact AF n32B q6 (by decide +kernel)
def n33T:=0x18e018e018e018e
def n33R:List Nat:=[0,1,2,3]
def n33E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n33B:Bp n33T n33R n33E:=by decide +kernel
def n33z0:List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0xff,4,[0,1,2],false),(0xa5a5,4,[1,0,3],false)]
def n33Z:List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok:AA n33R n33T n33Z :=
  (show AA n33R n33T n33z0 from zCons (mkMap (m:=0x4620) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x642) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x6424) n2B n2L (by decide +kernel)) (zNil))))))
def n33C:=(BC (JC 64 11 0x11494505049810814105021448600))
def n33X:=cutIndex n33Z n33C
def n33t:Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[[],[0]],[1,2,3,7,8],[0,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp:TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg:Cf n33R n33T n33E n33t 11 5 11 n33X:=AD n33B n33tp (AB _ _) (by decide +kernel)
def n33w:Code:=K 53 0x1fc98c9c89b4c8 1024 409 [0x891c06e19c3b0cdf47c9f1701b86398952a007c1624c90b7cdc36f5b36448c22d9a]
def n33d3:=F Wd 496 ((U 512 56 [0xcd4ca1670]).take 4)
def n33x3:=(B n33d3)
def n33d4:=F Wd 496 (Y n33w 512 512 [0x239dd5c72d6bce68edbdea3ca34254e329d1194e08ca77f329d7cca71f329dbcca72f])
def n33x4:=(B n33d4)
def n33d5:=F Wd 496 ((U 512 56 [0x381f4d9e6be79ac4d8be59ab152a650b]).take 14)
def n33x5:=(B n33d5)
def n33d6:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L:Lo n33R n33T 7:=by
  have f3:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 2) rfl rfl
  have q3:L n33T 3 n33d3:=(f3 n33d3 (U 2 512 []) (by decide +kernel))
  have e3:1 = n33d3.length:=by decide +kernel
  have f4:=S n33cfg (nx:=n33x3) q3 e3 rfl
  have q4:L n33T 4 n33d4:=(f4 n33d4 (U 16 128 [0x11101905b75a8602]) (by decide +kernel))
  have e4:14 = n33d4.length:=by decide +kernel
  have f5:=S n33cfg (nx:=n33x4) q4 e4 rfl
  have q5:L n33T 5 n33d5:=(f5 n33d5 (U 64 85 [0x110a208a04491f01400904458004e1d411009308104100104098094131404458000f0920845409870070000080012d30473521025c3080000943002002000000,0x101041044041]) (by decide +kernel))
  have e5:4 = n33d5.length:=by decide +kernel
  have f6:=S n33cfg (nx:=n33x5) q5 e5 rfl
  have q6:L n33T 6 n33d6:=(f6 n33d6 (U 32 102 [0x91c108a2120a02081a12018010160]) (by decide +kernel))
  exact AF n33B q6 (by decide +kernel)
def n34T:=0x3c4f40003c4f4
def n34R:List Nat:=[0,1,2,3,4]
def n34E:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,0,4),(3,4,12),(4,0,16)]
theorem n34B:Bp n34T n34R n34E:=by decide +kernel
def n34z0:List SliceD:=[(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,6,[2,1,3,4],false),(0x11111111,4,[2,4,3],false),(0xf0f0f0f,5,[1,4,0,3],false),(0xff00ff,6,[0,2,1,4],false),(0xffff,4,[2,0,3,1],false),(0x22222222,4,[2,4,3],false),(0xaa00aa,4,[2,1,4],false)]
def n34z1:List SliceD:=[(0xf000f,4,[4,0,1],false)]
def n34Z:List SliceD:=(n34z0 ++ n34z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok:AA n34R n34T n34Z :=
  (zAppend (show AA n34R n34T n34z0 from zCons (mkMap (m:=0x86420) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x86241) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x46200) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x48026) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x80462) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x6295) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x46201) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x60241) n2B n2L (by decide +kernel)) (zNil))))))))) (show AA n34R n34T n34z1 from zCons (mkMap (m:=0x20064) n2B n2L (by decide +kernel)) (zNil)))
def n34C:=(IC 16 (BC (JC 128 16 0x6b428a448dca091462281c4021722003020c265418)) (BC (JC 64 10 0x63259c166662d9428b61299198761298496505a61)))
def n34X:=cutIndex n34Z n34C
def n34t:Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[[]],[2,4,5,6,7,10,14,15,16,17],[0,1,3,8,9,11,12,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp:TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg:Cf n34R n34T n34E n34t 26 10 22 n34X:=AD n34B n34tp (AB _ _) (by decide +kernel)
def n34w:Code:=K 73 0x1fe4c60dc474764e4c8 1024 409 [0x431083809825069b64e07279df07219a07a007d5f1639626e1f37c90b781f47b9e9715c46dd6f4d48f234741bd32]
def n34h:Code:=K 53 0x1be51c866f2630 32 819 [0xeb051f28944c5168244e293735977aec0]
def n34d4:=F Wd 496 (Y n34w 512 512 [0x79c7ccaf8ef95f4e33684cc9409d90bfdd90afdd908fdf9c575])
def n34x4:=(B n34d4)
def n34d5:=F Wd 496 (Y n34w 512 512 [0x78f8dc7a2994f7a29962a7bd8c6759f1fb4c7b67b5099e9de13bd216477a4288ef884bddf108239eab213fbbe216fbbe217577a425f])
def n34x5:=(B n34d5)
def n34d6:=F Wd 496 (Y n34w 512 512 [0x2fac7abc7b67a2909de90923bd212f])
def n34x6:=(B n34d6)
def n34d7:=F Wd 496 ((U 512 56 [0x1c8cd58a650b]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L:Lo n34R n34T 8:=by
  have f4:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 3) rfl rfl
  have q4:L n34T 4 n34d4:=(f4 n34d4 (U 16 128 [0xb]) (by decide +kernel))
  have e4:9 = n34d4.length:=by decide +kernel
  have f5:=S n34cfg (nx:=n34x4) q4 e4 rfl
  have q5:L n34T 5 n34d5:=(f5 n34d5 (U 64 85 [0x1a8840c31040c31010c10480cf3840db7c31081c40cc0a088324311d2440dc2431211034db2431040c384310d1035955165575d559b79654b40311a243103103,0xc3249]) (by decide +kernel))
  have e5:19 = n34d5.length:=by decide +kernel
  have f6:=S n34cfg (nx:=n34x5) q5 e5 rfl
  have q6:L n34T 6 n34d6:=(f6 n34d6 (Y n34h 26 64 [0x8ead7dee3dc848948db7bfb0bdfaca5fffad7e68ca7635b82a38eb2d9dfc0181a4bfff181fbdbf6d7ed9b261a43bdfb2f6c366c0760077d36ccdc37a33bf64b6,0x2e16cd2663012d04af92ce4bfd87f3cbe5fd7affcbeb2fff80e978b71b8dcdb0c03623ca76d045456d75d56d7a8]) (by decide +kernel))
  have e6:6 = n34d6.length:=by decide +kernel
  have f7:=S n34cfg (nx:=n34x6) q6 e6 rfl
  have q7:L n34T 7 n34d7:=(f7 n34d7 (U 32 102 [0x52549d03c048100d8fa35247f50c03e00851988320c8301466200c318ca3]) (by decide +kernel))
  exact AF n34B q7 (by decide +kernel)
def n35T:=0x3c603c603c603c6
def n35R:List Nat:=[0,1,2,3]
def n35E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n35B:Bp n35T n35R n35E:=by decide +kernel
def n35z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,3,2],false),(0xf0f,4,[0,3,1],false),(0xff,4,[0,2,1],true),(0xc3c3,4,[3,0,1],true),(0xf00f,4,[0,1,2],false)]
def n35Z:List SliceD:=n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok:AA n35R n35T n35Z :=
  (show AA n35R n35T n35z0 from zCons (mkMap (m:=0x6420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4631) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x463) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2774) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n6B n6L (by decide +kernel)) (zNil)))))))
def n35C:=(BC (JC 64 6 0xa18810200))
def n35X:=cutIndex n35Z n35C
def n35t:Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[],[1,2,6,7,8,9],[0,3,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp:TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg:Cf n35R n35T n35E n35t 6 6 10 n35X:=AD n35B n35tp (AB _ _) (by decide +kernel)
def n35d5:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L:Lo n35R n35T 6:=by
  have f5:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 4) rfl rfl
  have q5:L n35T 5 n35d5:=(f5 n35d5 (U 8 170 [0xb529246d2001000040000]) (by decide +kernel))
  exact AF n35B q5 (by decide +kernel)
def n36T:=0x2aeeea002aeeea
def n36R:List Nat:=[0,1,2,3,4]
def n36E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,6,22)]
theorem n36B:Bp n36T n36R n36E:=by decide +kernel
def n36z0:List SliceD:=[(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,4,[4,3,1,0],false),(0xf0f0f0f0,4,[0,1,3,4],false)]
def n36Z:List SliceD:=n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok:AA n36R n36T n36Z :=
  (show AA n36R n36T n36z0 from zCons (mkMap (m:=0x86412) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x35079) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n14B n14L (by decide +kernel)) (zNil))))
def n36C:=(BC (JC 32 3 0x2200))
def n36X:=cutIndex n36Z n36C
def n36t:Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[],[1,3,5,6,7,9,10,11,13,14,15,17,19,21],[0,2,4,8,12,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp:TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg:Cf n36R n36T n36E n36t 3 14 18 n36X:=AD n36B n36tp (AB _ _) (by decide +kernel)
def n36d5:=F Wd 496 ((U 512 56 [0x1c8cd58a650b]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L:Lo n36R n36T 6:=by
  have f5:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 4) rfl rfl
  have q5:L n36T 5 n36d5:=(f5 n36d5 (U 4 256 [0x90]) (by decide +kernel))
  exact AF n36B q5 (by decide +kernel)
def n37T:=0x1fffb0001fffb0
def n37R:List Nat:=[0,1,2,3,4]
def n37E:List (Nat × Nat × Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
theorem n37B:Bp n37T n37R n37E:=by decide +kernel
def n37z0:List SliceD:=[(0x55555555,6,[2,1,3,4],false),(0x22222222,4,[2,3,4],false),(0x33333333,6,[0,3,2,4],true),(0xcccccccc,6,[0,3,2,4],false),(0xf0f0f0f0,4,[1,0,3,4],false),(0xff00ff,6,[0,1,2,4],true),(0x11111111,4,[4,2,3],true),(0x44444444,4,[3,2,4],false)]
def n37z1:List SliceD:=[(0x88888888,4,[2,3,4],false),(0x50505050,3,[1,3,4],false),(0x550055,3,[4,2,1],false),(0x330033,4,[2,0,4],true),(0xf000f0,3,[1,0,4],false),(0xf0f00f0f,5,[3,0,1,2],false),(0x88884444,4,[3,2,0],false),(0x50500505,4,[3,1,2],false)]
def n37z2:List SliceD:=[(0x30300303,4,[3,0,2],false)]
def n37Z:List SliceD:=(n37z0 ++ (n37z1 ++ n37z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok:AA n37R n37T n37Z :=
  (zAppend (show AA n37R n37T n37z0 from zCons (mkMap (m:=0x86240) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x64201) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x94603) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x84613) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x86134) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x80753) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x27400) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x62410) n2B n2L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n37R n37T n37z1 from zCons (mkMap (m:=0x64211) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x64130) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x20460) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x60305) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x60134) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x82864) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x62416) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x62640) n2B n2L (by decide +kernel)) (zNil))))))))) (show AA n37R n37T n37z2 from zCons (mkMap (m:=0x62604) n2B n2L (by decide +kernel)) (zNil))))
def n37C:=(IC 16 (BC (JC 128 16 0x304144043520343001c0e2c086141048)) (BC (JC 256 8 0x6a19806a297868196811682970)))
def n37X:=cutIndex n37Z n37C
def n37t:Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[[]],[4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20],[0,1,2,3,6,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp:TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg:Cf n37R n37T n37E n37t 24 16 16 n37X:=AD n37B n37tp (AB _ _) (by decide +kernel)
def n37w:Code:=K 25 0x1c9f124 1024 409 [0x1c8669624c9f21c9e705e0054c987c10b]
def n37d5:=F Wd 496 (Y n37w 512 512 [0x1777444eed129dd256])
def n37x5:=(B n37d5)
def n37d6:=F Wd 496 (Y n37w 512 512 [0x2eeefddda2277494ee90f4ee916])
def n37x6:=(B n37d6)
def n37d7:=F Wd 496 ((U 512 56 [0x1c8cd58a650b]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L:Lo n37R n37T 8:=by
  have f5:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 4) rfl rfl
  have q5:L n37T 5 n37d5:=(f5 n37d5 (U 16 128 [0x9]) (by decide +kernel))
  have e5:3 = n37d5.length:=by decide +kernel
  have f6:=S n37cfg (nx:=n37x5) q5 e5 rfl
  have q6:L n37T 6 n37d6:=(f6 n37d6 (U 32 102 [0x83618ec304241808020084580e3180043008348421384e70840708400404413842118c2131821180212002148429ad6d5bda95c529408449a89091a4c902680,0x527084410843a09c260982118467384240802118400384200053a0c62108a31125318ce46198688e5100100842ceb38701c8567584e619867]) (by decide +kernel))
  have e6:5 = n37d6.length:=by decide +kernel
  have f7:=S n37cfg (nx:=n37x6) q6 e6 rfl
  have q7:L n37T 7 n37d7:=(f7 n37d7 (U 32 102 [0x695a5ce39b2b5ad694c330ccd1b4c37986670c8320caa1b483d106450d431a863]) (by decide +kernel))
  exact AF n37B q7 (by decide +kernel)
def n38T:=0x8ee08ee08ee08ee
def n38R:List Nat:=[0,1,2,3]
def n38E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n38B:Bp n38T n38R n38E:=by decide +kernel
def n38z0:List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n38Z:List SliceD:=n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok:AA n38R n38T n38Z :=
  (show AA n38R n38T n38z0 from zCons (mkMap (m:=0x6042) n20B n20L (by decide +kernel)) (zNil))
def n38C:=(BC (JC 16 1 0x0))
def n38X:=cutIndex n38Z n38C
def n38t:Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp:TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg:Cf n38R n38T n38E n38t 1 7 9 n38X:=AD n38B n38tp (AB _ _) (by decide +kernel)
def n38d4:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L:Lo n38R n38T 5:=by
  have f4:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 3) rfl rfl
  have q4:L n38T 4 n38d4:=(f4 n38d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n38B q4 (by decide +kernel)
def n39T:=0x1a001a001a001a
def n39R:List Nat:=[0,1,2,3]
def n39E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n39B:Bp n39T n39R n39E:=by decide +kernel
def n39z0:List SliceD:=[(0x3333,4,[0,2,3],false)]
def n39Z:List SliceD:=n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok:AA n39R n39T n39Z :=
  (show AA n39R n39T n39z0 from zCons (mkMap (m:=0x6402) n6B n6L (by decide +kernel)) (zNil))
def n39C:=(BC (JC 16 5 0x4614514214110))
def n39X:=cutIndex n39Z n39C
def n39t:Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp:TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg:Cf n39R n39T n39E n39t 5 3 13 n39X:=AD n39B n39tp (AB _ _) (by decide +kernel)
def n39d4:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L:Lo n39R n39T 5:=by
  have f4:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 3) rfl rfl
  have q4:L n39T 4 n39d4:=(f4 n39d4 (U 8 170 [0x23000440]) (by decide +kernel))
  exact AF n39B q4 (by decide +kernel)
def n40T:=0x7f007f007f007f0
def n40R:List Nat:=[0,1,2,3]
def n40E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n40B:Bp n40T n40R n40E:=by decide +kernel
def n40z0:List SliceD:=[(0xaaaa,4,[2,1,3],false)]
def n40Z:List SliceD:=n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok:AA n40R n40T n40Z :=
  (show AA n40R n40T n40z0 from zCons (mkMap (m:=0x6241) n2B n2L (by decide +kernel)) (zNil))
def n40C:=(BC (JC 16 5 0x4714412312110))
def n40X:=cutIndex n40Z n40C
def n40t:Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp:TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg:Cf n40R n40T n40E n40t 5 7 9 n40X:=AD n40B n40tp (AB _ _) (by decide +kernel)
def n40d4:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L:Lo n40R n40T 5:=by
  have f4:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 3) rfl rfl
  have q4:L n40T 4 n40d4:=(f4 n40d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact AF n40B q4 (by decide +kernel)
def n41T:=0x7f807f807f807f8
def n41R:List Nat:=[0,1,2,3]
def n41E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n41B:Bp n41T n41R n41E:=by decide +kernel
def n41z0:List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n41Z:List SliceD:=n41z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok:AA n41R n41T n41Z :=
  (show AA n41R n41T n41z0 from zCons (mkMap (m:=0x6421) n3B n3L (by decide +kernel)) (zNil))
def n41C:=(BC (JC 16 3 0x2212110))
def n41X:=cutIndex n41Z n41C
def n41t:Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp:TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg:Cf n41R n41T n41E n41t 3 8 8 n41X:=AD n41B n41tp (AB _ _) (by decide +kernel)
def n41d4:=F Wd 496 ((U 512 56 [0xcd58a650b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L:Lo n41R n41T 5:=by
  have f4:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 3) rfl rfl
  have q4:L n41T 4 n41d4:=(f4 n41d4 (U 4 256 [0x24000]) (by decide +kernel))
  exact AF n41B q4 (by decide +kernel)
def n42T:=0x3fdd22003fdd22
def n42R:List Nat:=[0,1,2,3,4]
def n42E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,18,22),(3,0,8),(4,0,16)]
theorem n42B:Bp n42T n42R n42E:=by decide +kernel
def n42z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0x44444444,4,[3,2,4],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xf0f0f0f0,6,[0,3,1,4],false),(0xff00ff,4,[4,0,2,1],false),(0x88888888,4,[3,2,4],false),(0x50505050,4,[3,1,4],false),(0xc0c03030,4,[0,3,1],false)]
def n42Z:List SliceD:=n42z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok:AA n42R n42T n42Z :=
  (show AA n42R n42T n42z0 from zCons (mkMap (m:=0x86420) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x62410) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x68052) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x84162) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x20684) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x62411) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x62140) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x64162) n6B n6L (by decide +kernel)) (zNil)))))))))
def n42C:=(BC (JC 64 9 0x19d965670e10a08800))
def n42X:=cutIndex n42Z n42C
def n42t:Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[],[1,5,8,10,11,12,14,15,16,17,18,19,20,21],[0,2,3,4,6,7,9,13,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp:TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg:Cf n42R n42T n42E n42t 9 14 18 n42X:=AD n42B n42tp (AB _ _) (by decide +kernel)
def n42d6:=F Wd 496 ((U 512 56 [0x1c8cd58a650b]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L:Lo n42R n42T 7:=by
  have f6:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 5) rfl rfl
  have q6:L n42T 6 n42d6:=(f6 n42d6 (U 16 128 [0x81716444441446415522122142444400030010010000000200]) (by decide +kernel))
  exact AF n42B q6 (by decide +kernel)
def n43T:=0x344ee000344ee
def n43R:List Nat:=[0,1,2,3,4]
def n43E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,16,20),(3,1,9),(4,0,16)]
theorem n43B:Bp n43T n43R n43E:=by decide +kernel
def n43z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,4,2,3],false),(0xf0f0f0f,6,[1,0,4,3],false),(0xf0f0f0f0,4,[1,0,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0xf0f,3,[1,0,3],false),(0x99999999,5,[0,2,4,3],false),(0x5050505,4,[1,3,4],false)]
def n43z1:List SliceD:=[(0x330033,3,[0,4,2],false)]
def n43Z:List SliceD:=(n43z0 ++ n43z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok:AA n43R n43T n43Z :=
  (zAppend (show AA n43R n43T n43z0 from zCons (mkMap (m:=0x86420) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x48602) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x68024) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x86124) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x6024) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x68422) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n2B n2L (by decide +kernel)) (zNil))))))))) (show AA n43R n43T n43z1 from zCons (mkMap (m:=0x40602) n0B n0L (by decide +kernel)) (zNil)))
def n43C:=(BC (JC 128 11 0x8245c104522820300060428))
def n43X:=cutIndex n43Z n43C
def n43t:Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[],[1,2,3,5,6,7,10,14,16,17],[0,4,8,9,11,12,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp:TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg:Cf n43R n43T n43E n43t 11 10 22 n43X:=AD n43B n43tp (AB _ _) (by decide +kernel)
def n43d6:=F Wd 496 ((U 512 56 [0x1c8cd58a650b]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L:Lo n43R n43T 7:=by
  have f6:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 5) rfl rfl
  have q6:L n43T 6 n43d6:=(f6 n43d6 (U 16 128 [0x56082029026062001a15151901821033730566502201431]) (by decide +kernel))
  exact AF n43B q6 (by decide +kernel)
def n44T:=0x7f8fa0007f8fa
def n44R:List Nat:=[0,1,2,3,4]
def n44E:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,0,16)]
theorem n44B:Bp n44T n44R n44E:=by decide +kernel
def n44z0:List SliceD:=[(0x11111111,4,[2,3,4],false),(0xaaaaaaaa,4,[3,1,2,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0x22222222,3,[3,2,4],false),(0xa0a0a0a,3,[3,1,4],false),(0xaaaa5555,5,[2,1,3,0],false),(0xc0c0c0c,4,[0,3,4],false)]
def n44z1:List SliceD:=[(0x330033,4,[4,0,2],true)]
def n44Z:List SliceD:=(n44z0 ++ n44z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok:AA n44R n44T n44Z :=
  (zAppend (show AA n44R n44T n44z0 from zCons (mkMap (m:=0x64200) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x83641) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x63401) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x63041) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86248) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x64012) n2B n2L (by decide +kernel)) (zNil))))))))) (show AA n44R n44T n44z1 from zCons (mkMap (m:=0x20704) n2B n2L (by decide +kernel)) (zNil)))
def n44C:=(BC (JC 128 9 0x406001c182081408))
def n44X:=cutIndex n44Z n44C
def n44t:Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[],[1,3,4,5,6,7,11,12,13,14,15,16,17,18],[0,2,8,9,10,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp:TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg:Cf n44R n44T n44E n44t 9 14 18 n44X:=AD n44B n44tp (AB _ _) (by decide +kernel)
def n44d6:=F Wd 496 ((U 512 56 [0x1c8cd58a650b]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L:Lo n44R n44T 7:=by
  have f6:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 5) rfl rfl
  have q6:L n44T 6 n44d6:=(f6 n44d6 (U 16 128 [0x888851515515514242424213244207060606061501042032]) (by decide +kernel))
  exact AF n44B q6 (by decide +kernel)
def n45T:=0x5a5ad0f200fad0f2
def n45R:List Nat:=[0,1,2,3,4,5]
def n45E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,1,9),(4,3,19),(5,21,53)]
theorem n45B:Bp n45T n45R n45E:=by decide +kernel
def n45z0:List SliceD:=[(0xaaaaaaaaaaaaaaaa,8,[4,2,5,1,3],false),(0x3333333333333333,9,[4,5,3,0,2],false),(0xcccccccccccccccc,8,[5,3,4,0,2],false),(0xf0f0f0f0f0f0f0f,5,[3,5,1,4,0],false),(0xf0f0f0f0f0f0f0f0,7,[3,5,1,0,4],true),(0xff00ff00ff00ff,7,[1,0,4,5,2],true),(0xff00ff00ff00ff00,8,[1,4,0,5,2],false),(0xffff,4,[3,0,1,2],true)]
def n45z1:List SliceD:=[(0x3333000033330000,6,[0,2,5,3],false),(0xffffffff,6,[2,0,1,4,3],false),(0xffffffff00000000,8,[1,3,4,0,2],false),(0x2222222222222222,4,[2,4,5,3],false),(0x8888888888888888,6,[5,3,4,2],false),(0xa0a0a0a0a0a0a0a,4,[3,1,5,4],true),(0xa0a0a0a0a0a0a0a0,4,[3,1,5,4],false),(0xaa00aa00aa00aa,5,[2,4,1,5],true)]
def n45z2:List SliceD:=[(0xaa00aa00aa00aa00,5,[2,4,1,5],false),(0xaaaa,3,[3,1,2],true),(0x2222000022220000,3,[3,5,2],true),(0xaaaaaaaa,4,[2,1,4,3],false),(0xaaaaaaaa00000000,6,[1,3,4,2],false),(0x3030303030303030,5,[3,5,4,0],true),(0xc0c0c0c0c0c0c0c0,4,[3,5,0,4],true),(0x33003300330033,5,[0,4,5,2],true)]
def n45z3:List SliceD:=[(0xcc00cc00cc00cc,5,[0,4,5,2],true),(0x3300330033003300,6,[2,4,5,0],false),(0xcc00cc00cc00cc00,6,[4,0,5,2],false),(0x3333,3,[2,0,3],false),(0xcccc0000cccc0000,6,[0,2,5,3],false),(0x33333333,4,[2,0,4,3],false),(0xcccccccc,4,[3,4,0,2],false),(0x3333333300000000,6,[4,3,0,2],false)]
def n45z4:List SliceD:=[(0xcc00cc00000000,4,[0,4,2],true),(0xf00ff00ff00ff00f,7,[1,4,5,2,0],false),(0xf000f000f000f000,4,[4,1,5,0],true),(0xf0f00f0ff0f00f0f,7,[5,0,1,3,2],false),(0x3030000030300000,3,[3,5,0],true),(0xf0f0f0f00f0f0f0f,7,[4,1,0,3,2],false),(0x33000000330000,4,[0,5,2],true),(0x3300000033000000,4,[0,2,5],false)]
def n45z5:List SliceD:=[(0xff00ff00000000,6,[1,0,4,2],true),(0xff00ff0000000000,6,[1,0,4,2],false),(0xffff00000000,4,[3,0,1,2],true),(0x88008800880088,4,[2,5,4],true),(0x8800880088008800,4,[2,5,4],false),(0x8888000088880000,3,[3,5,2],true),(0x88888888,3,[2,4,3],false),(0x2222222200000000,3,[3,4,2],true)]
def n45z6:List SliceD:=[(0xaa00aa00000000,4,[4,1,2],true),(0xaa00aa0000000000,4,[4,1,2],false),(0xaaaa00000000,3,[3,1,2],true),(0xc0c00000c0c00000,3,[3,5,0],true),(0xcc000000cc0000,4,[0,5,2],true),(0xcc000000cc000000,4,[0,2,5],false),(0x33003300000000,4,[0,4,2],true),(0x3300330000000000,4,[2,4,0],false)]
def n45z7:List SliceD:=[(0xcc00cc0000000000,4,[0,4,2],true),(0x333300000000,3,[2,0,3],false),(0x8844884488448844,5,[0,4,5,2],false),(0x2222111122221111,6,[5,3,0,2],false),(0x2222222211111111,8,[4,3,0,2],false),(0xa0a0a0a050505050,5,[0,3,1,4],true),(0x8282828282828282,6,[1,5,4,3],true),(0xc300c300c300c300,6,[4,0,5,1],false)]
def n45z8:List SliceD:=[(0x8888888822222222,6,[2,4,1,3],false),(0xc0c0c0c03030303,4,[4,1,3,0],false),(0xc0c0c0c030303030,6,[3,1,0,4],true),(0xcc00cc00330033,6,[0,4,1,2],true),(0xcc00cc0033003300,7,[0,4,1,2],false),(0xf00ff00f,6,[1,2,0,4],false),(0xf00ff00f00000000,5,[1,4,0,2],true),(0xa0a00a0aa0a00a0a,4,[1,2,5,3],false)]
def n45z9:List SliceD:=[(0xf0000f00f0000f,5,[1,0,5,2],true),(0xf0f00f0f00000000,5,[2,1,3,0],false),(0xa0a0a0a00a0a0a0a,6,[2,1,4,3],false),(0xc0c0c0c00c0c0c0c,5,[0,4,3,2],false),(0xf000f0000f000f,6,[1,0,4,2],true),(0xf0f000000f0f,4,[3,0,1,2],true),(0xaa0000aaaa0000aa,5,[1,2,5,3],false),(0xcc0000cccc0000cc,6,[3,0,5,2],false)]
def n45z10:List SliceD:=[(0xf00000f0f00000f,4,[5,3,1,0],false),(0xaaaa00000000aaaa,6,[1,3,4,2],false)]
def n45Z:List SliceD:=(((n45z0 ++ n45z1) ++ (n45z2 ++ (n45z3 ++ n45z4))) ++ ((n45z5 ++ (n45z6 ++ n45z7)) ++ (n45z8 ++ (n45z9 ++ n45z10))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok:AA n45R n45T n45Z :=
  (zAppend (zAppend (zAppend (show AA n45R n45T n45z0 from zCons (mkMap (m:=0x72a491) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x536b09) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x374b19) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x49306b) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x4b2169) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x970a35) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x951b37) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x2865) n5B n5L (by decide +kernel)) (zNil))))))))) (show AA n45R n45T n45z1 from zCons (mkMap (m:=0x718503) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x8a274) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x174b29) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x758301) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x374911) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x682041) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x683141) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x940371) n7B n7L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n45R n45T n45z2 from zCons (mkMap (m:=0x941271) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x2641) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x412701) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x68251) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x164831) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x472109) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x492117) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x750803) n15B n15L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n45R n45T n45z3 from zCons (mkMap (m:=0x750813) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x751208) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x731915) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x6204) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x718513) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x68204) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x53917) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x134907) n4B n4L (by decide +kernel)) (zNil))))))))) (show AA n45R n45T n45z4 from zCons (mkMap (m:=0x150613) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x74992b) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x621159) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x3b8b65) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x412107) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0xb38b47) n44B n44L (by decide +kernel)) (zCons (mkMap (m:=0x510603) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x711402) n6B n6L (by decide +kernel)) (zNil)))))))))))) (zAppend (zAppend (show AA n45R n45T n45z5 from zCons (mkMap (m:=0x170835) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x171935) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x102865) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x560311) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x561211) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x412711) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x46211) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x142701) n0B n0L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n45R n45T n45z6 from zCons (mkMap (m:=0x120751) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x121651) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x102641) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x412117) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x510613) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x711412) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x150603) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x151206) n2B n2L (by decide +kernel)) (zNil))))))))) (show AA n45R n45T n45z7 from zCons (mkMap (m:=0x151613) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x106204) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x753913) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x374907) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x734907) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x294162) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x579221) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x731995) n23B n23L (by decide +kernel)) (zNil))))))))))) (zAppend (show AA n45R n45T n45z8 from zCons (mkMap (m:=0x748271) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x526059) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x492147) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x750873) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x751973) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x84437) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x158827) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x648431) n8B n8L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n45R n45T n45z9 from zCons (mkMap (m:=0x780825) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x126248) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x268251) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x956913) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x870835) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x802865) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x788431) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x733915) n23B n23L (by decide +kernel)) (zNil))))))))) (show AA n45R n45T n45z10 from zCons (mkMap (m:=0x255069) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x664831) n4B n4L (by decide +kernel)) (zNil)))))))
def n45C:=(IC 192 (IC 96 (IC 48 (IC 16 (BC (JC 512 16 0x6a14b40a6a0905c30160704c22220680c1e07058)) (IC 16 (BC (JC 512 16 0x60048a0411809087825080c0122704054181a0c8)) (BC (JC 512 16 0x4740de1d0f84420a30e50943306300b801044092004c20260012a0)))) (IC 16 (BC (JC 512 16 0x82462123cc5188280c60263400164100c30047643d23b220910b28c9978224c6408e79)) (IC 16 (BC (JC 1024 16 0xb06002880e15a1a80011201224c6150a1a204c5911c7a701013964472091db1633e5891d32)) (BC (JC 1024 16 0x4378501a98e4078901e140385a06b286c9800a20006506928598796620519516608801))))) (IC 48 (IC 16 (BC (JC 1024 16 0x36105e16834600115c1ac21ae2000a0d0960220288101604002880c1469a511a14438582000a)) (IC 16 (BC (JC 1024 16 0x47685891da2463860918e223606298de2622586a345f0820459079642058079621e50501e2)) (BC (JC 1024 16 0x64880c91a29a88c02a20312010580c9643455868786c9000244306c50002a64000a95000240006b90002)))) (IC 16 (BC (JC 1024 16 0x2056504a1686a78a9a2032921e88c085147945206ba000aa08c02a8a300ab0440c88c01aa8c02a40)) (IC 16 (BC (JC 1024 16 0x8c0a500c9808c02a2029888c0290c614630600228c02a24216a7862990d2ae880ca9a300a697a59021)) (BC (JC 1024 16 0x608868610228210a5188640ca8a1022208c02a310de2886178a10216120512300a2008680408c02a0021)))))) (IC 96 (IC 48 (IC 16 (BC (JC 1024 16 0x448e02902380a8419e11228e02901a9e26634628318e0269a2832a28e029ac298c2202a1c216086628)) (IC 16 (BC (JC 1024 16 0x6802540445858021b268029608e220298a198a640ca059212b2680a992118c200299228326332482380a)) (BC (JC 1024 16 0xb2440ca321c22866032a3847565b07e19031442e6c1a02a68985a941890a5a1410c08581)))) (IC 16 (BC (JC 1024 16 0x2100480b984440c9121032806002a30844258809401050841642e670440c5a5418d4078a1119)) (IC 16 (BC (JC 1024 16 0xa28402a0809618a48509722b22422864078911e16830510d12230488b9848008901800a9a23829)) (BC (JC 1024 16 0x4442508ae8a02ac59032860c51159ae8802a2009881b8418b14a250452613e504516b3048649))))) (IC 48 (IC 16 (BC (JC 1024 16 0x62906198a42208002902000aa68002ac8800a8c40789a14988146c0800a6078610318a6078aaa10327622809)) (IC 16 (BC (JC 1024 16 0x9822989e26a5269a080aaa860c9d0ae8202911394618de18b14688617859210324758450)) (BC (JC 1024 16 0x682e482100a8f0a512100a848708aaa302ab26a0aa09a1e2521a8f9689050e496b90625a02a627862851)))) (IC 16 (BC (JC 1024 16 0x6b5062451216e5a549b1200291211ae20029ad4944026788e442e881000a4002482180a860268a180a)) (IC 16 (BC (JC 1024 16 0xb32002aaa3c2ab06a0aa3912228264849a889328c442eac19032428651e29aa640caa19032aa2002aa4800a866b50ac99032)) (BC (JC 64 1 0x2cd932)))))))
def n45X:=cutIndex n45Z n45C
def n45t:Tabs:=((Index.flatten n45C).map (mkCut true n45Z),[],[[]],[1,4,5,6,7,12,14,15,17,19,20,21,22,23,33,36,37,38,39,44,46,47,49,51,52,54,57,59,60,62],[0,2,3,8,9,10,11,13,16,18,24,25,26,27,28,29,30,31,32,34,35,40,41,42,43,45,48,50,53,55,56,58,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp:TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg:Cf n45R n45T n45E n45t 369 30 34 n45X:=AD n45B n45tp (AB _ _) (by decide +kernel)
def n45w:Code:=K 129 0x1ff8a0f64912f58729b0f921b9e993118 1024 409 [0x148421521394c428d57cdf140d0430592408fe64d537d9f07bd0b720f57607202d877d1df58482555057dcda2d4f4794cd2681173d99061f57c9627a9e03e58c5dceb1d4540509b1cdcc7401c4ca007199a]
def n45h:Code:=K 739 0x7dae18fea4f263278989f095e898ec3af264e4c8fe4c64e271a1c56e90eed52724627ff9327263926ab24e174ca27bc9319cf9327264f264e4c86df9327264f264e4c9f264e272645fc99393279327264f9327139327932724cfcaa20 512 455 [0xe4c1a39c58835b00016200d986370f2583dc0b94b1e8b04aafd026b2a70974a09a4c9f8801a271442730451fcf26b1c8482041a8516cb58479b46cc20f2e9204d3a0f513429d4e66f2f974ae1d0582395b8c5622e16e885499cc03b11072b355772ed407122d8248c9421d5545610d924e3a198202a020a014e56379a1c8e190480d16f714a32c55e290ae8e973e8b93685168a82e04035c6b7439342df6eb6d34190bc5824cec2476391c4d23b9b0a8551f9083f70b75b6d886409246a381f0986512732089e378e335800d051cd286a2308e34f6561714c9e6f3a8c96bb3d86b556aa52e9146a24fe7d38994c6592991c8a431d8cc5e2d1388c42190a8440e04d537838b301803f9f8fa7c3d5dae96db65b0d76a34da2cf6733196ca6330d82bf5aad162ad55a9d48a250a752a91469a4d063245bed569b455ea752a8d3e9d4c4c06293419e4ee6d3396c96411f8f4622b1486bfdfaf97a3c5e0df6eb598ebd52a8d1c803d9c0dc663297888431e0c05e25b35769b4a944260f065927d393d9a3c9dee359ab950923c188bebe3e0c418e85795ca65b13d703a112d0a02c01]
def n45j:Code:=K 931 0x7fe26f264e4c7923d56447c98b47615a1e77244fc22aa764daf264e4c87923eff264e4c9e4c9c993e4c9c993c99389f264e4c9e4c9c993f264e4c9e264f24c8fe4c6326349d5d07628eae867b27139270bd227f898dda09f64c1e4c98eb3e4c9c993c98c97e26251f2da2a68eb0e2d52758762728 1024 409 [0xc0d8037470cdd657105008d5c941a84608d1a3d873d07402b05c29b74d289e1300acf0ded978a3a82dd6f55dd76e037781916b59d61569565514b521465113f4f9384c9314b37209b5335459daf3e260160612948d224851d4651745913445104310a4210340901400fe3f0fa3e0f53b4e936cd9360d7350d3344cf338cc32cca318c3304bf2d4b42c4ad2aca7290a22849d25491234691a0631216f5a9695a15754d525454f5394c525414f13b4d9334b5254811f4791845514434ff3f4f93d0f13c0df374d631cbd294a3238801ec701b8661945e110430f0300bc255995d5354a4a10941d062c89f2713d4d0f23bce32cc062b8a8248781885f2f87c14f88e08e82bc57df763d0f42dbf6807411cd73ddb05b09d5ce30e70c45a0b01b20f45ddf7605730000b61851b43c4bd78740a80f380b92587a1604a57d404d52a3845d1409a2647e1038d0d001d901a4c04edb45104c09d207fd18791ac3904028cd08a1055051565dc34404b38da95823c6d0db8330b87ccc03de8ba24385da762e2c89d703d22002ceb84df9424e9394dd2f4b92b43905410e5370c5310b82dca919c600ec2207159554ee2eca00107111560490c9210752ab89dc75413780cbf390e833dfc560856449f861c9633cc05d3347cc7320648711f7c03351d2c8bcdcf70a48c5895ed98521bf360ad47d4007cec971f75acfc0bd4b56d278ee0417,0x3790bb4ed849b2155b50d2642cfb3acda340c82f0b024c76090ec390e2348771b054d3c550fc4207d705b96d5b358d341e08373d9c86204490d4380f832448e6d7f5d2084fdec0e]
def n45g:Nat × PackedIx:=PX 128 96 16384 146 [0x5a1e68c3c783330c13a740dbc3820cc46141224403022262650a05012e8058a022408a408008e040d4012aa0402e838a8606204010c542065054b81285450a5a04302de04104025c1060ecda34060a64c28042020c1c18404782012e5d9812a519b302cc0b11a340842c58601040408c66b42032851881020c0ad021c082102038103bcb015acc38606058b102346810254a81183020454a8a95025818302181020c043870c18081]
def n45d3:=F Wd 496 ((U 512 56 [0x71b076281fc2bf5381fc79099287c7a09b27073e1eaa9c0fe3538187033f0e8589f618]).take 31)
def n45x3:=(B n45d3)
def n45d4:=F Wd 496 ((U 512 56 [0x417c7a16287fcac5f4a9c0fe5d0b13fbe56281a8fe5627ba083818f8742c50bf9722c5030e02fe1c6cd589fc07f866ac50339fc6c55381873e39aa9c0c3006,0x7f7c7916281bf3e3d0b142fe5c8b140d37f1e4587e7effa71aa7f3e454a0699f8f22c503287c7916280fcba1627a7cb909b4113be3c8b140c9a1cf8722c4fb,0xf871ac50b3b093e1d0e658a17f1e6723e7c6c258be5c8c4587e5effa71b1153f9723115281fc7dff4e87cf9fc8f9f438d62f9742c50bf9722c503f9722c502,0x1eaec742c50bf87abb1c8f97ab8d84b17c7d5c6c454e07f0f57438d627f7c38d9aaafcbd5c6a9c0d33f0e366b1103f8f1b35034c9cfe1c6b142cec69]).take 221)
def n45x4:=(B n45d4)
def n45d5_0:=F Wd 496 (Y n45w 512 512 [0x6e7ee230dc56e1b8bd41b8d770dc75229f4631a9f718a09e3ee31412c7dc460fc4e4f718a4e41387b8adc50230e250637a0c66207c3d18cc40d87b8c527205c,0xbf235cdfc6a3c146212c3cac61b89ff0dc290ddbb86ef70dc3b86e2b714f9431868c290d1b770d1bdc3461dcc6e27b88edc1f8794831bea0deefb8a2581691e9,0xdca2554637d18dff7d18eddfd5c6fdf463d53fab8efef137186e37e1b8efe29fd5c61b8c5188d47eae6e37955c61b8edc504f0fd5cdc6f2ab8c371db86e3d50a,0x1acd4cfdc7ee1b8c770e237c60711bdf03743f1fbadea45189fa135f])
def n45d5_1:=F Wd 496 (Y n45w 512 512 [0x9e520d0fc7f52931befaaff551f406f8281f41abfbbe520d6efb88df78f9431925f4635363ed194cf7b11eae2271acca4cfdade1186e31486e3ddc3777b8a31,0x1b8c348df86e35df54fb8add318f2ab8c368d66a67ee3b70dc7aaa97dc679c7dc5ea0dc4fcab8fb89f93f1f293186eb3537b86eb3530ee1a47aabfbee232660a,0xe0dcd21b653570dcfff77dc4700c7f6f2e20b48f4dcfdc476efbab185ea7cac6497dc46d7c7ca4c61bacd4dee1b8addfbcaae30dc76ebbbee2353e3ee35363da,0x6c4d7c4d4])
def n45d5_2:=F Wd 496 (Y n45w 512 512 [0x5778741bdde837bbf524f60df7bbc4fd5cdc6fbeabfd54d6f527418ced8741bdd547ea52637f551f406fbddfd54c3bdfced23d2555f1329306eaee06567f98a,0x80f49abbea0cfffb9caaa0c3b9ed194c9c6a0cfef6566520c6fa837bbea0c3bdb9fa9498dfd547d01be0a0d5fddf711b771f9fab9b8d773d1bddfaf30f637bbf,0x65207bd973467a0d57c7f5735fb9bbec7fad975f8fdcdd763f4657307a136b78467ebb79713e520c6ff9efa1343d09a81b944aaa0089406e1407567a0d297894,0x6fa13283d34cf5d372ff427ab8ff424e343d09])
def n45d5:=(n45d5_0 ++ (n45d5_1 ++ n45d5_2))
def n45x5:=(I 64 (B n45d5_0) (I 64 (B n45d5_1) (B n45d5_2)))
def n45d6_0:=F Wd 496 (Y n45w 512 512 [0x29c8270f7118a310461d06303e1ee3141a3198dc5f751a831a7205c3d4188c0987b88c55c4058718bce92f039de42379f8846f2f1a978c5e66a78de6a491800c,0xdf4d65a2fd35060df559eaa3373433458b344ef88df5062b77d97a8d4468c461b88df8a7dc4628c5f506309e3ea0c612c7dc462ae29c9ee3141a3198dc5f5063,0x1691e9b9f1351b65cc461a8d4c5ea0dc5e453da2fd3467fab88c3462b70d18bc86e231462fa318d4fb8c5068c66213c7dc6283463310965c4f71183f01b87b691,0x350614beeb3506dddf751a8315bbea0c5ea78c46aa7dc466bc7d188c6f8f])
def n45d6_1:=F Wd 496 (Y n45w 512 512 [0x17f5519406f8efefb135913533f734bf68a6aefdcff30dd46a637e1ba8d4c77f14fbeab3d546501be7d032835730d97a8d4c628c42587ba8d4189ff7dd185371,0x3503e2501bbe80eac141a5211281fe935737d418dff7d418eddfd546501be7d06ae6fdf4637ebcc7d8c6fd778f418c2831bf525f60df1bc5e831aa9f7467e5ec,0x9c71f5063bfbeb35318a7d46a0c662351ee4b955418df50637fdf5063b77f5531bf7f5531dfdf751a98df86ea3531dfc53ee3146213c3df426bfd09a8fdc972a,0x1a33fcdf46324bea0c6fdf463])
def n45d6_2:=F Wd 496 (Y n45w 512 512 [0x1bab93f7144b1fb8a1f861b88edc3711fa83711f90dc46fc365ea3531aee1b88d4781b88d3181b2f51a98ea4348f390dc461fc14627eabfd547c4d644d418c6a,0x17dd46a0c6297dd46a0c7bbbe8c47ea7b546324befaacf5531aeefb88d438fbeab3d54c61a835bd4be8c462cc7d97691e9acb5533f6cb8cf6f0bd46f1f33351,0x17ee697ee7f9d4bee23553ea6232c63ea346232ae3ee2327e3da2fd3531dfc51efa6abfd3551fb38d66cbca44e35060f8b0bdcd0cd198cc41a3143b0ded518c7f,0x226a6])
def n45d6_3:=F Wd 496 (Y n45w 512 512 [0x123f53dab8c92fa988db18f68bf4d4cfdcd2cdcff230d4c5ea7efb88dfb531f711bf6663ec4d644d4cfdcd2fdcff35ddf51a311ea9f751a988de2fb1371d48a,0x6bf68ca644b489c6a60b573485ab9fe1bb946cb95566e4b955464aa866d9333f51a3563083714430df751a988dff7d4c6297d4c7bbbecbd46a234623b77dcff,0x4f6311f92b61ea0c4fcab87ba30a5f7467464d47b6a8c1a819a2c713f27e1fa691eba6a63bf9ee68c4644c3dcd188c7b87a8313fe2ac3d4188c5387b12d33671,0x6c6f352aa3ca418ce387a988df9af0e834a4cc587a8313f2f61ea0c4658c])
def n45d6_4:=F Wd 496 (Y n45w 512 512 [0x17e8c2e60d8d290d81cd7f2fba073892fba073f17dd1bcea9f60df3f62bf978d49ea0c679c3ca418d6a3b48305069ce05069361bd06237ef418d777a0c752aa,0x1237eb1c3dd046adc3d418d4d87ba39c46a1c3db5596aa0c1ba37fe7aa3f55311beee2350e3c4f60df1bc52787be84d7fa13530506949beeb365ea0d6efb06e39,0x359eb65188df5062b77d418bd4fce8311bf6961ee68c46ccc3d4c46fd9787be84d7fa13530506949aee7a311bf5d61ec6235c61d06237eb6c3f5711bf5a61ea6,0x1a831eee7b691be9acb45fa6a0c1beab3d54668b16689df11db9e8cff23f51ec5b3357f27a8311bb70f5062b7da8f6311f96e61ee8c29d24fd348f5d35307ab9,0x89])
def n45d6_5:=F Wd 496 (Y n45w 512 512 [0x7a2aa8f89ed623d5cd67a39519a9adc66a67703e55458be5544ef83506ad606e68cff233b45fa6a0c1beab3d54c46ff9ea0c4706c3f551f135063149faa98f77,0xb3624e2cdb48df49557ecb8994cb45fa6e51127145a2fd2555067ca419a5f506af63da40fa0c6e694be520cff7d185cdffbfa13dbc66cbf572cdf4555feae51,0x37d0969fbe8e34368f529fe84b4cf471a81b691be9b9])
def n45d6:=((n45d6_0 ++ (n45d6_1 ++ n45d6_2)) ++ (n45d6_3 ++ (n45d6_4 ++ n45d6_5)))
def n45x6:=(I 192 (I 64 (B n45d6_0) (I 64 (B n45d6_1) (B n45d6_2))) (I 64 (B n45d6_3) (I 64 (B n45d6_4) (B n45d6_5))))
def n45d7_0:=F Wd 496 (Y n45w 512 512 [0x3991ab91f97d188f497b5467e8d5c8dfbe8c461188fc868c46ffe2fa311868c46fd497d188c2311f978bc6f352f188fce72fa311cd4f6a8c77f78c47e491800c,0x26fa8311bf7d4188cc5f74bd4188ee29c9ee8c46b7c7d8c46a482b0f751a831dc40b87b2fe4ca31180f0f74bd4188ee202c3d0756237d18c52f6867c6ffdf039,0x351a831797d97a8d44697a83118a7de4d2f5062331b89ec69491bec623550430fd3cb88c1f87a8311dc41d87b2fd3ca3118370f65f9d946230661eea37935062,0xf4d41837d567aa8cd89a889a819a2c59a277cfd19a5fa33fdfa834fe46fb])
def n45d7_1:=F Wd 496 (Y n45w 512 512 [0x50623da9f506237efba8de4d418ea5f5011e72fb2f51a88d2f5062314627b188fc925f746235be3ec6235242f87a83119885b0f50631a8f6d237d3596aa0c771,0x43787b691be9acde4b45fa6a0c1beab3d54679d951bc7c40cd162cd406ecd13be7eea35033506aefd41a7f237d188c7f7d4188eddf74bd4188fcbe8c46497d,0x351a33fc8df7118fefa988fd4fba8d4c47e5f51a311925f751bc9a88d4188dfbeeb365ea63a97dd46a623ce5f751bc9a88d4188efe28f6311f9f8bec623f248c,0xd4d5df])
def n45d7_2:=F Wd 496 (Y n45w 512 512 [0x13dd1bff37dd046f17dd1bcd49230f74639a88d87a83118df0f6311f91b61ea0c462cc3db4cdf4d7ecbb48f4d4c1b13591351913503352cb99fb9a5fbbab918a,0x68c4652c3dd188ca387b6a8c1a819a2c711bee8c4fc9f87bc968bde4f4d4183793d54679794335058b3501bb3504ef88efe7ba31192f0f746232561ee8c4649c,0x6a0c46fba313f2f61ee8c465dc3dd188cb587ba31195f0f751a83119570f6d50fdd17560d4188df74621fdf7467ec6ae5e5f74627efba317c66a3dd188ca787b,0x37463a9551faa8ca037c46fba318a5f7411bc7393b550637d418ea4e387a99fbbab919af0f635723f2fba311fc4d587])
def n45d7_3:=F Wd 496 (Y n45w 512 512 [0x27ac3dd1ab99e30f746233be1ee5565aa831bee8c6297dd046f17d418c3746f352b51edaa306e8d39c0d2e819a2c73f6357237d188c7f7d8c47e5f746237eaa,0x1419fe6fb06efdd039c1ba33486c6afe5f746f2497dd1bcfc5f746f2a8c7dd1bcbc6a4f7463d250387b1ab91bee8c46fcfd87b6a87ee8bab1bee8c46fdf7463a9,0x906e8c51fc0dd18a3386fb06f99b15c8fcbee8c46497dd188dd58fba08fe2f13dd18d0d87ba31a170f65faa8fde489a81fba2cd9835033458e690dd1a521ba8d,0x6e8c47e53d87a8311a770f751a8311bee8c47e7547b6a8c1ba37fe1bc9a819ba2c59ba0df3f7434bf7457])
def n45d7_4:=F Wd 496 (Y n45w 512 512 [0x6c623f8bee8c46cac7dd188d918a49ea0c46fd6987ba311fc56187a8311bf7dd188fe2afc3db5460dd1bff35461ea6237ddc47e54387b1ab91f97dd188fe2a0c,0x27a311bf5e61ee8c46fd7787ba311bf5ce1edaa31bedaa33f506237eb7c3dd188df746237eb6c3db5460dd1a7b81a833f63577ee8d3f91bedaa33f506237ef,0x13dd188da187ba311b3f0f746236761edaa1fba2eac1ba37fe1ba350b03740e5fbece23506237db5467ea0c46ffe27a8311bf6661ee8c47a4b270f506237ec8c,0x8cff7ea0d3f91bee8c4ffc7dd189f58fba311b9f1f746236fe3f3db5460df6728c46fb6a8cfd408d16388dfb530f7462369e1ee8c46fba311bf6961ee8c46d1c,0x35058b3501bb3504ef9fa811a2c734bf506aefd4])
def n45d7_5:=F Wd 496 (Y n45w 512 512 [0x9edaa306a0c46fba3179d24f746236ce1edaa306a0c46d6c3de4b45ef27a6a0c1b6a8cd21b6a8d5c3793d5466f27af85ef27a985ef279d85f97951b9a8311bf,0xdd188ddd87135067ea0cff23da8f740e711bab0f746ae6e8c3dd188fcb970f506237dd18bcb8f0f746ae46e2c3dd188dc387ba311b830f746236f61ea0c46dbc,0xbf70f50623f51eda0cd8bab570d8d5fff0f551913503280dd9b06e39668c2e3362d599fb1aad8fd8d297ec0e5941ab91f93db5596aa0c1ba37fe1ba07388c927,0x37462384e41f0f65ea0c1ba33486e8d5cc527b2f5063ddcf751bc9a8311db9ee8c46ffc])
def n45d7_6:=F Wd 496 (Y n45w 512 512 [0xbe82d58fdd163cc1ba8d41ab181a5d0694844d40ff5533f635732b868d297f86a6a6e13ee8c520c7dd18a3b8fba3146f0ced54182d519a4c7f3de4d4188dff,0xdb5596aa07ee8bab3fdf740e77fefbe84b3ecce9e57fa1351fbb947d19d3c46caab3e2c2fdac2f793725ef24aaa07c4d406efdd186c7ee8bfe3f501d4fdd176c,0x50368ca66f244b4889e946cb9c6a3f774b8036d5178c0db543f746430ea0dd16cc0dd16bc0db5459b33ee5565aa81f6a8b1cd2fb6a87ee8c6e694bee8b666aef,0x6cbf4d33d74d])
def n45d7:=((n45d7_0 ++ (n45d7_1 ++ n45d7_2)) ++ ((n45d7_3 ++ n45d7_4) ++ (n45d7_5 ++ n45d7_6)))
def n45x7:=(I 192 (I 64 (B n45d7_0) (I 64 (B n45d7_1) (B n45d7_2))) (I 128 (I 64 (B n45d7_3) (B n45d7_4)) (I 64 (B n45d7_5) (B n45d7_6))))
def n45d8_0:=F Wd 496 (Y n45w 512 512 [0x1237e17c3dd46f26a0c47713d837cfdd19a5fb1ab91bee8c46b50430f746237e0ac3b5460d1ab91be97188fcbe8c46fdf463a97d188f397d188efef188c21800c,0x1ba3118db0f7462315e1ee8c46fdf74623bf8830f759b2f519a83118a3d8c47e5f746237efba311dfc3787ba8de4d4188cc4f74669237dd188c7f7d8c47e5f746,0x27ba357233561edaa306a0c46fba311f97dd18ea4d187ba31197b0f7467ee8d5c8e6a3dd19fba3349193f0f6d518379350337458b3741be23bf9ee8c47e49187,0xdd18ea56a3dd19fba33491aa8f6d518379350337458b3741be237dd188c7f7dd188fcbee8c47b53ee8c7539c9ea0c4671c])
def n45d8_1:=F Wd 496 (Y n45w 512 512 [0x54187ba311a770f746237dd188fcbc4f65ea07ee8b17ee837c1ba33486e8d5c37469fcdf746f3527ba3119fb0f7467ee8d5c8cf587b6a8c1a8311bee8c47e56a,0x13dd19fba357237dd188fcbee8c46ffe27ba311bf6461ee8c46fba311bf5be1ee8c46fba311bf524f746237eafc3dd188d5787ba311bee8c47e55187ba311f9,0xa0cfdd1ab91ed47ba311f97561ee8c46e3c3dd188f493dd188dad87b6a8c1bece546f26a066e8b166e837cfdd19a5fba3577ee8d3f91bf3dd188df746237ed4c,0x6daa306e8dff86f26a066e8b166cbdd06ecdd039cfdd19a5fb2f746aefdd1a7f23f27ba8d4188df74623f2493db5460d])
def n45d8_2:=F Wd 496 (Y n45w 512 512 [0x10dd46a0cfdd1abbfc35067ee8d5e7f0dd1abd2f08cf6d51837e7ca8d40cd1639fa334bf746ae463f9ee8c4709c3dd18c527ba311bff0f746237d61ee8c46f6c,0x89a81fa82c5fa80ddfa82777ee8bc63f741d4fdd16ac7ee8b3660df9b2a35033458e690dd1ab381ba355b037469486e8d54c0de4d40cdd162cdd06f9fba334d7,0xdcaafd97691b2fd35006daa2c436d506f9f6d519a5f6d50fdd1756aefb6a8d3fbecbf551fb2fe4c46cbf4f11b2fcec4797959bc9])
def n45d8:=(n45d8_0 ++ (n45d8_1 ++ n45d8_2))
def n45x8:=(I 64 (B n45d8_0) (I 64 (B n45d8_1) (B n45d8_2)))
def n45d9:=F Wd 496 (Y n45w 512 512 [0x267ba3118fe7ba311f93dd188f6a3dd188df9ee8c7527ba311ad47ba311e727ba3119a30f74623bf9ee8c4620c3dd188c3787ba31185f0f746230861e8c4600c,0x36d519f7e7cacd97a81fba2c5fba0df06e8cd21ba3570dd1a7f2])
def n45x9:=(B n45d9)
def n45d10:=F Wd 496 ((U 512 56 [0x3dfc8cd58a650b]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45L:Lo n45R n45T 11:=by
  have f3:=S n45cfg (nx:=B []) (nl:=0) (Z n45T 2) rfl rfl
  have q3:L n45T 3 n45d3:=(f3 n45d3 (U 2 512 []) (by decide +kernel))
  have e3:7 = n45d3.length:=by decide +kernel
  have f4:=S n45cfg (nx:=n45x3) q3 e3 rfl
  have q4:L n45T 4 n45d4:=(f4 n45d4 (U 512 56 [0x17798dcc8032203ac5446b91008040201108640201008174200a8a575b55d4556aba102e82a295c48571201088440155d8540c]) (by decide +kernel))
  have e4:50 = n45d4.length:=by decide +kernel
  have f5:=S n45cfg (nx:=n45x4) q4 e4 rfl
  have q5:L n45T 5 n45d5:=(A (f5 n45d5_0 (U 512 56 [0x1b8dc6834240d2ec341a1186849030d09237033a854341a0a80d75151242a06198cc542a0a81cfc35030188206039faec3fba8a881763f5d4027eba0d0fd76,0xaad547c3e150f85442150ab12660a854842a150545406bc0fb17751f628ff77bbdf2fa7ebce0715a1cb1031601c3dec026fbd018de06031bcde42bc0d09249,0xa87d7a155eef03e]) (by decide +kernel)) (A (f5 n45d5_1 (U 512 56 [0x150aae22a150c4542a06032f62a188c4182abc8d6fa3e1a8d069901f0f87c3e1f0f87c3e1f0f87c3e1a0d31f8cbcdf2ec430a8fb1c34c68d0842a150a8a52e,0x3f0cc0c7e3f65f202a151f8818f201f8bc73c69fb1d8cbf9fb1033036006997151485415150545596bfdf0823f1f678682a1f0a82a2aaa854557a150f8542a,0xb90ab0992156545415230a8642a150a87c2a150cb0791c10aad22a150c8fc7e201f8fc2a23e0068471a62068341a11c6e371a0d08c01bb0d0a42a155d4547e,0x148552e15054543e150c8542a151485586ca5f8542aa7948542a154b8545215617262a295e8557b150a8542a150a82a2a]) (by decide +kernel)) (f5 n45d5_2 (U 512 56 [0x150d7447ecf0d068341a0d068341ae63322a150a855731566b362a1511854ea150a86a2a0a8a82a3e190040c2d168b464341f0d054321a0d064321a0c86434,0x60302a2a150a82a2a150a82a2ace67c55a0156407f741f8ff1f8d20678803f1f8ff1d8cc58fc540cc50fc69a2150ab422a188a8542a06030542a230a9162a,0x1a0d068341a0d06a3118a38555d15054555d150ab422a066582a2a150a8542a188a8182a150d4180c150a8542a150a8622a060ab3a31150d4622a150a8622a]) (by decide +kernel))))
  have e5:187 = n45d5.length:=by decide +kernel
  have f6:=S n45cfg (nx:=n45x5) q5 e5 rfl
  have q6:L n45T 6 n45d6:=(A (A (f6 n45d6_0 (G 815 n45g (Y n45j 369 1024 [0x93f52bb54a8a475a52395a9857b52a291c3872152a2927ea2ed5075ab56ad58ec6a29b1a9852844acede488890a91d68713f52bb54a8a472b850e330e1c3870e,0x15c5cc568e591774f8f8f98e741f20f90c53b10e8ddab8beed611f4a19075fdc895f1cee22e45daa13f1ca5a52854dab56b4e29efa9500514fbe87df44a8390a9,0x79631d07c83e430cebb3aeaeda3d7bf97f709379e7ca155ab9bae8e12251984b64ab5b255a284b6484b6484b64c4199be21bcf1bcde6f37b64ab5b243336cc9b,0x36abfbc46f16b7abfbc3eebf3c6d5787605d7b75f1d7d7609c8c799d7e75b15797601d6d6d0efbc57e742f2ebc3be7ac1bf2217175d9d8b70cede64daece60a8,0x1f0ffa957978f04784c619d1b7ee56c707bbb7f27cc6bbbb7f3b7ede02e2ade8bc392b9ca9edeef3cb0efb5ceae4f5f5efeafafaf22615d7775b1497a7605d807,0x76f2e5a7ba4c795d7d79b7b7d29806df36e3bf8edf1222d25b7d2f34ac4bed73ac439861316e87f57a17f723e76e3073d15dbf7638bd3c7a76f82dbd1cb18e8,0x66d98c43a24089022c7bb56b1b16fbb4c3a77f133930b92308c23e77963dced2dbdde405f1bba302e4aee4c639f9a0a6d9920ff52b00f1e08641d0bfb986bb6f,0x26be58f7776fe5897e54e79931ac3263c43c4480c02835cdb1ce8])) (by decide +kernel)) (A (f6 n45d6_1 (Y n45h 369 1024 [0x817698ed8887cc988ca0b2427db87dc39f1f07c4bf032c2bc0ad67c7c7c7cd80b5c27c7c7c7c7c7c7d2fc0b1b816bc77eeefcc809b69999079079954ccc839,0x873c1af9086bd63269a69a6dc3c222d78105533c025c2dcb11632e25a99ca11c313e16017e708770eb1c1164c43e0090d00b2cb0b38032b4cb2826b4a1bf197e,0x1b8d31c7c0561f1f4d9ef1e780b89042983435ee1934d34d36e034c72e0b8b859ed195a65659931194100059215e2edd816167b065699596e7803e0af904a6,0xb2c35f8541a30588b1981e54d0408b81c746a06180c602100b763b41be16596804656991654002ff8804816ec73606f834d35fa1934d3434162c33f022df71,0x3128c322299714d4d0c0ac85c4034281be165961685865699000d0a06f834d3436151934d374068165961685065699580b01615eb2c2c2d098cad322827a121,0x1efbf77f0bf6b76b3382ce88699b1668611166460a119b17d86e17910b9c9119a172040f8f8019915e456b3e3eefb6b44fbbec94310d8ac94302c3434229981,0x1d124876cf0b42269a6135530b584c92cf0cb3e20b56242d485a94c8b45bb3b5bb5a90ddcf7cd96ed6ed6019c1680426458b0d03bee4052816ad62d06906657a1,0x2090b416b0e384c877dc8242d05ac1a2134486876cf8b4622f42d388090b416b0]) (by decide +kernel)) (f6 n45d6_2 (G 815 n45g (Y n45j 369 1024 [0x18b1538b8e3d6dc62f0e1122e2745745f3d1a1775a37b9c5ce09b700fe2e7126b9c094899d76a1e3d377d880f9329c9c286fe25d238d2bdce2e71db46681da872,0x5b77649dfd5efe592ee3b9abdfcebbafee1a1ba743c755d1cbf9fcfeaf6e5ebdfd5f5efe7f3f9fdc98ea3ba4ed4bb54ebdbadab436aefe6d9dd37ff74dc44ebf,0xbfa255ed63bfabdfcf53c7b04f5ed5bbfabdaa76f5dc6f33b52ebabafcefe69eafae538b717f57bfa24e677de2bfb98f39afaf7f57d7d7f263baebe3ad8a8af,0xf32279dd807155b38f12afaf7f57c7b8c97c7b68efeaf732feef4b957d7bfabdc6e322799d7f75b71c4abdfc5ae89326f12e2e9d3757c6be35f171c6bd947af,0x3fee8d9bb12fb5c86c9d8877f38dbb7af457957d7bfabe254afeba1fce23bf8e86a5dbe7ff5ad7d7f1c157b66f5f5fc7044f43b02f12bebf9f327f364efe7f73,0xa0726cb74e12ad7fd509841c251973746466e5db57af711ebd191826804a323314ede3a32deb79be860f1ec3db07ab60f7831dbe75bf796f715d847466d9e0e7,0x133b6f8bbb73b664811bdbbda875fc4b7725d5e9742c9ec727a292de6bbba95ce747fa957f7309cf7438ce85b766dcd747fa974ca1c433cf17d5e2fa3c6bd9d7,0x5fcf9bcdbc40e324ddb90221c871136fe40e])) (by decide +kernel)))) (A (f6 n45d6_3 (G 815 n45g (Y n45j 369 1024 [0xd1b9cebfbc57d7d2f1cd7d3765dce75fde057788af9b786481d90221c9baf3240e9920465e4cabbb4ee3bbb2ee8bbb0e44f33afef1f1eb71eb71b52c3d788,0x58975dddf7751f89749f89775cac2feebf3b12c494e2db32ef3bb16ef4bba6ee68b12c4f12b6e7bef6b8cf1a0933b6ec04ed3f424d0d7459f7605e2c03c5cd7,0x51c9f1f20c3294c8f795d0b69a2684b71f4aa51698f2a551b20ebfbc796cddde58f7e79e6e80b778e7b7f7cdb64e8639d06481d90192042b755e8d9677a1d89,0x262be59001e56a07f2413da0741d80abc0fe4b2fa3a3271c59777d5d7f7799dd67779c55b5fde237669df475b5496c97e5f97b8cef1bef6e5e451e4bcce497f7,0x10919849e379e128cc25b976d5df377c5c24f048a120a09645d5af23ab5cc709789c1583c6783e20cf079ec1e7b07849e09c1f5ed03f6cf49bc336db3a0c1c8,0x1e425be3f6e7f6779f2166a1739e3cf205de40f8dcd78b42ff950fbc46ead1f866e4cf10618390f273d404bc7812ad3cad78f025ba70956ab549e0956bc78120a,0x810701070ee33c6472b1c3ba535291c3aca95426804ab5556a95624754255a7b07ab451ecad555ab7ade1312264])) (by decide +kernel)) (A (f6 n45d6_4 (Y n45h 369 1024 [0x5be6fabebebebebe4f57a0bd7eabebdbe6fabfb003b990d000024ee40d0000d3649343979cd8341befffffffffff9bff9b3ffffffffffdf7f37ffedbe0619be9,0x12eaa56baebaefd36ebaeaad7556b36ea5d75d75d55aebaa95aeba6d752ebafbb9757fc75d75d752ebaeba9540e809cf001a903416761dceabf5aafafafafd75a,0xe99d4174c4bbbf825df5d40357e83c6bf00600d0709aa9b755ebaab5575d75d55aebaebaeaad7537d5536ebbf5d75d6df52ebaebaeb6f6faebae7ebacdbaab5,0x47f81db10a1837620121a0b3b0ee6e01a2176847fc7f158c4c3138fffffffffff7db7dd830d2df7cd00c018bb977d75afd5fb3f3f4cea8bfa308080637b806,0x17f04bbbcc25de8182ab5d75aeb52ebaebaebaeb9dfd8771d4d33db3320e5a3122a1229113c422ef89a6ff4402dfe3f140ffffffffff9b3f34a58146231001fe,0x6bf0066905e81afcf388067f45e61]) (by decide +kernel)) (f6 n45d6_5 (G 815 n45g (Y n45j 369 1024 [0x212a730ad5bc256f092202ec46f0f3c3af47a53c99878a9dfe7811e2cdbc52ee6d34ae6c0e625fa63113b4afa70ebc46f4a8abb9e79e6ef3db56193240e9920,0x730b7ade12ad56e0f091ec12ff84a9cc2b56f095bc26244b32a0e0079499808a80a4c44454126cc04e6330f8b84e5e12ad56aafdbe60255a7b07ab451ecad46,0x145c0c9913b98391fea52097fd5098add5ab7aab7d046557471ed4307d07cde26756d009542555bd55be1c7a0d3bc54f14bab13bb4cefabbe8e6f09cc6615aad,0x11c12f1e2b5e3c0988ad1424556bc78ad8add5aad522ab620f61ed106711f2a20f61ec2c48812e23c4cead1ec123d85091426204ab55afcb84c12ed43f6c5932b,0x18bc47866ee4dbc30c])) (by decide +kernel)))))
  have e6:367 = n45d6.length:=by decide +kernel
  have f7:=S n45cfg (nx:=n45x6) q6 e6 rfl
  have q7:L n45T 7 n45d7:=(A (A (f7 n45d7_0 (Y n45h 369 1024 [0x753a9d4aa77ea656a90999999924d6b4a1f4a1f533a594a58528fe1f4bd4cf6e841b56a9b5b6db287d1b617115a66570e00483f89e4288d4179605d864000000,0x3bf7efdf7b7dedf1c7bdf87bdbd5dfbd51ea8f547aa3d5bdbd51ef436fbcb4ccae1c00907f13c8511a82f2c0bb0c84800a800000013a99257212675322e66499,0xa94a07f2a792814a529532a569b4da6519d46985297315294a5c38a14a5287f2a792814a529532a52b4da6519f4cad3294698577ef555dfbd55cc57115d45741,0x116a0deb0480000ba0ad3320b870241fc4f21446a0bcb02e4320000001daaed1df4aed0249901fc4f215142d41bd609240000ed3b47750b8750a5294a5294a8a,0x3a999173324ccf291fd2a9567799e656a909999924ededed50fdaa1e75a9594a58528fe1d6bfe1e675a106eddb76edb6c6d8ed1df5a342b41da124c80fe2790a,0xaa79287f0294a54aa54a52ea2a5294a5285c38a529590eadf852aa37edf9467df95bf287f13c850462af0b02e424925e5a6643400a80120000004b666495d849,0x3b6592166d8db1b69143c9b6050e0bfedfbd7fca594b29652d3be57fd2a1e543cc7be356f950ea50a14288e356fdf2bfe379b636c6d962f28db48a1e4db02870,0x32a1e543cae352d4a1e54b29652ca596b547b694a573b69db4eda6543cced96950ea9594a5965296496b4a635c6a5ca8754ae52950f2a1e3adaa50a14285ae63,0xfdb6c9f9fc3fb77fb6db77f83f9a1bf6bed83d7c1db31eefcbb8fff6fa4bdb214bc3468342b400b15bc5890992640000254a9952a525ad298d71cae543ccae52,0x1ffffffcfe7fffeff8b7f6ff5e47ff993e1e6ae40dfabd5eaed70feaebfd5e7fdf7dbbfe646db3ff219ffe7b61253f87f9f5b6fb9e0ff9e13fefbeddff3236d9f,0x74377b8a56dbef7bd2f69416fbb6fcffe0ff07fffffffe77fffffffff9fcfdcc7f9df07f5e87fffd5e66b6cd5eaf576bc7f574ffd5f6d3f5f07f5dbff5ec7ff9,0xb062c90b082c88a5e978a51a798e14fedec9fff37becd4bd8b16185bfcc70fe9d1185162c52f87c7ffd325fdfaf43063fc1dad16f4cc10ffebc8afe3a79ac1,0x25990a53ff2949f9f96fd67eebfdff7f3425a97cb58d1831d941295677adf7a75becfb87def73fa0fa5ecb58a164060c764c4bae1b96cb5891620587163c58c1,0x1e83e97b9fd14b442654447c211ad02171f8e978aade3eb429427f6f64e06f7d9a97ffe97cfe5bf29664294ffd67ff9e5e92d9fc3fcfadb7dcf07fcf09fcb7e5,0xa46a5d9d9bd9a4fdff8827e7e7efcfdf32efe91ab5ac4eb124e92737becd4fffa7553ffe2de5fecd58fb4b452d11def78fc7294a559deb7de9d6fb3ee1f7bdcf,0x7ecc0b3e226b07fffd5bc7febe97ea573333a9296673f3e6444c8db6db73200f33a99995ccccce4a599cfcf113277b32052823ee08cc0ca8884205ac04688d0,0x5ab1ffd7f4e2de5fff6fa7d37c5f076b47e22f7f56f1fadffb32cb0b40297b38297a5f329d3ffece8ffe97fbbcb46c36feb5f5ec580110bfa2b8bffa666c59e1,0x1f9977ffa46fc3ebfa794fdf4a71e6174fdf77d57efaae9d3f7df4ff4e9d3ccffe3c9d3ffe9d38fefad3b0ba7fa79345871aeddf2717d3ad3fd5fb0bffbeaec2,0x53fe7efa75b7e7eacc9c3f5dc7ec48b043f5f06aff6046ae217feb617fcbe9d59ffd9b16947f33f6647f576987f57f81ff88fffff6176887e4fcffffb3fd881,0x111f9fffff9f27e7f67fb143f3bbffd3cdf87d7f9cf7ddf4cb2e3df34e3579abf7d57efa7efcfda119fcfdf9fbf3f55ff3f55e53f7d23c9da414fdf55eae9da31,0xfd38b7978f00b854b82ec000001701fdeb4cc84cf8f02ec342277c05d8670400000003e4ef5a664331ffabf9fcffe0e0fffd5eaff993fff88f87fff0707fabf,0x1fb503f99ffc3ffffc13fffffb183ff835433fffd3fc1ff321ffffe1fe86db7ffb7fffc1aa19fb5229ffffa5ff99ffc3ffffc3e67b5ffffff0553a7fad3fd781,0x3fcc4fcffff01bec78ff7f7ffacdf803ff7efb663afb79fdfb60f497efcd28fdb21febe97fff6fa6bcffff07fb5ff321ffffe187fffffffb1a3ff835e7f3f27,0x7bffd66fc9f9fffd7f16fedfec88803fdaff9ffc1ff327fe7dae1ffacfffff3f87fcc4fcfe1fd901fefefff59bf09f985fed79fb3c3f99fffec2e07fe7ffff6,0x199abff6d3f6987f5dbff67c7fffb5c26fc0ffcfef]) (by decide +kernel)) (A (f7 n45d7_1 (Y n45h 369 1024 [0x3f07f9ff9ffb5e26fc379ffffe7ce07ffa79bf27e7dcc7f9df07f64c42af2cd0d5e76d32d38cf7d32d00cccb602b481324afb9ed97ad24c9332b916cea59210,0x32f70af9b2cbef9b0b5f7daddaddaddac9dbb9ed97ad579db4cccd5e41e41e499265b115a4164dd7492703907cd96926496b649a418365042affdb7e7ff9907,0x6ee94bdeb6d94bdef7a5eb7d1b271e88047bdb9b73605ac58f58bd42924fa0be62b5a40b58f688f48bd02f90be22f80892d6913215c66864af2f7892b94a5ec1,0x2b0eb0e3675cf8fa5a361b0db5a1b42e23642fd05f86cbf61ef65871b19e14882c38ebd9636178961c6c23e75c78793ad69f5ecb4f1e5b6a4b519cbb5dbf0a9d,0x88016ce204da0c1622774447d06089d71099b182444fb8bf8225871e1e16b05b381bdf66c8a3ffb1029d63c9cf86c7c367ff1f0d87b671b1f1f0d8f8f86c36,0x2ff89f3f02ebbaefe89f1f0d8f86c3c3c368287671b1f0d8f86d0088da0411b2da0713e3e54bdc4211f3aeeb9f48c3010afc3018b122c288d963df93ea2362f7,0x227e45fe110d8bdc6c3c3c204286b8bdee2f7042cfa0c01bdf66c8e3ffb143358f4df61d9cf8fa0618144f9b513e8344f8f9d73e75cf9fb13e3e8005fa1d9f67,0x6adab6211e3f1e54a9b7b74fedec9fffa0852f8407e57fa5e97f6a5761c71f611ffc00124c800012d0344b445ee7c2045ee5ee204023e75c4db0c1c222f72f7,0x3f295b2964ad96658c52968412973e79e5283cfcf2e99f918487fff96231ab6241f8383fdba0c7f56e99f817dc5d78445d799fdbdbfeadab52f4beade3c443c7,0x207bbc2c297fbbe9850988d8421b6b42125e204e9c3ff143a2361b0dbd93d4829d3fb7b277fc45e287c69d12b9f125f56d5aebbaff294b25294b56f1f8e5e3ef,0xf1ead34281b0a2014eb3d969c3dde1c12974c21b0d8a52cb42650cfcf295b2c042ce8c203a125ec58ff4c55b2d171ead0a1d6fba680046706ad968b8f56a814a,0x11b06b47c7c361b41e23675cf83dbd86d0f085502c6085c1def4e877a50a14bdef7a77bd9f7a071e0610f80001b811600092499038e6833028144e39ad69b71,0x25d74eabab3f57def4def7d2f4bd96ea071038f56f1c568f86d2d9686b47c7d42e3675cf830f0c6c36c3a170aa458d11b4b46c3723c7ab4f31c5ac3e1b410236,0x20f61e1e6178601bdf66d563ffb203040ac38a85c43c3c00a030dd0c4a22133c2284461411ef6f6cc2d60a0301bdf66d543ffb1e32d14b46c77bd3bc7e394a5,0x332c90f1f8fc7155a283044eb88469a05bdb956c302cf888defb343399cb7b716ad62d0ab07ff644685c542e20542e0f0f03763130d0b8a121854560aec3a17,0x21a0c19a19c1872d67055c3ffb2639c3785e0e1898400bae01f1f8ef48f1de81e3e70d068c1627d1289f2cb01ad1c78685a0185856efb58528d685ab58b42ad1,0x7b6e9a878fc7e3f1f8fc73e3e35a16583dde1c1e3c362b38f703d0b0306b0a061335ad693055e332ca0b30c2ab45c7e3bae22dedc34d0f77155b0c8ef05703b7,0x3b3b783140bbc3138cfd3f6cfffecf3f4fc2d608d9f6794c6511d9cffcdefb367ed9e0357f6ce9e2c14f9a985280a75ad3e93cd63a1dd5daa33eaea8c6dd467,0x9b3800493202016c02c48d032ec24f870b82c4e90aeceaecede8a3ce73fff679cc46cf72b72a0b59ff9bdf66cf679ce739cd577c51cbae0d9e54130d55767,0x67e3294bb9685232dfdfccbb9607bf997665da4955e53ef9dfbf79927324e649fe65f4fda716f61702ce01713220150034184f340eec24f85c4d6700385c1f61,0x7ff9ffc1c1fff7e46311ffffffebafffffffbeffdf72d8cf7f3bfdcb83fefff37e0e0ff8dfdeafd556677ef9fbf02fb8c603170fccbf3f329fcfdffcfdffcfdf,0x56b4f4e095c7938f27fab3265ffaa0e0f178fe77ef9fcfff9fe7f9f994fe7f9ffbeff277691dd9dd9ddcceabcfe0f307fcce7339ce739fe7f9f739f7f57f3f9,0xbc228e5d7031432a8919555ff18f45be19005e018fc67e9fbfb3ecff9fa7e16b062458816186521111d0ffe6f7d9bb3ece42e42f1e0cfc3c9c793ce1d871127,0x8f0f2728650fb37b37e9fe9d3a71fc24e9c5a7111a088424e2001e4ffffb27567e563e16fc51e73fecf3fce62b72b7088ec459d67fe6f7d9b3d9e739ce739cd5,0xece2468197612270589d2028650c290c6c843d9d9bd9a4fcfcfdf9fbf3f77fa431aa888d44408408d04693f0be272860f271e4e6f7d9a9fff4e2930442728627,0x44e9f674e3c6f7d9a9d3cc921d3aa193fd3fd3ffea805c2405c01f325a66454010046626ce279a077612174c2731504880040003ed0892064b4cc80a80208c84,0x1ecd27e7e7f9fe7dfe66aa008541c07106869317c9cc9ce7337becd9fff3980f30707f2b008c8629249576493b462d10a74e9d3c782642d4e9d38b4e0b5a74e2,0x478cf0a4f111bdf66c863ff99e0cf73c19e1e1e33dc86119ef617ec206c2e7b9eecdecd10bfc537ccf45422a06e78035a119ea9c4cf050ca185218d47ececd,0x100150040b1c111600120d323b24909f932242c4e9073dcf1168888204421c0136561ececdecd04688d09f9fd9ff1e89158ffe23f170f7f8d84d0cf73c0f19e,0x4004a0612051]) (by decide +kernel)) (f7 n45d7_2 (Y n45h 369 1024 [0x9a684fcfecff8f848a47ff11f8bc7bfc6e269d0df21f2e86f97437c8e86f93e41bdf66f43fffa185c0090a8020059c70845804f0d38ecb8909f9325c676279d8,0x1d6938f68fbaa2d61f90f6ceb103c9250508f6ce3c3c9d3a492465d9bd9ad208f7f67fc8226490f661ecc3c9f32739ee788b4401028610870c4d95c7b3b37b34,0x26b8a32e8d830bfb3fe4b18c4639115830f4d731e1e58b2081d9c560c20036705d9bd9ae20cb22217f67fc942d288a3018e04793ad38a27878786cb4eb4f13cb,0x8908d32106f7d9a6fde106088423e65dfe481349f834c3ff88fc4e3f8fc4defb3416ef37efde642d3216d76ffc5a0a1aeb06b840ac184b39a0c160c0803b37b,0x85d71dc932175c2c5a492cf58a4f50f692f85bbed616b083460b19646561252efb924562641a7199908498a0664015bbed605ab16b5a42d485a94c8b52344bb,0x934c93071a69c0640213cd0eec17d75c20defb34dfbc11fff11f3bbfa39a4fcfa3fd1ce2e3ae0defb3438e0e38e38effce3bec17c00681cdbb00bae083865d1,0x7e01f4fff93f0ffcfa7fa7febf2f0ff7f7ffacdf80777d9c090241c9eb0bebae95c45bbed616b047bae4724eefb475899251e51ce2e3ae16efb5826383898e26,0x12e8a5294a5992ea6712e93cba3ee2cc2004e9d248426a0446490a500b427f6d27037becda947ff97842652977b36294abde5596e99433f3cadcffff83c7f33f,0x92000ff0ff0000ff14808ff0b88ebaebadbeb6faebaebadbebaebaebadba95aea6fadbebaebade5aeb3d636aad75d7799f5d6356bacc964b252964bd964a0cba,0x4990fb8001330ce8df53f3c0e061267977eefdd707fe7f3c2ef9fc3fddd6dbee783fe7805c14099000998610fa0d9d4fcf038184800c00720004c35a033b5303,0x11ef6f61e16b080d6109ff9bdf66ce1e036b53575ad7ffab7d1a5414a27a9ebff37becd9e9af86578269ae38c3ab75869635f67d5b95d89aaf440105c17140b89,0x9ad6b56fb689c6621b72bdbfff6e6f7d9a19cce16f67082db75dbffe3bdbb5e61a9861cbae0c3b104afed9daed771c66317886621afeafe80dffc06e87e87,0x11f320dca69984ef7bdef7bd2f7b3e976d5b51c61cbae0076b09ad1aa6d3d83adb4503318e8afa99d2ddf6b0a506acf105ba5ea67b75b6d238c3975c00ed51,0x3333579843484ccccc25d7120c1ac4c92d6c9348307704fe291ff43ffe67fffcca3ff93f0ffcffb7d3ff5fbbfdfcd09ff43fccfe641ffc30ffffffb0e03e651,0x128d941450b865d74b9fdcf065cfef66753321324dcbba4273c9c3c3d75b6fb9e7039069f9f21ad6b4554baef4a52e2828a15b2eba5cfee79c0ca54fcf2f7b57,0x2b364001c28001de80599e8430ab90806828001d0e8005deb4ccf49850d05000002de58a5286b5ad1d3bdef7bdef4a52f7b3e9400e9def7bd2967d2eb5ad77a5,0x42666815a42745d7127039066eb49324ea7520c1a82666400a599c562f7a5c509285d174538194a9eb17a52f7bd99999999009d4c93f0992753a9d7d46efee7b,0x254fcf2f73f3cb3f07fcc8077a529fcf09cf0b8659f4b9fdcf38194a9f9e5ef67f158fe2a1ffe67ff00fcd23ff93f0ffcffb7d3ff5f4bffbfbffd66fc35333a9,0x1c3ef7bdef7bd2f7b3e9430c2813200186619d1bea7e781c0c24baebae2946ca17142e1975d2e7f73c1973fa67975ad68a5294a52e2828a0d975d2e7f73ce065,0x9d3a74ef7a1d4fe9a777be9429d297a52f679dba5ea666dad5beb56f187f2a9ebf92492aec9d3a79b053a714a05e05389d3ff49f5ff637becd4e9d59b05c8147,0x29fffdfedffdbfffffff7f7ffa76efff3ee20492010812352ec04688d3b37b349f83523ff88fecff9b87e65dfd2344f9833275e63327cc9cdefb353ffe9c3bd,0x1954d4433328f3339fe5a651d532003fc3fc01de80ff03fc1a3da3d800683b9b307b2cb100485a0b58689249fffffb7fff5d7bee6f19efffefbf9b428cffff32,0x12ce63495b6cb39f9f27039cffa1b3e41ac5802c00026567b0000b16686fec24f801a0162c016582666403d8058798e72f580926663999999060e6666649a5ad,0x3f99c47f20f320e52cceb3380eb3337ef7ef2b7f7cccb725]) (by decide +kernel)))) (A (A (f7 n45d7_3 (G 815 n45g (Y n45j 369 1024 [0x4babd896ea3ea37d7af5f1f3fe175b5f55316cf665d3a6e2d279164d3218d99159008a8ed68e7073b792b03656be861222cf191591b1829cded7a81d709ad653,0x27f0ec47c7c7c796f30f981eff7fbfe81aa7303a5a3d479fa24a9a273744e2fe19c9e82c27979fc68f633263988ce8f413abb06eff151bafc967d3a74dc5b052,0x4a8ed4ff6a56bd3a6e57122233d5c4df11a10e3a7422cc662316bc727b123fe608966e4bfda76703c8a6fa74dc5e491698adc731c9c3992b60e94a5c1c047f,0x1f09f1c3908ee37a3908e1c387214284741528474feea472b523ba53f5481148e1d0a52a29a329d9c8ba8ed6bdedaf4e4a2c8883cb888e3b089be234ddb8a757,0x3122228b2dff0b5e9d3a727dbcf3cddcd73cf246eec1d78ef3c9daa6e2e9b86ed7d2d7a186548a8776e77776e19db9050aee99366548568334a16d0f10619e1,0x5dd3174f774b3d366c577629d99605d0242cba565d8e04bb3bb84bb9a5638af2a79c18e29754bbcab66cbbcf219ebbe9ebaaf366cbb41b2b0113214998182cb7,0x4a8e8e8c6947464c05d64dd48a8e8d80696b02b51f8ed6539bf83a4ddb905502c32ede21e22a7ea9166ca00d9b3fe22599132327057a17245d9c26f3cc739e56,0x5ef53ea83ad5ab56bb26d5ab5cbb7e75dbf3aeee3b75dbaede34ee5bf3f3f73617705dc120ee0ecebd7ad7fe73fa8dea76b2f1f5c26b594d80a828e4c4c0342,0x7da95149f1c39452a0e1c38728a541d3948e56a4701148114811481070e1ca0e5ed52a29020114ae6f63b56a7a7523aa9e5d4d5f10a950701008395a9529d29,0x19f5c7003b97a1cafe8e9edd4a11c3808a4771a8e7d6a78d54ab530af6a5452ba38e1d61535291c3a7c742a470e2923ba53f54a83870eb0da1cb3d4d854ab530a,0xf4854a1e94dfea1c3b954ab533cbd4a67e742a7a1d3948e020114ab42ad093a909343513524d0d4ce4d08ef686c344d49f1c3808a40520453c6a3870e1c59ea9,0x19f1d0a9b56ad5ab506d1f1c3b7b548038721a948e9c1d48e56a4774a7ea9020e1c3870e1c3b8cf19e32a614a291db2a9e32a408041d50114a1a90d4a405200e,0x238080453d553e9b3653d36aa7d29aa754ea9d535354ea9d67b54d4aeafefdab540ba93e045009403a9514ab52d4e536bea9d291ca4fcea508e527d77e52d29,0x50618867179b3397498ad6cc5820718619dbb25ddb865cf0ab45c7d68f0c814810083ba52ac774d9481008a5b3652afa6ca470e6ca55f4a7a1cac74f4ea6817,0x17e42b779816fc85d434d7ea94bb3fba976cbb65de50a1b32dd03d9ebb640bbc4dbc47c4554d6df3efdf9f3e0eb3559aae536e5997501b86ab3f39cdc5ce8ded,0x51db904dc5ee8870c7663b9c5dd326cc768568334a16d0f1038c30cedd9aeedc32e786e78641370e21d98ee6cc8710ed1f4cfca40e30c9376e4019a15c32f1d,0x1768b51c0daeea3aa3a856087df5b42874c60f433a03336850850851b3d0a152e29710ab69baa850da0f426de21fa6e9af10f10edfaa775183aca2ca24d640d9,0x1f0c815cb6eabe5bfdf3aad6d6d5bb126e117a19cc5b42dab44dab9b30cd948d94aee2ddc57f7dcb71c5562f855dcb69fc2aee2bb910f90f1e23dfaa317a1dcc,0x152cf2a967ab3d597765dd903640d996045b206c81b206cbbb207ab366cf5650f1e197c190c99d2b0c98f1e19093d0ee830c1c830cb9e1eddbaeef855a2e5bce8,0x3cb65db2e93b2ed926ed9576796cbbb2eec81b206ccb022d903640d90365dd90242cd9b2bd65401ff53940e9ff7fdb5a99bfeec076a3b42ee67d597fecbffd59,0x7a8df553751beba689ebb27a7aa887f1914f2ea55f08bc65b3b1c689743d1b44d1c9289d912d9f8ed7d6bfa9f5749f24f97fdffe6d3aedff76ebb51dbaed5bb,0x243689b5a31b925652c7193d14e4569136ad720ff908bd8e9516d427fe6a860fcc2377cb394e8988dec58ac711b1bea5e3e7fcea37d6d3a90d8d975f1d7fafc,0x56f493ff34ca6196c719edc6ea4d16fe31b29a96ad0ff907fc9687f15c99a53906846a6c07fc8e8152d115ab56ad5ad1f20d08d4d80ff933569d02a58e33743d,0x63a56d545285e6b7715dc5be6b662dd8c3b18636375268d7e7fc1b298d94d4db16eb65602b73ecad630e3570e347e022a93463f0194ca65a93c83f2d59e95b,0xc13946c84bf18d94d76809eb74a3c0a82f56d6d6d6e36896ebf7])) (by decide +kernel)) (f7 n45d7_4 (Y n45h 369 1024 [0x808d11a766f6693f0ffcfcfdf9fbe65dfd2344f9833275e63327cc9cdefb353ffe9d500b848003e64b4cc800512251c2279a0776124c2730c94a9d4ca1467c3,0x1217ed1df4f77a9e761e30c9fb477f64f3961dd7d8006971dc8760311c002e2e2e019717001d8171dc8238005c5c5c033b01971707dc4092410988842048d4bb,0x458024990004e7b1da2859a1bfb093e77bdef4bde94bdef4ef67d00a74c3ea79dda67f94e58f69da3ba8a5ef7bd2f427d0b813cec32e4f397490b7f8a6c6991,0xf7a124c87dc00ef66619d1bea7e781c0c24cf29312eef557af63f46fb700b1da4cc8019fe580261ad11c0649203603636d8001c6f1b1b13d61b1b03b40ed1cc1,0x147ef7a5294ea5d9f67def4def7d2f55a547a2bd7347bd569517af63f46fbdef46fbd806802a6db127721d80c00261ad11c064970f298b8986ef69b1edc020b8,0x12969416fbdef7a5e80004c800273d850b3437f6121dbeecad28ed5768efa547425343498d22242e97f68ef348a5edb6727c83e1e1a7217a5469e1f69b07d9ce1,0x1e97b700b13201eecb004c35a289000a53a74e9dd5f4c9b2ddef4bd0099000261ad141bac4800529d3a74eeefef7a9eb74bd0517050027c154cc805202a0246db,0x276eecfb87def73fa0fa5ee7f6ef94b75c1ff9fcfe977cfe1feeeb6df73c1ff3c02e02640e84cc33a0ab6753f3c0e06125d75d714a75be9dbbb3ee1f7bdcfe83,0xf61d5eded47294eddd3aaecfadf7bd4fcfef4e07de97a0202eb81b0b892643ee07409986746fa9f9e07030933ca6c6e06d57af63f46fb75c76eb8a5294eb7d,0x7aaf6cd54434fb51d4db6a52a73528ce676d53536f5ec71b3adf46ceb7dec0348431dc87603000986b4072454b8db03ccc37476237498b60f328dc36df61e641,0x3398b732895c6cb8ae373208df61c73c7b477d68d0ad11e8ce6337090bf68ef34895cae444bcae4d82574ebffb2d3f6f6f6f6f7bd2f7aaeacfdef7a67ef665,0x5af198d106bb5c7407b477162d635e7eed1dd8c109786be123e1]) (by decide +kernel))) (A (f7 n45d7_5 (Y n45h 369 1024 [0xcb7a755d59fabef7a6f7be97a765bd3adf55edededef7a5294ecb7a755d59fabef7a6f7be97aaf6cd5ed47feb5f9cc55505289ce73ffcdefb375aa7c463869a1,0x3387f6f69c38b582292163c6c51b0c69f13ff37becd80d0186eed875beabdbdbdadb6db6db63776c14d8dadb49b6dbedb35b6cecb7a75beabdbdbdbdef4a529d,0x4772bfededfe6f7d9a19cce0c88da220b56b16fff6f6f330a38be2e470df5a342b435e6f5ec72eb81901b1842179f9aed77446a1178c6a01fc0680dfe87e87,0x4d0db56d47b1cbae06506d913b7b615376bdc3dbb69006a11ed2bceb52b77dac2940c90da420b56b16cceb5b67ae8f63975c0c98db0276f6f6f68efb68fc6a01,0x199926e5dd2139fd9c3c39f5b6fb9e7039069f9f2157999abcb03484c83065d7120c1ac4c92d6c93483076384ffff29667ffd7fff27e1ff9ff6fa7fddfedff7f,0xdd7127039079fe5a49925ad9269060ec7099ed999ed999990d4cc93f09927da53fd53da6efee7b59b20bb080769da0001bb6000def5a6642637320f252cc8377,0x2d99edabdbda8edb6db65cd829be9d6e7d6dbee7836f3dbcfcf6e7fffb7fbf33ff806bfff93f0ffcffb7d3ff5fedfefefff59bf007999379ed999a885690060c,0x35ddd869a492aab6dce6db6923b6a537bccf333cdb54d4d94a9e76b5dc3d74110c04c8004cc3ef46fa9f9e0703092ebaeb9b6ceb61737d6f0db9f46fb9e0dbcf,0xa394a5992a7956472ac52aca997549e70a519f52755d1fcaa71e6e193a49255d93a49c793a7d693a714a01e4e274ff4ffd6bb4ddfda7ed66a7d6955524929cd2,0x68e1c3d30281ad6b5f7a5297141b2856cb3e973fb9e0cb9fdefb27f6d6938ac1133ddfc9fdb978b4cf027f62e00c1940e64a592c964b2538bbca5294a599c4a5,0x12eee42b6f601c4c0b6b428d101921a3de3d9b60908428610b09dc813478f66d80121682d614609a24db005c5c0177720071306f6b428b1019cdbb24dfae027d1,0x4a52e794b9f7adca5295455468e5d5c2a0130a0019f3f8ad33200d8130092e14004fc2a99950500240004e2800003f7969990161a00ae11ac049d9b60034b8b8,0x10050b0165802640fef5a66401380b0209b72f58092e165022d8a1500500037400aa6641461800a1b0dcd0b2041848130a0019e64b4cc84c0980d8493296e985,0x19990256001808e120336160a5e58a52805002808e05009850004c6b4cc803011c162458b1ae0b0000f86f5a66567b0001450901859a1bfb09146fc5ba851ab7,0x1efb352f62c63c82cb6e1fcacca7243c2e3538aa193a49255db6864ed58a74fffa74f4e0990b53a74e2941ec9ccc9d3a7ffc4fad0f1bdf66a74f700b04c288d6,0x1ee9a471aac4def570b5a25a0c4bae06ca69b4d230c8a3220d543540ba43568bc83560d7eafcd60a5e97d48297d3a34108064bc0325e2941a1789fdbd938b5f0d,0xfdae1f95ffffeffd76f95fe57959ab58dfacd8cdf99cd339a6734ce6efde67d325fa6aa44def578d7e296e9b77b420806294a36506ca170cb3e973fb9e0cb9fd,0x7ff47f9d65fdfff8383fff0c89d36fffffffdaf1ffc41bffffcd37e6cfd3fe68837cdffcdbdb6993399e7f240d76ac477fe4ce679fc303580febb6fdf5dbf3f9,0x1596b54cc21a66676d3333324d2d6c83cccccccccad26ccaca9efb999998e6666649a5ad954c733333340cca3ccccad3326f2b23caa656fedbf3f9ffe7ff0707,0x1996c46651e66656549b33cda5647954f7dc7b69952a664914ab315cca95330d0d643292d694ae57332d80c95e665729495e4af2b52d532cbd62baa54b29652ca,0x31e436ddee9db4cccccccc8383cca3c93594b5b320e0f330d8e136999999]) (by decide +kernel)) (f7 n45d7_6 (Y n45h 369 1024 [0x19027b0090c003011c24dfa4b1ad84dc279b316cbae0eb66fdbf49435a88bc5ee98d702f28d6e2d90e9e97c74f6b5a7b4f0a5025fa784fedec9fe6bb4defb375a,0xb6a3a61cfadb7d4fcf503381ab3d4acf567a83bd000ef54619d1bea7e781c0c2649cf0d2b6f602384c10e09dc813d9d9b600001600380e039a2e0d3b0098073b,0x49264fb8835a0178b420d6833275e6336b49c48d4bb011a234ecdecdecdecd27e1ff9fd7c5ff4ff4ff32efe91a01d00014619d1bee780c99273c52953528bae0,0xff5f1793f3f428f7fa584d0d1a00d06800075445800249916b000582cf6000163a822c002c3779d9213f264a5295b2b6d94a14a5294d0683405c0341f700009,0x1f81ad006b41a000fb8068d0a340eb086d9627600b0dde7613f09f9320842100842d1a1ed0f0233068d1a340234469d9bd9bd9bd9a4da26d943d87fe7d90df6fe,0xce7ccf4cf9999f83ffb277fd3b3d9f70fbdeccd5fbd4fee79dd07d2f7a5cfe94b3f9387f268fff33ff9f90ffc4fff6fa5ff99ffeaf57fafe6efff7fffffff9f,0x14e3d981533068d00f68d66d2735a04963258b75add61259258d2da5899253ca72649d48be4cade525a641e49b977484e7f670f0e73a295beb7d993a41e7834f,0x3761e188c33a5c39986d98786529d6faa503cf079f86aee1e7a94a0340001a341a15a1d711600161bbcec909f932170001330c3a5e809e679c030a05cfe94a66,0x74dec9fd93ca63288ca03610d763a17cd6bb37b35d91b3c5e61b3844bfe97a5e97a5e979e63acd03b03ab70002181d05186143adf40cf0649d9cf2654ac3c315,0x818f6c0a850c70a5fbf6fdec9fd93cc03290d8a3618d8027f45787c6b91ecdecd7686d2179c6d1135f17e9ed3da7b4f175c699b9506c4137bdaa2a146b5a6,0xf66a492465f5e07f5a0a74f13d98c9250a13a79e4a9ffafdbd93cce6cc9fd93ebdb55d0d18f608fb66ecdecd4924a5863dbfedededfffb7b175c6fdd9546c61,0x7b37b3756fad7f5fd3d6fa1b2956174c2f6c29a6af070ca5994a5ee7f41e7973cdef6b094a773ca52a8509d3a4a99b4b1ef64f9b3271e4e7b6971008f661eecd,0x90181766f66bb636d8885f80dfad445638d0c34b89d6db58defda7ba364c23bf61b6dcdb6ceb7d079ede7818f6c8b6d8de7b6db7a128502d6b5edad271080d1a,0x1c3fd6c3438d302b12d67b00962c58bf6f6582102d6766f668b3779a0b357d9d9bd9bff6ffb1ff84fcff43ffa1ffbfbfacdcdedec3cb1644f0a03081e421e1e00,0x12f54a17d7030764080c503068e0306d6832600180c140c183060c1839060d40d40d587865d8786b30f0f0f0f0c1e42598618661e1e180766f66bb836f8881e5f,0x12e7973cbd8069705c03f7ec0389816d6871cb8ee4990d1f01ec09584e7800d4f03d93b080242d05ac38e773213205c077a74e9c777bbd7def36efbde94297a5,0x80b0626c77324970165882c5c00c58006eb01a3428064cc84c8165085c05c00cde00068d09eb1a01924c9324ccc94b252aa4b2592e8ba29da294ba96a61d4a5,0x1e7a46d1b666753236e7e7ccccc8d0d3d43495b333a9acbc6d9d6759cf9cf93465fd812b884860001f6764ec200002c0168b2e3b990990d3b0090c000fb001ad,0x106b03581ac0cffc0d607a06b033819303060c1ac7fe3ff2cb6b4b131313132c703068eb1303068fd8069701d80c00b8b80197032e3b92eb81b66be6cd1af9efb,0x12b73e73ce52f3e73f7e7994974592a8ba2e8bacfcf2e7ce7cdecfbd39f7a6534e7efcf32cf4fcfcf8be7e7973cab24b2c92cb1ff8ffcb2dad2c0d606b034f58e,0xe7e7ce79f39e7cf3e7d806908603b018004c35a00cb81927724dc5c02c001bac068d003140c9990990000034684f580a14a142942949bd337a64ad2b6654a9cf,0x37bf3fbd3f206ffd3b7ffbfe65f461be8c34ae65739e56e7ce79ca5e7cc95a56cca95274f3f3e7392b4ad9952a4ecfcf3a739cf3e73e679f39cf5ce73e79f9f3,0x1fc30d6f0ff7ffe0e0fffc4836b8fffffffffd75cffe7fd7dd6d98ef2d5defdfddeadb3da95dca953f9604cada1dffed4aee54a9fc423680fccb7ef32fad5f8fb,0x116cb236d882cb01a353a9ae075590f66f6699c339ad5b8b5ab712ededc5a2101a6816e5bfedff5b8dbd603fefbffeb6fe7f3df71f73ff9ddfe7ff0707ffe5c1,0x196852b7056946b5c7378c443698d92292d69471ad71c6579a18af34324b5a4573e1cae7c3975c270dc7e26d2e8dbe201daddaca146b5ae3be43a7c4749c32f5a,0xaebe771afada56d6d2b6cd1af8cad2b63af88c6d41af496b48af5f5b6bcaf5f5b6be3af2b6be32b6beb6d7d7d6dafaf5d7a55f5b6beb6c6be8c71ad6b8d6b,0x1ecde2deb59bbc46f5af79bdf668b580847d7fdffdfdfeb11349f87fe7e621fd402baf8cad595b1d7ad75ebe5f2f975e915ab2b52af8d65695b1aebe5b14add1,0x20936ec02eb82261b7c42eb8ee4993b5bb5962c5ad65a4b7d056f98f6b6c38b5ad6b77dac2d61128db624ae572befbacc56264264998c66a11ecdecd58b1668b,0x4bae0efb06c3801a01cb]) (by decide +kernel)))))
  have e7:446 = n45d7.length:=by decide +kernel
  have f8:=S n45cfg (nx:=n45x7) q7 e7 rfl
  have q8:L n45T 8 n45d8:=(A (f8 n45d8_0 (G 815 n45g (Y n45j 369 1024 [0x8aa9f5d8fccf98c0c0fd000faa84fa154f981f303ea981f4d2a2519c488ac5562894660268f8a4efedf8911bedf9ac46f9fac128cd349a6fab100a6061ecffb,0xeedcbb4609326304bea002b4285f2a02b4ef555c9e821550ab428007e8798c0c13460aaec7d53e8509f55857545545557657c9005545bef25530545555aaad5,0x30fe3d9721e10f0af0af10fe5747e8ae3cec7176749a177df1ed768f927a2e2793188afb9af0ae22027c45afeee8061757687cc992c62e64aed15d958797132e,0x9818798c3cc617fbf93bf9302fe013009dfd757267c9817f304d1f57ed5fbbfdfefe20107bac267c9817f01349a303010007cdead91667f3faa2aabb320aa9e,0x6f80b0a4b0a400fa403cc606060bb1f4d181fb0807d22f2ebc38a90548be3af4fe4802df0b7de498180a915d855d845487d763eb93e630304d268fa400fd840,0xaeae4cf932601ff605f5f00bb3ae2ec0baf6ee1af64d82727595860609a4d1ff601f2601f303e607d347d357c05f00bb2448beb817d7c0249b7a917e748900be,0xab74cc0413c9505e0a79315ddd45da2bb28be3c5be665711013505e0aef67e4b18b3f13f0f1f932e3fb8fee3f1821f30986faf8c2faf8027ec9fb00c0c1349a,0xc62c9c27224e2cc9c8c109c30c3cb89976edd7c6152f94822e8f133199807889467ee2e1af66660dfd99bdc6148944a254021f35fbc0e55c79d3ee9f74404d4,0x137b22cd76e0acd680aa9ef6bb47c9545e0af93188ac3f8f65c87843c2bc2bc2b87b7f82620e22e1fcb00fd15c79d8e2faf045cddd01d5f1fa1342efbe3d93925,0x253537d586debd72c265aa87e7acfebedbf1224488df9ab7e6a2519d644611fdd64460dfd89466652e4e652fcf3ef7dd2f37fba5fec4a33a5e6fa5e6f359bcca,0xbb1c51d8e73cd8e4fbbb9f9dd9b238fcaf359405d03079ba5691fbf9901f9b4e89122449d6bff18d758feb318e916154eb665855baa8b4296e7d6af5b3f54d75,0xba85542ad543e7b549abf29b4d16a3d57c7bfe0bfe134357b57df3edde638ad5055834dbe9fdf3ee39ed5b0d7b74ff3cabcabcc739256dbcf2ce3bbcabb9d37d,0x2aee74df5d79cf289779d9f8f9e79b1c9fe76702ffb5d9b5682eac1adf7f380bbbf7acef3a7f26b9b2f3ddd1e3c769aad4ad4ac0b02a01d7bd5a9517c4816abc,0xf4db978f20b6c2b682db69ba34d1ae8d346b9e60bd336d3417cc1705c17a66caefbf982c56d05b6faefdff7fdfd1afbda35d2b8ff3ce5ee81cf2afce59b7779,0x4ef41de83bd0779f20868f9f5a05fbd07dddede427a0535c2a13d997bfdd132c33cca1927639c540818a73e5686f90d1f70065e3c760bfbf96da678f1d6cdbef,0xb44ed0bb40ed739ae6a9c3236c6dcdb3cecebb58ed43a23e3cd734eee90d0db6c5cfa6c868f9b073e41f0db3e1b67c36cf86d9de89b695dd0f791bc80cc35c8,0x50035ee8be31e3c319f76b5cc3e3e0ccdaf6a0f9b2741f203a5303a52b06074a6074a7ccde305a5e9fe3b182a13d132864dd04ee19ef9a08ff9b91b636e6da37,0xa0041f41f41f3e41f3ef619de8011d6f20541f42b8ec03a76fb7df51d01803a20b0ef050ca3b1ee4101b2d8b73e9685e20bda7dc061f0c864c01d31e3c31a47,0x1d4faceea2f54268fba03a43461f78f1ab70c817d367de3c6a5c3236c6dba05f5f0083e3e0caf68db6cdcf9d3ebe3e00f86d9f0db0f78cde40683e89b699e6c0,0x3eea52a52a7bdeff825e99922448b754893e758daffc6ddd63facdb3a4ea2a9d6ccb0ab75516852dcfacdeb47ea9aea53537d5baf5cb0996aa1eaeb3aaeab3d6,0x384146c6633126ab1d47aa16a85225128952a44fcb1d563a85a8f55f3e0809a8aeaf76ac6a370ea0aa1eaacd85ec152af7689da88a5601526ab1ef16a145fabf,0xdc5b9fcfc2611344d2af19ff091c2612a3f9feac258f8d709f3096b096689665a82c8985287f3fd8c23fe03ff848e1309d7dfbd13ff36c66612c61057fd601ff,0xdceee3bef19778cac93b20f98cc65f97f53fdafaf5c2a6aac7f3ff5154eb665855bae6330b2256f9f2bf5fe7fcb1d535d60ad36adfdab750fada753fd45ebcd6,0xa32c118ca8c8ce2b86cf3b3ae65711c332bca794e1b9966665c27466fdd60b0e928c70ba0e2a30a8c7c64cccccca7c78b1e2bca4f6d5c3e015195ac15ac0546,0x98c9b8c9192325e5232339ce1b78eddbb74edcbba4ef29cd70dbe799464672ddca70e6439999e08f8f99725d1ba4a33aae8c8c1f4946751d601ac119608cb0,0x2e9b87bdb80b464cc865a47f89fe6431b0d19601f49759c3e921a33aee1ac382a49943a99f7a83701fa4865a7f4c649fd39914b7845c10e653e22793ff36e87,0x2b0aba4a37b0dd173fda2c04c9fc558f8c9156151ad3538ffab7ddeca6e0588234b5a5ac082d74bd4a617b28eb06324fe324fe8dc07f3f86325e57037ae1ac9,0x13fb9ee1ef646465921cc86b4c9fc358fe7f5919cc75a3d6decb067f3f868dd2519d87464658232c1196465857ea49fea721c3a91aa719eaded52c95be57dc17,0x1b21ddf4a65287402bb3650a1d2b69542a80a8142d2bd2bd2aa5aa0a74ac12e0504d50d9b3a56a7ea95cd2bd7c560bb545ea442f52b335031927f3ff49e01927f,0x153a6d6dbf4a36b56ad74a756bef4a0093a01c7ae3d6c9033652828d8c0c125a48d9b5a44c294a159380d934dbef4db7629f5dd09baa9dfa17cea9b53efa9ccd4,0xefdd6af7eebb95f4baf7b4bafa6c03630306cda148944a251289b5d29d29d29d29d29d284ea9f4a74a7568050053a6ca74a3b2ea3b4feed06b5d0aa74d944d36,0x4f06bcbbf0d5d67b7e7b7eebdf86bbf0d748ba4f69685da07d2f4386eb5b74adba53e94edbe9791f4f2eff49e0d4f27bac54f758a9e9e9eeb8f4f75cca7bac5,0x4149e793d6d5b56d8f4f7cdd3cf279e4f7b1d3eef4ff2400527bacf27bac34f4f5b56d4f4f75894661b74edcbbe8ef7386eb8f4f5b53dd7bf3c1a9edf86bbf,0x18f4f7fe680627c2e170b77dc14f8386de3b76efabbdee19e83879f870507070f3eefca1f29ee53d77829ea70da37689eef7a5c3bbddc7bbde573cf0bf2f2c1c,0x1e02d92f3e5e61941ce6fcbb019f070321cdfa70e5f3211cdcdb10b442d163a7f8b1a4741d83a5775d0f33a1e27f0c1ce7613f4e17a69e49e7a2bc1c2c38f4f,0x483f6fadd6eb7a8581d3dae1f47ba7adfa779fa79dfa78de5f5070817f18bf8d8d8d8d8d2fa97d366d62161c2cb4f4780c362c42f4e17a61902a361bd70df67,0x261a142818aa156d68f907e91a54554c7fe6a45664fab43ad9b15a9faa5734a9ff8ac177a62f8e227ab4ed1d96c2c03d073821660f9386f03829f17d6eb65c1c,0x16df7b6fbfad306cb6da65e21d36d3009004891222822c292d68f907e91a8891a31ff9b41724fa430ebefdeb7629f5cfda26eb8ffc494cbada62edb64bbbd3156,0x15a5eb56b4dea530bc559d577dfcbc79cb6e5e3ce62416db4cf1e3bf790165bad9b6b75ba6e40774dcabb4da66d05c1705e99b6995da6576995da6fb05c16da0b,0x6170b58085ad11689a9a98bea6d6eb658a405d6f4635310975f02a02a8953fae2d428bcbea6f95f572ea148062da2c04458588b44fab36fab7dc6d4d4c4084b,0x1d98b3317a7bc95cf063e3aa5fae2e44ecbc70bd89112a0073b79222b347646017126305d941e0a027025b8886d22cfb11f99889f05623ee59e512244c6c6c6c6,0x16c601eb6b007a606051061b36d9df4cefba7bc9463ff37a03d02077d943601d01d6cd941dd4eea7b7a190a10307a56774055e9b0bc5edb9a5ff4591451061b36,0x28457eae08ea8aa8aaccaa1ccccab843cc86aa7cc8aa8b329eaef6f2a2aaad556a8aac3bd999902087d9d01b366cbea1d36000f5dd4eeafb7a180aa055e85e2f,0xf9acfe840ef67eee3bb6f053d9fc0cead0a132accab32accaa2bf560e7a08457eac18e85542aa156850dea077ef1dfbc77ef59fef1df33bdbdbcaccccaa77a1,0xece953eaccbba9dd485542a8afe0f7030457ea907c1ae055de3fbc7ea3f5798c99f358993fa6a9fd33f616710b7670665de1cf84bd5684a4f889e63ff34fcc9f,0x869c1830602f5cec8ddeb3781379adeb03380cb032c0ce03913aa2811557ac0cb0c28114e54b02183019cf5ce55349a5681859ff9a087d8ef3bbafd72fe0b7,0x19b6bfcf17fcb9573ea0674e033a72ab939ad5839e0f78305539418e5063959a39472a806026b02f581cd669502a81394043069c1a7069d9a9c183509c18e51ca,0x22fdf5406ee8bfec93f5ef924fd506a17da5442a967d2ea207dc154d9f47c4548aa9b4d02abef902e9a7c7d56cc3d9f59256f81adf3c67d1f2d23e3a6ecffb6a,0x13e6108b8640be9baa49aa9b24d524d524d483e3e0cde7bc54e1373e74faf8f80aa493eaa49a915068aa9b4d02a00fd5f2107f87cfaa3e7c1d40205f688c0dea,0x6a5e21392aacf85deae7e5369b4da6ab52bf205d36726a561d7a95a8b670cbecfa8dab7c85debff2d7c70f77e418fc56a56bfcf17fc26afcf7c55d507f9849cc,0x18e21550ab550a9fded54d86ddd1b6aa6c34f4dbf7b50da36d5f2187f836a1aa72550ea01d02a0dd8da95c2f82e8bfeabf5ef57dd506a178b510a8365bfeeacb,0x22ff9123d4f78bdb0bc0d82f0f60bc5d82f88df674f7ece9efd82f8350bfed42f97b05e43636816b9bf30e3f2f1e72ac729aad54d56a56a5605aaf399c9561e7,0xccfa6df6673399cce661b2fa033396de5f4066678c0f44ae06ceb675b3ad9d6cab655b2ad956cab655add6cb5f7a4036b7ad9b05fb3654f7bdef7bde2fd9536,0xdecea3625213043ca074d9b21433301d80ed0bb43d09bdea67d4ce67d4cd0bbe599ccfa7e7e9606581432c09e4207a03d669f80f52fa03a9981d4cf950ccd5a1,0x13c0a6c7849e98bd6c0a7741df2a1e90f40493aef407eeb66ce8497e12482a780cb02195a16b476e38c28662c6df7a33750a270ae94b31fad34e75b594f16ca3b,0x142aa1550ab42869a07b4c7e98fd34aa5509957950a13cae04e793d54f55be9eaa7aa1a7a7ab1e9e9eaa7bac54f55be9eaa7aa204f553d5b35f4a7abbda53d530,0x4c604de63038fb98c0cb021a63032c09e565811559604c6462cb02188e5810c472c0f9201e4fa1a53dd71eeb568508f563d3dcbd4f4f55d6a9e54f5042795e5,0xadf6871438b2dfe2a04c604c6a8295056b5596472c8e5e688e5d02303b92064bd039acd2a055965ef4c6065919186230c472f341a591d03c46464646479a0c6f,0x432db17c3a7f045ada2f07ff321aadf0f9ab88803e71763ba2c6f22c508a2a143aaa02ae7f42e57eb595e94cad0a04284ba142277ea844ce8567145406fad0,0x2ec36593024ddcb8e4db6c0cb76bb06540b8380a816ccf02a1b247ab1f146f79c56ec05bcc3e607bfdfeffa09b232970efa2a3485513288a9fc28def3bf5efe7,0x5d76addf2bb75dba4ddbaec9baed5bbe57e7e740bc02efb03ed08156055812605d9376060c1832b3ba03b01dd38ec9b6dc17cbf5dfd5733bfbb292ee67336db,0xacdf8a34fd66e335c6cd9e7f6602cdfaeccdacdf7efdb37507b662042cd2cc766b31496d666d66fbf63f7ed99b7427c93e5e3ce50a175dbc76eab26855bb6db,0x122225133b79222b3476462c7124a0bb283c113025b88b57e459f623f33113e0ac4774a73a4b3e230538a09029e3ce6cd66b3598a3566053bd9b1df29eb5a364,0x3b88860b387d88c17d28b18283d8902ece705bb713c8bc23f91112b9222791d91791db4b8694760a084459f63848ecbcca73074a52d282184ad097478943e30f,0x199222d844547e7e5668951eeda44d1a6ee9b6f360a084459f460af8afa230507b121419cb85bbfc5173c48b6448990acd128b884a2269741269388d3773d1df4,0x24df3ccccaac82aa7a1fc7b2e87f04cb90f087857854bb92e7a2b8f3b1c99749a177df1ee66360fc4e18d84f3d1713ff88afb9af0ae22027c45d8aeeef4779d,0x1b358cc7614511fe247f89fe0928a288a093483e234b5a3e9b6f2191f23f12d22b06123e56849fc3843f991360e94b0f993187d08b9c9df73d17bc5cd5515599,0x4699acd4d55140bd71022813d18ae9ef3516b9773d15c79dcd3d78f3c4df137c5eb8d4e7b7ac0fb7af387a2e219f100d8cee8688675eb2993122228a8793c0f1,0x91694c9225dbaaec47f1b2d1bf3f8d1ec68c89bc74e85cf4dc7e25685d66d8ff6c6d705614b65e654fee16ef1c3f4c0fb8c3e30f8c1825d144dcd70c8b3b5,0x6337266df98c9fa51ebbe7eeaecec62eec60fc65d319e03878132631768bb478063cffec7ed1e961f993078662d22bc40c67833c365c70fc108d86ee9669a037,0x13eee67333eee581c5fbb594065bbb1324a3670e3772993151ab96633115dad576d323f9ff311a3c63e3e8f7cfe3144633c472e5dc678e33c719e38c9709538a,0x5dbaeccfdd80ed0ed07ddbaee3a775d99fbb01f9f9006e06565018fdd08133f0267e05650176db6ec0c1827c7f4e22537755bb56ee9c77d01f5dfd33f99983b,0x141fe63b730033f0ca142e9f69f69f680ef4e21da1])) (by decide +kernel)) (A (f8 n45d8_1 (Y n45h 369 1024 [0x1162cc0f16966ef379ab2c11f882bfc40f00543f5305770006e3a15a664001f5318647835dc0ddb037341a1c184816d081181323170a1624929a102185ee20430,0x11d81e20d6804210835a010bc42d08d0f68782298d8f87b011a234ecdecdecdecd27e1ff9feb7eb6febe2ffc763dfc8a636fd1bf8442c58810210b2310811984b,0x743033033032f818ec03060c19a06032fe06be2649687060e3d1589924bfa57d20c18ed3f8761a1c19c1c0c7631a1162c1d8397cb165fc70be5f03b08651c479,0x1b96279a7071a9e5363f993f880ef40d0873a08e868d1a00931c364413b2427e4cf7a017171d2eeaa171717050687ec1b43859e08f843737585f17f0b0306b1a,0xcc462021c04175c1ad0087bae106b4687b43c1a68498e6c8a3d9d9bd9bd9bd9a7fe13f3ec86fb7f7f5f90c7f210f7f931cd10872162c2193ba311ae991dc4315,0x261e1e1e1975c092c92c4f0f0d63b0f0d62eb826499fbe1e1f3ce70f0e4619323a525842a24089cc9e1c62361cc8be19b8bc38c45d3d258e2c8e4964f129993,0x265bf79949423c7c9837a5ef196fde65248c003278c9637b7dedf7b7c7be3bdbf7efdfbf7dedf7b7c5e38f7a778bf5ebdbc48120bb0c273c3985d86092f0e471,0x12994cb399673294a5996659966538e38e38e39238e9ce7329c716653a674e6599d3deba88fbd7af6fbd7b7996f32df7b7ef94077c7423c7c9c37af6fdf268de,0x677dbefb7bc5b7bd6e5bc5b2bc75be4038c0deb738b1c71ef555de64ace739ce739aa554a645de59ce659d94d59ccaace65329ccbbe732ce738d3296659ccb3,0x199b7b79928395dda77977deb7b72db96421954aacca425bceed33b78c58d6f32efde52c966f16f4964d1bd79497794c8a529665bc8b32de4590707998ede3b7,0x4b1b05e655552947fca3fe3cb2593864b82e554a5296651e5994797fdf7f99fdde3a37efde0bf782fdcfe2f73f9dd8b3f8a7773fbb38a3d97d5e6f4cde990707,0x8383cc9c72ce999d39ce739b299d3c906674e7271c71d33a7f1f332a8ffe3d5c179507f2ae0bce43fd52aa3d592dfb9552e0b947e43fe3019de5df3290966ac6,0xcfe7767773f9dd9ddcceabcef99df320e0f3399cf7ce7be673be6731a7339ce41c1e656b99ce739cef9ef9ce666667339994077ce667399ce73399cce667339,0x559932fcff39d94e7339cc69fdaf33fef99fe739fd55559507f3bf7cce739cfed79b5e73ffe7ffcff3fcfcca7f3fce7f9fe7f9fff3fcffdf7f93bb48eee7dcfb,0x2f08994b23bccaf6fdf7a2a16fc65719444cb7ef32bd7b7efbd78ae3f15c7e32dfbcc8ae3f15c7ebdbe3df950c77b7efbd7b7e4a37b7efdfbf7dedf7b7c71c7f,0xaa57f8ff95fe3ff7bf3fbd33f8ffcfe3fffdff57e3fe3ef7f7f77bbdffbd31f7958c77b7f77bf6578eed3be4c37bb3bfbfbdfddeeef771c757bc3ef6fdfbf7ef,0x2a52a6546ea56ff8f56f4abbe77effaaaceff9903ef0732fcefdf31bef18bc43356ca5a18dbe7f8ec7e3c1c783caa3f9dfbe721fee08b802eed2c0ca43f577ef,0x1527f632cfb32afabb0e994a52a61100b30085528aa5154a92454a5295a654be252a8c1952f0c0235dc54ba3d35eea52a6a15294a5175c11a8aa9859aa32814a,0x546752b5eea9ac54a33a8ceaea8cfd2e98ba62a8aa29831781bbc0c52f0374bc0ca2ebdd4298c487d574c2ecba97d5aa7d9cc431bb18c1a7d53d2e8f53d4774e,0xf571a376738dd8d1a7d9cfb174f8d1a376c8e8d1a3763167d9963754bb8e995340cd2260da6d34ce260ca54cc31e0d77ee9a651ec5835dfaa9907b5dfb5dfa67,0xcde2d78d38d38d38d36bf55e918fd4bb39f634fa7279c9e736a64f9ff1c9f38d1a7d4f3ba58c58c58c58c59967d8c52c6e963462c68c28d1baac68ddbd46346,0x4b8b8b85415554a55d70a99354e42a5294a529464a5294a554aa956c34c54e6296754e229ea528e5294a5175c1352953141670aabba94a529532a8ca524d7552,0xfc79a2112f2e2162c44c9dd188d74ca706e2186f7084f34e0e353c8ff327f583c014280b803f250aa66478020050a1428206342751ec2409701502e2e2e2e2e,0x91a34c4a346128d188ba7c65a31647465a311a664e6300878204175c0a505d702942ad76baa1a681031b3b0f6766f66f66f6683fff104fcfabf57e3fe3fe3fb,0x2db7da86f5db6e5ec76db6ca56e336d89024175c139c6985d702d64e3469975c092c92c4d68cb1cb1cb175c11a66313399cc698d31a34c6584461223139939c6,0x16d56fbd9b719beb6df6a1bd76db97b1db6db295b5b6dab3c0f7bb2991db6db6db6db6db55b55b59db9dc65b67d6e73eb6db67369edb6ab6ab7530b7dadf7bd,0x19f06311810d325db3716dcc8ba7fbb2c716475062b278e4dcc9b66e2f033f0f7beed3f8b6db6db6db6d97363183dbd6e7d13ad8219b9ec5b6db1ddb59b6ea51,0x10a0842eb83b7b42e6c1b61ed6e8111b04337400975c1eecb5082b03bac3bac3bb6dac5cd83bbcb6eee360866ddddb6db6db7771ddbf765842a2a0853d3e893,0x4d4f07b7326d90c1f438930c3fbdf94d440b6db6db6db6db776efd6c4746345b1b6bb6ab6db7db66b6df7b4e8b7dadcdb8cdf5b6faf5dbb1db6ca56d56db1791,0x23c40ab5c0789b1036e2d8db5db5434d0a618da247b3b37b37b6db346eff6c412d8daadaadb6db6d8fedb1e688453c22c5822628c4614c976c862adcc4f34e0e,0x3decbd8fdec3025eafbd568d1594c8fdef4a52abd57b3d8f52ece7decb6cfbdea7f4ee97b460abde8f57bda2c7bdbd6fb1bbd7afdb1fb12097b1bbd07808102,0x114f2c14b0ac12003bb84c8c288d417960868643705e86901394d488f7bd294a76eecfa277b498f6f6771e97fbbdeadd1dfa5ed143d57adf67d8dde06ef6a1bd7,0x18987a5feef7a1d53dd5a971eadd29d85c7a5bcba5294e9da044ee76eafb320f7b3ef635bbdbcb77a5eaf6200ed0850002c962b4cc8004e2217f89747a14a0d77,0x11dd61dd6eac3bf4b8a1250a5fe2de5d297a5bc8772a9e58410faa82efbb4fa24e7918dd8c5fe9f75ef2e8f62e9ea7963bb64752a2b27f6def0b8943bd3a74e9d,0x1ef7a5294477a3d5e9da8c7aaf5afdef4def7d2f5bed0a3dedecfb1baaf7af5fb63f61012f487de8be085242175c1dbda1dbba77b7b5dfb5dfa5d7029e5a98158,0x1e9d1c3f55eb5fa1a6854336a41ececdecde9bdf4f9424a1552abd297a51fd9479a2114308beac176628dd8c29f551753cd3ba71a9fd1e228fa8447d40350ea21,0xf55eabd9187bdbd6fbdea2a647ebd7b1fa52f7bd2f6241e965fa5e94aaf55ed003d5f673ef62f87def7b3ef6377b17ef67dea7f4ee97a0f0100f10840ab5c3a2,0x3dedec863d57adf67d8ddef71535763da87d7af2fdb1fa52f7bd2f6181e965fa5e94a76eed02277b1ebbdcedd5f7bd9f7abef63ef54f77ab76dfa5eab548f7b3,0x23eac1ef55eb7d8c47bdbd9f6377bda875e0f5ebd8fd297bde97b080f4b2fd2f4a511de8f57bd3a36f5f2ec8377bd9f7a43ef65fbd177a6f7be97abe8d563d,0x3f37becd9a832b578ce7db3566ace34e736fadf495323cd1e750e6f5e5e763ce739ccb32ce6bfd399ccbae059d64e739cc6d73eae6dcceccac71cb4ebfc3ead1,0x2575f6ef1df78eebed178bc5ead60339ab38d36bcdaf39cd5ab05beb7da54c8f37af63ce732ccb3fa834ff398aaaaaa22a011675939ce731b6bcfad79b733bf,0x95fb7b47e2b8fc571f8ae42e571f8ae57178bc5e572bf68fc3b8eeef7eda0867e15f6afb6921a40453d0b242c88e1435888a8f1cd3c0ae70eb9c3e6a344ae57,0xfcdefb3478bc78f1e42fdbdb57890bbca2f20d72242f5708bfb7b6ab117b8422faa845e42e2faa47b5defdb5f8f6f68eeef7edaf4477ed1dfb477ed1dfb477ed,0x23ead16fadf477ed1dfb5def60088354377bbd797af86c77ae571e571e51e51ff178ff8f1e228711f70f1f70f115088b5821b6505931ee203858b623b996bcdf,0x3db1db6debf6f695b2b6db6db6db6db6defcdd463eecdb6dad5da4c7b7adadb49b6db33b6a6dbed1ea8f57b7b7b555485c78fac0633ce2f30ce5b6ba18d3178f,0x1974747a2468815f6d97db6a906a2197973ac73ac79797a1067f15f6afb6981a444e475d8ebb1ce47474747971da5db1eab6dd6e35c0b7dbdbdec66db9b7d6fbd,0xd7e3600cbd43edb1d1ec747b1ec7b1ec7b1d1ec7471db6db6af065ec7b1e5c76ededaec51ec7b1d1d1e5d1e5d1e5ec7b1e5d1d1fb51e5d1ec7b1d1d1d1c7697,0x117db96e5b55b55b376cddb6db1f576c7d5c4dabf9b62fe43b6b95b74d0ccdb8cd78cdcd59b6ab66edcbb69ed9d5739b4fab90c86dd8f2f2f63cbcbf6afc3b6ed,0x15b66edcbb69edd91d2408ee737174fb31cdcdcddbf8f99b047ff555fcaad796c86436f21fedb9372db5db57f57abfe6a19bd843579abb5eaead5db6cdc4dfdb,0x641c1e66cc737b187b6477371dcdcddb6cddb96e5dddb96ec4196cf866ddddb376cddb6db7771ddbb31cdc4dab2ab629f766d7336d4f4cdb8c7c3466e7470cdb,0x16db6e736e739b6ace6d8a736d739b7650ce6dce736e739b719b9b72edcdbb23a739b7174f9ce736e57f199b146641c1e67b7b65b076e5b331fb5b7296dc9b72,0x12bb91a82f2c0b923024aaa959a2ace739ce739b6ab6ab6936e4dd70d36e73393ce4f3b49b27a39c9f39ce6736da7cdb9b6ace6dcdbb306736e6dce6d9bb73,0x132393d2bc8b9db3b167794ef23248bae0d68297bad7637634f538da8d3ecd6b7b75979d95009890004992d3320013981a1cc9784b4044f580e5824008c0a2701,0x1cc9d7ed9938bdb327c307db327cd993cde3ed9938bfdb3275fb664fbfdb3275e64e9240e0f32b3aceb48a56fe5556fe59d679c68c58d39956759d248e4f493ce,0xa4b5a5463b863690da229ff2f6f6cc9c5a972f485bcbc5a972f3216f2f4fedec9c5bcbc5bcbd3ad3a49c7e4e3f664f993e62ba74e3f271f93990b53a5cbd2f6,0xa47131c4c7591313239323cff9ad389a7fcd69c4c735a7131cd69c4c935a7132dad3898e389a7fcd69c4d3fe6b4e2659c4c7dd5492f64fed993fb664ff97b27,0x834c322a071c71c71cb4925a491c9e735a7135935a4c735a4cd69c4d64d69335a7132fbdefef75f1c71c724b5a44d64d6b5a71313239323931c713239c4cb26,0x15885989b444205e2111ac46ef2f6f11ab0f0e2f8f00b854b86e0402e03f260ad3322007802a35c97c4b5044ec685aa3d8480a84e63303438c136095dc8d41796,0x3b683d2227a044210836ddb41c4110840f0f0f0f09d8db587b011a234ecdecdecdecd27e0817c457ffc90ff1fbe3f7c7ef8fddfd3b1a3c7881089d073084b3f2,0x16baa1a6827636d71ececdecdecdecd11f2bfc27e7d5fabf1ff1ff1fdfc79a210a88e79885188bc610a64dc222186e211174f11a7164708d4f078be3c78836d,0x19a4919d467515732ce73399993369ce6aaaaaa52cf0f0e7dc3c3ecfaa88c70cc1470d53e89e9e91c71c8e9f3583c43c10201f75c2055ae03eeb841b6eda2ad7,0x20013230a0dff0b5c822c118abc2c119214868499724bcb4cc800676164c83d072d1d9f437097053dd23582f2c122aaa49253994b39cebb975c13515530b39c6,0x15ae31582e285f618b7914a52cc8644b794ca164d1bd795ebc5dff2c0139087a989804a6e1bdb235dc986e4bb94b85f0eb1710ac471c8c00816c0811c6118523,0x10052c480149924e15a6641e00801f224189947a0e46e745d20310c18405d1979a13fbb090bae02dc5772d7728a8a84e2713d86991c652eb8bcb5e58ab5e29bfe,0x152a32a602ad912bb8294a5294da94dcaa54a549e2a5294a6eeab505b6d58787680ebdd4a51bb652835dc375281e2820d4a5287800f15001e502321023026462e,0x18c98002816b05ac009b0b238b0b2c462af0b02c92664592b24deb4cc8004e60b984c2302c26133095fe13d60396091811df94a52ade107dcabadd11446a52a5c,0x19ce6175c4e6b23cd626b4d619b2ccd962eb899ce67399399ce499cce650166d39ce66b004e73266873264c8bce5c26112de12e865847589ae4540b7c40993,0x6356f2f6fbca58b5caa0004e6035c06b8170a89035dae00a58900f932192d3322a0080264c9835c1ae13099c450613cd03bb090bae098a84e732eb89ce731fd1,0x838a3700892d6911aa35046abcb067519d467519d457172b8e4694653b492b94a47e91fa6f6fbcadf31aa32b820789d811994b16acc4d02a1782f5524246b,0x9182eb88c1c61aee175c0118abc2c175c01f1a61265c92f2d332201e03c0401305425c041985934882f23342f76120f8c7846a55be20f50a5708ac2352ad81,0x5652ca594b175c239be77a3ccef94799799798f7c6adf32ea9d445f0be2d5111d1c395bcdea389a85501098a0aa96122f1c6adfbe41e000a8175c2a0f5893343,0x2b47995ca532f32f3b08be17c5ae22ea68e1e4a47470e52c5a8e26b150ec0ecaa6045ae460876d78bc5e0bae0475291c2eb82f29571088fbf7a3975c11aa350a,0x91dd7460c18eda32323238d45d70b294b08ea52385d70b294b11a95720892d69175c4c6b8d4b9975238b9]) (by decide +kernel)) (f8 n45d8_2 (Y n45h 369 1024 [0x1ba3546ab8cea33a8cea33a85fffc5ffae57fbbebfa5f1ff1ffbdbef2b7fe350beafe7f17e7f5dcbfc774ff1ae8df9dce0df37b8dff4c8dc9ff3ae3be9f72d7f,0x6739aa6aa9c66abc74d5354d5352b39a8539aa32a6a8d5354e7354e7351bce6aa7c67351ca9a93d539abeac772b747ffdd77ee52aefdd77ee52ae496b4bf75df,0x5718b34b5ee5372ccaa78a9e53947153d4b5954aaaa8d59ce6ace76c34d4a9cd555556352a39ce7333a8cea546a47528cea33a8cea33a95354d4b54d4a9aa6a,0x15a94baee5d31632a8a9156533a8cea546a8d4a33a8cea2a8ce52e98ba62ad4b2a922aca925c0c5296a81296f6fbcade58d422aba654a2b986655a9658d532c6,0x3648f648f1e8edb6d768c5a31c7760a3d95923a3cba3cba3c71c68f2e8f65648e8f2e8f2e8f2e8f2e8f178e3479747b2b24747974797b2b2b25471aa38d692d2,0x152db536b5adb49b376cddb6dbbdbef2b7b71a84dabbf2ad8af019b6b52db8d536e32e33734a6d9bb66edcbb69ed9ca39b4f52d6dc6c20eda3bb86ef1b247b247,0x13b002c843624aa7c990000701ce9aeabd040a80ba2c2c5c2a38d51c6b49692d4a5b7bf36e4dc6a6dca36d6da467519d4a8d51a9467519d4676db537bf37bf36b,0x9b798f6766f6694deca1a684942aa554a5296608a299428feca3cd1e0087c8409f20452186e21130864b884068683c5f0070a0038715004013231b68032f0d97,0x1426c6a3f6766f66869a766f6693f3f3fce64ff39fcfcff3fcfbfccd5401139cc98a64c991798815102106869317c55ae051c38a95ae58cc4011310298a88a543,0x4decd27e4c17c53f9f57eafc7fc7fc7f7f1e68f1e2162c40814c59188408cc0eb160f981e0e207838859bbcde6ac1e2f9398d70264e730a19432739cc6bce730,0x16db576d2b486d8b6cad16da6daa56dba0d8787a0dbf36d8e1d40c1a9bbb775440ab5c1ed114c4214c36ddb41c8110842ad76baa27636f41ec04688d3b37b37b,0xf72e6d858b2d710e0758b0738db038ec6d81ea4117cbe9152b76d2b446dbb6edbb6eda50ca1c69c69efc387036d070fd9bd9bb6edadb77df9bfedbfdfa3cb6d,0x25292fdf72e1b60bd0497adab08e0e0e8e2ddf6b08f8860db0383de622ddf6b1b6eda23e21b10c8e8e2fa57c8f332fdf72eb1324e21a51e65e65d1d1c97ece0e,0x1ef67dea49753fa9e774eef56b7e94a52f4a5ef4a5e94a1de9d3a74ece7decc3e76ef7a74ec8e2775d5f7b1bbd0ea7f563bab77b1f56bdd5ba50a5e94bde94bd,0x29da714e3c9ff24e9f3274e2f4f548e64f128a72ba7cc9d3990b53a5cbd24bbd5f7bdcedd1eeabdc3ece7dec5f0fbdef4eddd91c4ef63d77baef7b1bbd9f7b17,0xa43ce488bc7b327cd9b30bf3259b3275e6cc9c59b327c3473664f9b3275e6cc2d4b97a42de5e2d4b97990b797a7168b538b7978b797e64eb16ef16e64e9d69d2,0xf4e88ef4439d3adfdd1eef7a763413b140e76ef661d7deb983de90fbd0edffba6e2a3defbd8fab5eeadd2853a52f7a52f4a53eeaa5993e64f9b327fcb327496b,0x1cc212cfc96216623dc422ffc6e2c3d808d11a766f66f66f66ef2312cdbc2de6ac27e0d40ffe23fc537ed11f8bff5508887c7e57f88fca23dfeffc685c77bd,0x224f36c8471a9fd3c9b7ca20928564315bfba52f67d8804b328ba59487b2dff8d10e201b46d07bc44f708842100da368204210bc43c3c3c3d1b0c6e220422291,0x1e9b3fbbdf4a14e94bde94bd29410e02010f75c201b46d04745f774e8dbd1ee8f744207ee239e62146ec5e30853ec7b8ba1a685ff8dc5c7b3b37b37a6f7d3bb17,0x84ceace05361605962316bc2c09e2c70b124c9250992640439de9def4e9d8d04ef633bdcedd5f7bd11de8f3bd3af97641bbdeafbd21f7b1f7a2ef43ab2ddeb2f,0x32579a4849bd6f31ac00676000b86fe0048eeba2a00802646260d73ad7099d59c0165813c34e3b24909284fc990033b000680162ceacd740027305c6098463ab,0x15c7a1cb17286fc1d1a5e928c5e081e7d70466d2c5eb30b5e89e1a38d68d68c235af2c5bad6eb696d2dbc8e35ad7af6f59611ccdb021324ae529d4d5625721c1,0x4ced30e2c2eb80231cc13ae46ba201e03c0400430219d1e023b9858b0bae27861602316bc2c1186de3b0bae2424a13f266310e2536351e81f014afb1582f17a,0x9bdc43eaee8fb3d46ec6d4fab5f6deebb5747a8f575beadf5dd6ba7753f47693fa5b8a0e5d16e2aca974a5ecfb0b09665a647a5bd6e58f408700002eb8231f11,0x1388bdc2e9eb59632272c9e175c0ce0ccdb424b21a5bfa752e53215199cd3424ca636f370bad74775d1dcbbae15dad5c2d76e176e5f57aeebbae8ae21f55b85d,0x19969f1e96f5b963d0810e17e88afe10bae0d6808775ce41b9a37d1a1ed37f088d510e2c15f2210c864f5188da98bd2a1bea30bae0b85d6c68562dd6b75b4b696,0x2bd767aeea7d16887d5742e9bea3757a8fb3d46ec6d4fb39f6df56fad47a8f5ab7d5bebbad74eec5e34fd595e3b49fd2aa554b1e8b6d8c659967d297b3ec2825,0x7ab5f6740f331ea3d4dbeadf5d5eb4be9dd8bc69fab2bc7693fa592c964b255952ede452de5d9f6dee59954f74b7adcb1eb51aba8e3e79f3cf9f5a9ebbaee97d,0x134ecdecd0d3427e7fa1ffa19d6ffef91f506fd5824223ff88fca83dfc0a63663998e641c1e675a99eebb2beaf5dd775d1490faac8ba6f33eae63ecf51bb1b53,0x4aff11f9547bfc14c69d0df23ad01f21f27cba19cf73c7437c9f2e86431f27c9f2377c88d44010f97438c4613e410c8c45df2100a184200a6371b1ececdecd0d,0x111b881e1e1e1e8d8637110b1620408862c8c42046612c58b303c4220a6371c1ec04688d3b37b37b37b3778b3779ab09f83523ff88ff5bf5b7c5ffab4444243f,0x1f88f9bfdcbf2b0f7fbe18d07802001077bcf03e520c01a3a6fdef407ee02ce88ea42ce381bd802962424a484c9323c40368da0f9089f21084f900da36843042,0x2368432183f7162c113ba311ae98432e37b825a6e0f0f0f0f10c21dc6f7080d342f86371e1ececdecd384f34e353cecdecd0a9b7fe209f9ff06ff7f4c8107f3,0xdd706e692d1ae7d4e30bd45f5185d7024b24b16eb5bac7117493d6b248e593cd2da58bae04a66dc1267339894ce6ca12752e52656f292c67b8082a9b5d70806d,0x25bad6eb1c45f0c74f5acb2113964f0ab68a5c50bca4b7905554c5bca65bdcb32a9e0a5294b795b970c7592120c0847920bae09eb53042a24089cc9ea311b530,0x4e353c29bd941ff28824a1552ab3079665105294a51fd9479a30a2182085d706b4085454106e6e4f5188da9816e0dc29be8d174598b29b9630bae0c31d6c8856,0x29f30fe0fcaffcc7e061fd5c3f32efe91a0f0100f10840ab5c2190c814458b044c5188c298430a6e2029b8a95ae5984329b944069a150cdc8c7b3b37b34e13cd,0x8813e63319938b366eb52cc2f316879b32716b0734442109f3664f987f8730bf366048d4bb011a234ecdecdcc479966decdbcdcc766f6693f06a87ff11f4ff,0x383889f3664f985e65e6cc0b4d97cbd65adcbc16b6f58cc9d658b56cc47996b5eccb5b302d585ab0b99b7c426495a79cc9f30b95ce6260719abc6778b656b1f7,0x111a234ecdecdcc2cdde6e63b37b349f83563ff88fa7fa7cc75bf2bff31f8207f580fccbbfa469f754cc664ebcd98cc9d7985e61666166633664f1708b5ac1ce1,0x22d3d13d13d6908bf5a17ea571b7b7fff68fb8813e62319938a3663ad4b31985e6330b8c6622e2cc6633664e2d60e78884213e6cc9f31d6e6eb7366048d4bb0,0x2fa0e22313c210b42fd6b57e0e85a178bc42f1687b42fdfa5eb7e97ad7ffb5940eb56fffed64e36fab7d5beb5ad68ae2f17e8afabc445fa7b5ab8044d60e9e,0x8d8bc40adf56faecdecdfff65220cdc5a09e103d08d86d3c2f8bff790b6d68b629607ffcbd0fd2f5f5f42f8f7178170b685b563d9b4bd6617c4f6b583889f51,0x9c9f356629ae71ce739ce0919d6433bc74e34f59a1f70bc7dda102d05b4416d16962cd6a3dc5e2df8420b6c4f0979979b0df61158362622c3108d0bf42040043,0xc6b8d6b5ad6bdebdeb132a2e0c28d6b8d25ad270617b835662bbdbf7c6b5c6aae3173f3cd6dcf3e79f3cc4aaa28d6b8e7cfcf3393ce4f3a34f8ce4f99c74ce4f,0x9ab0e13cd38d4f08cd8fb3b37b37b37b3441bdfee0df1131961fcfe209f9f5fd2f8bff5a0fef77f8cd5c71ae312d25896b5ac4e888bc51ad71a4b5a5bd7bd6b,0xef5887e2b8a35ae3496b48ae3f15c7e5dedfbe35ad62c8c5820862a2c10b1296ae5a2231396c696cc16b0427bcb45f2d104323de5aacb4412d5892d696f166ef,0x26f66f66f66881ff2bfc44c1ff9fc413f3ebfa5f1ff1ffbddfe33563e38e35c625b34296242b12d6b589971c3c451ad71a4b5a5be35dedeb5c6b8d6b5ad6bdeb,0x31ad6b160f14609608982548c4b042c481d60e2231ce298a2e28cb982d6081e0e3c1c410c660446e2102d624b5a5bc59bbcd5871171279b64238d4f08cd8fb3b,0x7f3f8827e7d7f4be6ff72fdeeff19ab8e35c625a4b12d6b590c866e2375ae3496b4b7af7ad71ae35ad6b5af7af7ac4c40b830a35ae3496b49c18dcddc977b7ef,0x116462c10b151608589096b111898a32e60b5843086433710821843219b8840b5892d696f166ef3561c279a71a9e119b1f6766f66f66f6688031fee0df1131891,0x3f975bd6f5a3cb5fe5178ad77d889d21c4444b5ad6b8b6af2d15af7c5b57960ef5ef5ef5fe4b5fe5d0eb5dc2226b87a1c5d0f050f43d722b96477ef8b6ac8643,0x20874c458988846f166ef356766f66916d372e1ecde45c4b36c85bcd59d9bd9a23adff5bf11f5fdae4fc8c35e3f8df11f82c7f5d0fe5a1eff16d356b5aff2b43,0x4e2659c713239323931c713239c4cb26489ac89898e262647264738991c991c98e2659d6dcbb842ceb45d68258b162d673ad8426b8811d6ddd6dc20796b1e16b,0x28e5a5c7a71c71c71cb4925a491c9e71c4c7131c4c7131c4c7132fbdefef75f1c71c724b5a47131c71d6472f8e38997c71c4c71c7131c71c4c91c7132ce3898e,0x2175c11ad1ac696d2c76ee8ec6feefbdad775d5bbaec8822fbabe3151ede1d83b5bfbbf47762f1c6b6fdfd2e285e92dc6217794c8b7b45b3c56e94bd47ec3a25,0xeb4175c2dad2c3b0bd2e3d697a4a45117c2f8c5c4131e3904568c760ed2c5e8e16bd175c4c7a9bb0562399b90495ca53a9aec51c878651e69810bc1782eb835a,0x8ec3b13fbb383bb9fc47222c598b8872f962f05ce17cbe5f150e66f31267f77ddda2b1324e0bcafa4769af051c84c651e6a4108eeba308c23238d62eb85b5a58,0xdc49c74a3ac2e651c959349c4c70b95c9c4a3ca393fbbee7f059e0c70465ecbd62cf2fb05f1b116efb585f60b83b0be5f2f8765f2ddf6b0368da470d82f82ebe,0x2777da3ac4c924d24c708f28f27128f28e1d75c702c161c9eb175c2c7131c72c707132ce3961c2c388b9c72cb3838e262eb858e39616b098e3898e1672ce382e,0x95e0c12bd7a21ddf67024090727ac70713591c72ddf6b04c70b383bb383bb384838587071c4c2fbdefef7c6c45bbed616b098e3898e1b0e7361ce3811e651c9,0x3f32fc1a3faf863dfbe3dfbe38e3bd67af6fdfbf7efdfbf7ef7dc4cb2c1de2bdbf7debdbf7de13a8393888cb7ef32bd7b7efba86f5edfbef09b012b88cb7ef32,0x223786576fb841bdf669bf79bc7e84470ac85bf79c08b3d759eb841bdf669bf7821d71104f084196fde64213b7caff11fbddfeeb1349f820c3643f106f88fef,0xa5968ad28d6b8e35ae38ac5d51ca07161496b4a38d6bbb8638d6b8caed8895ed61496b48af07095ebf1de466ef3446f2cf0af02de46691f66fde45e311abe,0x116efb585ac1d87605d611db291c5c4496b48ae276b8af75e824c7df7778ac4c88e366328f36b892b94a60f19b00638d69fe8db418e3b3d1ad6b5ad6b5adf81,0xc71ad71c3ca3496b4a5e1e52f0f2591f6bee31659e5f462f96471acb58cbe365fdaf97c2c4ae5dc90b77dac2d62c7ec5f91392b2cb856b388f84b3d759ebb1c1,0x571c6b8e38d71c6bca872b18e3b2b25ad25a51ad6b8d6b5ad71f8d6dadb8e8c6b5c71ad71a4b5a52f5b65eb6c71c5d6b4ef1a778e3]) (by decide +kernel))))
  have e8:186 = n45d8.length:=by decide +kernel
  have f9:=S n45cfg (nx:=n45x8) q8 e8 rfl
  have q9:L n45T 9 n45d9:=(f9 n45d9 (G 815 n45g (Y n45j 369 1024 [0x15e1e16984c42fda2ffdaf2f584fd93f64fd93f67d717ac5d9d7773e983f0b3eb939f5d5fdae8e4c9a2ffd96d9c270c2cfc2cf9c27ce13e8bff64ce127efcde6,0xce3f38ffb9dedbf582519ce4667232293bfb7e1a786deb1bf709ff759356f97c55e157852f8b053fb6fc6fb6faf0ab286b7c345b8579bf1dfac4c5642d737ac,0x13feeb26adf2f8abc2af0a5f16a72b17850d143455e15f37f6df9d59117173f58dfac198ce6b117e7157b7f32faf59117c7f62519ab1558b359ac4891158aac5,0x33bac69ab7eb0663389123464c6b0afece35edbf582519ab1558b359ac4891158aac5caf72bdbed611eb22306fec4a33bed8d8d609c5277f6fc30f0cbd637ce1,0x71b5bad97ec87bd6f463eb5bade80e80e9bfd316fefa6cd9897e98a7e89cbebd9085de168d718e13e8d71978be8d71a0972fe34697f197a5e306cbc67c9fac6,0xb20e7d917149dfdbe5b65b7ec3f6df2f8abc2af0a5f16077f6df8df6df5e143450d157857c5fdb7e77b6fcd4016b0bf8d0bc6d2a68d51ae342cc216df9af45f,0x637dc1f71b1b04bf1abd057a34bf0674e82bd0436086c15e82a1a8d8d3feeb26a18a250e2440fcc1b7e6a2519ab1558b359ac4891158aac50fcc1b7e6a25199f,0xc13f06360c6c18d831b063483e0ce833bf3d82ccbce833a0ce83060c18338fce3f39199c8ccee5fce4663674e9d0636360a333a77e7b061178d3f07cd1b06107,0xb683d46f4cfbcbebcbd210b2fe31f2fe341ee5fc6f65fc62fe32f235b8578bf2f19650d2fcbc6775fac69dd63320eb93f99977661f97fe6659f97ec4bf2fd957,0x15e8d821b05650d8d82bd05dc78d9d06746c6c13d0b00f342f1f8d8d8d8d1e611f04151a5fb2f4be8d71b5bad97e5e90689f5bd18fad6eb7a03a03a3dd340fd36,0x8c6a0b5afee093824e0c183060b57ad5e9496a1ca4d634ee526c66c65a678d8306360b4ae4c98c6a0c1cf1a7e09f8d8d835391b1a5f8d5e82bd1a5f835906e1,0x185af5a2f260bf69e682bd0436d0360af5a3b6fa7275a4e3f1b69ed737993edab76b1ec6664d8cb54f63358d4bc18d831bece35590636360c6c18d20f824e0fb,0x43831b06363e3e0c2c3827c3595b5ec16cdd654185c14c4183060c10fcc19f5edcfb62e7d307e167e0c18d82d83aca3fb5ec1d0d4687043c6fbb4f71b1b685f,0x43435b879c7e71f46671326dbba33383435199c8cce465650d3e1a4d650d8a9c98686868686aca1ab286dc2b2ce0ce1f3364fc1e60d310b4c42ed2d2d0fc18d,0x2e3bfb5e9fdbb2ee7bb98e5f719d7a422f4842fb96f3a74e5ecd036706ce5ecd23636349ae8e7c9b7aedf3869f0d6f1c34986b76ed83f99ba7695c9936e5d9f7,0x635d378d9091ae93ce3f3b349ca1acd1da79d9a4e9093b349d1b3b349c7e71f9c8cce46674849c8cce9d1b1b1b3a74e46674e50d4e729dc97f3799d17741dc87,0x519e919e91997d217a4217f718ffdc6715fee37bfb8c5fc6705fee346fdc65efb8c1bf7197b199175d5fccebbbb0f213cceb3c84629e423aaf1be6751e35827,0x869359435ef726bd59587a1601e781e17f718ffde9a4fdebee342cc216d33829df7e9a4fdfb8dadd6cb42f483c2fadebefdeb5bade80e80e8f748ce36317e736,0x19d3bdd64ef7380e4e46672333919f6dbb93464993271dff6e23b86fe6f33c8ef13ce9d38bee13af01c5e0385f779dc076fde359478d7a5dcf7735ee15e8effb,0x219f4d7b5d9cfaeefe6f6f6bbdce073ccf6381c62deb1eb77a9db17f33d0ed3bb06f58f3bbcced0381c038f2b93f64eb23bfedf07ac27ec9fb27ec9fb9c7e71f,0x80198073ae1d95fb79db2817d7c04ed9676cb3834d1f9c609a4d1818269347e7007e74e9c1a6bd87ec0791c32f80bc1af005f0d351a1a69d170d7800d0c3405e,0x1d6e32f4b0d965f6c0740747ba795fa692d8beda37a749f199e7ea7745f6cdc3cbe8cbd2019f307e5f80f983f0e1df017c0067cc1f770da87611dfa77d9c0bebe,0x173ddce7f6dcb9327539ecf42c03cff3c2f1b1b1b1a16610b8d053faf8c5f46b1a5f8597f18f97f19b672fe37b2fe317f19791aeb75b2ccbd21103eb7a31f5ad,0xfbac27ec9d654e7b889eb09fb27ec9fb27ec349dc3538bded65885c349af7b0af42bd1b5f671b57c7ac79dde671b6e55ca77dc6d8d8d74de70dacebb38f386d,0xd3f3fa1ad97daf0e4e7b815e067b944e5ca811ee556406f1a4e46c04f1b1beeb237dc6dca8d7f5db576d1cf9387c9c805dff78d8d8d2fb46ebd7297ae517dfc7,0x4be19ff307e60e9fe86b6588de9fecb0bd9531b2d3fd9637650d0d7b650da7ebdc19a799f770cfafae7de873e983f0b3f1a7dd479c1b36ecd3ce3ee8b867dba7,0x1e8bed9957e9d57e9bb797d5d7a403387cd063f01c3e682dc34c42d310b8d0cff9a34fc6b0af1b013c7c7a62171b1a1b5eed73fb0fdc1af00b865f85af06bc98,0x38d0b3085b52f12037e8bf8d8cc9b97e34bf8dadd6cbbaf48448fadc6964e5f58d7097d7a5aca5f0d978dadd6f4074074bf38bd3d6ef53f4d25b6363324fd4e,0x3ade8c7d632f4b0d978dadd6f50b03a7e1c3e8f74f63b66d8c98ea7745f6ccb3f4eb3f4de3cbe9ebd202c2c01613785e363235c6f68d6165fc63e5fc65e2fa35,0x13bd9773bdd77f6deb93265b7ec385807a1470d1ae31f46b8d8cbc8d5305fc6f65fc62fe3070b3082dc36a9c15023f45fc6c64c17d305fc6d6eb65bd7a42257,0xadac6bb18f0f3adb093b56f5902bb48ec33c2af003b42eb6adaff3fb2dbf7143d6132dbf713393f64fd93f64fd93f677d63daefad7f73bde373bd6d5b5e07,0x25b6bded6589dc349af064fd93f64fd93f6fac37d67cef3efcb867eb1ee79c1b02ec03ce3ef23867d307e167d9873eec3fb6f9c9932dbf68bf384e15b6b2137,0xc28e1a62b216bc1b1eec7397e16d261f75e4c17c36c9c3384f9c27e0c70dac7ac819e343621d8778d859e0170e3e3d310b261d61327ec3f65b7ee297ac0d0ee1,0x1128cd58aac50d157850d157859acd624488ac5562a57a95e897afd3cef6df6fbeafedbf35128ce360c18d149dffdcd43384f9c3e6acac0cff996d0ce13eb69f,0x19d70ce7ede72ca1a1afa3ce9d58f83ce0d0d785e7332f39da76f9c27eb1bf0e3c3afedbf5935ac6f8cc66bc297c55e14be2c48906360c6fb8d83ee0fb9ac6fb,0x435655943565597daf2f4bfdc50f14bacb70fb0da5e1b12b8686868686fb0d891db37a5f4be2375943435656b5eb2227689c3436207])) (by decide +kernel))
  have e9:23 = n45d9.length:=by decide +kernel
  have f10:=S n45cfg (nx:=n45x9) q9 e9 rfl
  have q10:L n45T 10 n45d10:=(f10 n45d10 (U 512 56 [0x70dd1c382bccc26181bc5cf0d80bbb85c37f0d868361a0d89435870d86836e10d868361a0d868341a25df8977225df496e170df0977625dec357a0d86c4a1a,0x2eb71984c3098570cc1c383]) (by decide +kernel))
  exact AF n45B q10 (by decide +kernel)
def U0:=0x5a5a70f800fa70f8
theorem B0:baseOK U0 n45R [(0,2,3),(1,1,3),(2,0,4),(3,3,11),(4,1,17),(5,21,53)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0:LowN true n45R U0 11 :=
  Bq (show Ag true n45R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],false) from mkMap (m:=0xca8652) n45B n45L (by decide +kernel))

def raw:Nat:=11936103651921465095
def wit:Circuit:=⟨[⟨.and,[1,0]⟩,⟨.or,[6,4]⟩,⟨.and,[7,0]⟩,⟨.and,[5,4]⟩,⟨.not,[9]⟩,⟨.and,[7,3]⟩,⟨.and,[11,10]⟩,⟨.and,[9,2]⟩,⟨.and,[13,8]⟩,⟨.or,[8,2]⟩,⟨.not,[15]⟩,⟨.or,[14,12]⟩,⟨.or,[17,16]⟩],18⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,CI legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):13 ≤ t:=by
  by_contra! hlt
  exact BG (T:=raw) (Tp:=U0) (V:=13) (p0:=0) (p1:=3) (p2:=11) (p3:=59)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_128682__k13

theorem PEqualNP.Outside.V_meta_128682__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11936103651921465095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11936103651921465095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128682__k13.upper, PEqualNP.Outside.V_meta_128682__k13.lower⟩
