import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130708__k13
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
theorem Ah (i) (d:Bool) (a b:Sig):bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem Ce (d:Bool) (a b:Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [nrm,Ah,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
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
private lemma As {w:List Sig} {a:Sig} (h:AK w a) :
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
  rcases As ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases As hb with rfl | rfl | ⟨hbm,hbp⟩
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
      cases d <;> [simp only [ite_false,Bool.false_eq_true,Ah,bit_one,Bool.and_true]; simp only [ite_true,Ah,bit_zero,Bool.or_false]]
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
      rw [Ah]; exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [Ah]; exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l=>exact bit_neg _ _
private lemma Bq (gs:List Gate) (i) (w:List Sig)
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
theorem An {R} (a:Wire R) (xs):mass (a :: xs) = cost a + mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem Bv {R} (a:Wire R) (xs) (k:Bool):mass xs ≤ mass (kept k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem AZ {R} {a:Wire R} (h:Constant a):Constant (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a:Wire R):inv (inv a) = a:=by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a:Wire R):cost (inv a) = cost a:=by
  have:Constant (inv a) ↔ Constant a:=⟨fun h=>inv_inv' a ▸ AZ h,AZ⟩
  by_cases h:Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x=>h (this.mp x),ite_false]
theorem AY {R u} {bank:List (Wire R)} {a} (hu:u = true) (h:AB u bank a):AB u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (AZ h))
  · exact Or.inl h
theorem Bb {R} {a b:Wire R} (op) (h:Constant a) (g:Constant b):Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem Bd {R u} (op) {a b:Wire R} {bank}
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
theorem AP {R u} {bank v} (w:Wire R) (h:AB u bank v):AB u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem CK {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
    (ha:AB u bank a) (hb:AB u bank b) :
    ∃ q next,Reach u roots q next ∧ AB u next (combine op a b) ∧
      (∀ v,AB u bank v → AB u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
  classical
  by_cases c:Constant a ∨ Constant b
  · refine ⟨p,bank,hp,Bd op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:Constant a <;> by_cases cb:Constant b
    · simp only [cost,ca,cb,Bb op ca cb,ite_true]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca:¬Constant a:=fun h=>c (Or.inl h)
    have cb:¬Constant b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>AP _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem Bc {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:AB u bank a) (hb:AB u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ AB u bank x ∧ AB u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases AI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,AY hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,AY hu ha,hb,cost_inv a,rfl⟩
theorem CD {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:AB u bank a) (hb:AB u bank b) :
    ∃ q next,Reach u roots q next ∧ AB u next (comb d a b) ∧
      (∀ v,AB u bank v → AB u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=Bc hd ha hb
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
    rw [An] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [An,An]
    omega
def observe (a:Sig):Wire Row:=fun r=>bit r a
def table (f:Wire Row):Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem AT (f:Wire Row) (r:Row):bit r (table f) = f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem Af (v:Sig):table (observe v) = v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact AT (observe v) ⟨j,hj⟩
theorem Bi (f:Wire Row):observe (table f) = f:=by funext r; exact AT f r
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
  rw [← Af (neg (table f)),obs_neg,Bi]
theorem CH (d:Bool) (f g:Wire Row):table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [AT,Ah,AT,AT]; cases d <;> rfl
theorem Ac {u} {bank:List (Wire Row)} {a} (h:AB u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply Ae
    cases b
    · exact Or.inl (bit_ext fun i=>(AT _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(AT _ i).trans (bit_one i).symm)
  · have:=Ch a
    refine Or.inl ?_
    rw [← nrm_neg,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem BX {u} {roots:List (Wire Row)} {p bank}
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
def AM (a:Sig):Bool := !(bit 0 a)
theorem nrm_map {u} {w:List Sig} (h:w.all AM = true):w.map (nrm u) = w:=by
  have e:w.map (nrm u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw:=List.all_eq_true.mp h a ha; simp only [AM,Bool.not_eq_true'] at hw; exact hw)
  rw [e,List.map_id]
theorem CR {u} {roots:List Sig} {p bank T} (hp:proper T) (nT:AM T = true) (nR:roots.all AM = true)
    (h:Reach u (roots.map observe) p bank) (hit:AB u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots:=by
  have hm:=Ac hit
  rw [Af] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [AM,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=BX h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots:=by simp only [List.map_map,Function.comp_def,Af,List.map_id']
  rw [e,nrm_map nR] at hs
  exact hs
theorem AU {u T k S} (h:Live u T k S) {r s:Row}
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
  obtain ⟨v,hv,hd⟩:=AU h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem Ao {u T k S} (h:Live u T k S) (none:u = false) {r s:Row}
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
def AF (u:Bool) (T:Sig) (cap:Nat) (S:Finset Sig):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def BR (T:Sig) (roots:List Sig) (a:Sig):Prop :=
  ∃ r s:Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem Az {u roots T L} (hp:proper T) (nT:AM T = true) (nR:roots.all AM = true)
    (essential:∀ a ∈ roots,BR T roots a)
    (noRun:AF u T L roots.toFinset):Lower u roots T (L + 1):=by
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
theorem Aj (w p:Nat):tbMask w (Nat.pow 2 p) = w.testBit p:=by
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
  T < 2 ^ 64 ∧ AM (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all AM = true ∧
  (∀ a ∈ rootsW R,BR (W T) (rootsW R) a) ∧ proper (W T)
theorem Ag {T R E} (h:baseOK T R E = true):BaseP T R:=by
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
  · have:bit 0 (W T) = false:=(bit_W 0 T).trans h0; simp only [AM,this,Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(bit_W 0 _).trans (by have hp:=pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [AM,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh,bit_zero,bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh,bit_one,bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB:baseOK T R E = true) (h:AF u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1):=by
  have b:=Ag hB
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
      AF u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    AF u T cap ws.toFinset:=by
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
theorem Be (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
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
    rw [Be,List.toFinset_card_of_nodup nk]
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
  ∀ s ∈ Ws,AF u (W T) k (s.map W).toFinset
theorem CJ (u T k):LevelN u T k []:=fun _ h=>by cases h
theorem Ba {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1 ++ D2):=by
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
theorem AG {u R T E K W'} (hB:baseOK T R E = true) (hI:LevelN u T K W')
    (h:W'.contains (R.map xN) = true):LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def AD {R S:Type} (rows:S → R) (a:Wire R):Wire S:=fun r=>a (rows r)
theorem Bj {R S:Type} (rows:S → R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (AD rows) = kept k (AD rows a) (ws.map (AD rows)):=by cases k <;> rfl
theorem At {R S:Type} (rows:S → R) (d) (a b:Wire R) :
    AD rows (comb d a b) = comb d (AD rows a) (AD rows b):=by unfold comb; split_ifs <;> rfl
theorem Br {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
    Run u (AD rows goal) s (ws.map (AD rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,Bj,At] at ih ⊢; exact Run.two op hd ka kb ih
theorem BJ {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
    (nc:¬Constant (AD rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (AD rows)))
    (hl:∀ q bs,Reach u roots q bs → AB u bs (AD rows goal) → L ≤ q) :
    L + mass (ws.map (AD rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=BK nc (Br rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def Au (u:Bool) (R:List Nat) (T:Nat) (s:SliceD):Prop :=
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
    have e' := AY hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f:Row → Row} {roots bank p P} (o a b:Nat) (ho:opOK u o = true) (hr:Reach u roots p bank) (hP:PS u f bank P)
    (ha:AB u bank (RF f a)) (hb:AB u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ AB u next (RF f (nb o a b)) ∧ ∀ v,AB u bank v → AB u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn:RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,At]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=Bc (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>AP _ (hP v hv),?_,fun v hv=>AP _ hv⟩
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
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>AP _ (hP v hv)⟩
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
      have out:=AY hn.1 got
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
  | cons v l ih=>rw [List.map_cons,An]; exact Nat.add_le_add (cn_ok dom v) ih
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
    AF u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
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
    rw [kid_map,An] at bound
    have m1:=Bu dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=Bu dom kb b (rest.map (RF f))
    have m3:=sumc_ok dom rest
    have m4:=cn_ok dom (nb o a b)
    omega
def mkCut (u:Bool) (Z:List SliceD) (c:Nat × List (Nat × Nat × Nat)):CutV :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(mkPool u (initPool s.1 s.2.2.1) c.2).map (cutNorm u s.1))
theorem Bo {u d} {f:Row → Row} {bank P} (dom:∀ r,bit (f r) (W d) = true)
    (hP:PS u f bank P):PS u f bank (P.map (cutNorm u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cutNorm
  dsimp only
  cases hn:u && Nat.blt (Nat.xor d x) x
  · exact hP x hx
  · rw [Bool.cond_true,rf_xor dom]
    simp only [Bool.and_eq_true] at hn
    exact AY hn.1 (hP x hx)
theorem cutsGood {u R T} {Z:List SliceD} {C:List (Nat × List (Nat × Nat × Nat))} (hZ:∀ s ∈ Z,Au u R T s)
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
    by simpa only [mkCut] using Bo dom b2,lo⟩
def rename (f:Row → Row) (a:Sig):=table fun r=>bit (f r) a
theorem AO (f:Row → Row) (a:Sig) (r:Row):bit r (rename f a) = bit (f r) a:=AT _ _
theorem CS (f:Row → Row) (d:Nat) (a b:Sig):rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [AO,bit_bin]
theorem CT (f:Row → Row) (onto:Function.Surjective f):Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [AO,AO,hr] at he
  exact he
theorem BE (f:Row → Row):rename f zero = zero ∧ rename f one = one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (AO f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (AO f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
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
  apply bit_ext; intro r; rw [bit_W,AO,bit_W]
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
    rw [AO,AO,(BF ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem CO {u T k} (l:List Nat) (hT:symOK T l = true) (s:List Nat)
    (h:AF u (W T) k ((s.map (permN l)).map W).toFinset):AF u (W T) k (s.map W).toFinset:=by
  simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp:∀ (l:List Nat) (hl:∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:AF u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      AF u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs':AF u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset:=by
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
theorem Ak (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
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
  have hadd:=Ak (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem Ai {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem AW (a b i:Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=BS b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem BP {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem Bl {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem BQ {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← Bl hv]
  rw [AW,Nat.testBit_two_pow_sub_one]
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
    simp only [List.map_cons,packU,List.length_cons,Nat.succ_mul,Aj]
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
    simp only [List.map_cons,packU,tb_lor,Aj]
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
theorem Aq (w:Nat):∀ Q:List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=Aq w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,Aj]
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
    simp only [List.map_cons,packVraw,tb_lor,Aj]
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
    AF uB (W T) k (l.map W).toFinset:=by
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
  · obtain ⟨v,hv,hvp,hvq⟩:=Ao run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=AU run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W,bit_W,hpi.2,hqj.2]; decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W,bit_W]; exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def Am:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (Am fuel mid (xs.take mid)) (Am fuel (Nat.sub n mid) (xs.drop mid))
def toC16 (l:List α):Index α:=Am 16 l.length l
def get16:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>nth xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then get16 l i else get16 r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem Ar {tree:Index α} {i:Nat} {x:α} (h:get16 tree i = some x) :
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
theorem BW (xs:List α) (fuel n:Nat):Index.flatten (Am fuel n xs) = xs:=by
  induction fuel generalizing xs n with
  | zero=>rfl
  | succ fuel ih =>
    simp only [Am]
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
def Al (u:Bool) (T k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:Index CutV) (kwms:Index KwM) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs' => Al u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def Bk (T:Nat) (t:Tabs):Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p=>Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc:∀ c ∈ t.cuts,CutP u R T c) (h:Bk T t = true):TabsP u R T t:=by
  simp only [Bk,tbF_eq,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem CL {u R T t k next o rest a b ja jb i} {ct:Index CutV} {nx:Index (List Nat)} (ht:TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn:∀ s ∈ next,AF u (W T) k (s.map W).toFinset)
    (ho4:opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (_sub:∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx rest a b (nb o a b) ja jb i = true) :
    AF u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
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
        rw [← Be]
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
        exact hn s (hnx ▸ Ar hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:get16 ct i with
    | none=>rw [hg] at hi; exact Bool.noConfusion hi
    | some q=>rw [hg] at hi; exact CV (ht.1 q (hct ▸ Ar hg)) ho4 nk hi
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
theorem Bf (u:Bool) (P Q:List Nat):KMaskCov u P Q 0 [] :=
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
  have hvw:vw < 2 ^ (M * N):=BA N M (packVraw w (Q.map (Nat.pow 2))) (Aq w Q)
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
    rw [BB N M (packVraw w (Q.map (Nat.pow 2))) (Aq w Q) i j hi hj,BO w Q j hj]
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
  | [],_=>Bf u P Q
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
theorem Bg {u:Bool} {P Q:List Nat} {z kz:Nat}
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
theorem AN (rest:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset:=by
  ext v; cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem chkBr_ok {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {prefWs bsWs hs hs':List Nat} {extra:List Nat}
    (ht:TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,AF u (W T0) k (sx.map W).toFinset)
    (ho4:opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub:∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc:KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr:chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    AF u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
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
theorem Bm {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {kaM kbM kRest kz:Nat} {prefWs bsWs hs hs':List Nat}
    (ht:TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,AF u (W T0) k (sx.map W).toFinset)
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
    AF u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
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
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (AJ hkR hkz) (AN (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) hkb; rwa [List.append_assoc] at h) (AN (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) hka; rwa [List.append_assoc] at h) (AN (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) (AJ hka hkb); rwa [List.append_assoc] at h) (AN (prefWs ++ bsWs) a b z true true) h1
theorem CF {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a ua va kaM b ub vb kbM kRest o:Nat} {ja jb:Bool}
    {prefWs bsWs hs hs_out:List Nat}
    (ht:TabsP u R T t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,AF u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha:WInv u t.mts t.xts (a,ua,va,kaM)) (hb:WInv u t.mts t.xts (b,ub,vb,kbM))
    (hkR:KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ one)
    (hpk:pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    AF u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    Bm ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (AS ha) (AS hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
          have hkz:=Bg (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_land,tb_lor,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land,tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=AQ hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.cond_false] at hpk
          have hkz:=Bg (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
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
            have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@Ai ua ub _ ha.1) (@Ai va vb _ ha.2.1) (fun i j hi hj=>by
              rw [AW,AW,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=AQ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.cond_false] at hpk
            have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@Ai ub ua _ hb.1) (@Ai vb va _ hb.2.1) (fun i j hi hj=>by
              rw [AW,AW,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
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
    (hn:∀ sx ∈ next,AF u (W T) k (sx.map W).toFinset)
    (h:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs = some hs_out) :
    AF u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=Ag hB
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
    have hpairs:=goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (Bf u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair:∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1,u1,v1,k1) → WInv u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        AF u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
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
    (hn:∀ sx ∈ next,AF u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    Al u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold Al at hl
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
    (h:Al u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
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
  rw [← b_read,Bq _ _ _ (fun g hg=>(h g hg).1),sampled]; rfl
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
  have b:=Ag hB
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
  have nd:AH.Nodup:=(Ag hB).2.2.1
  have steps:=list_run run AH nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=BK (Aa (Ag hB).2.2.2.2.2) steps (AH.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem CY (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle:∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem AX (gs:List Gate) (hgs:∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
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
private lemma Bh {wa wb:List Bool} {va vb:Bool} (hlen:wa.length = wb.length)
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
private lemma Bn (gs:List Gate) :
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
        AX C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (Av p0 p1 h01) C.output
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
        AX pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (Av p0 p1 h01)
      have hpre12:∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        AX pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (Av p1 p2 h12)
      have hpre23:∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        AX pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (Av p2 p3 h23)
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
        have hstep23:=Bh l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply AX post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=Ad g hgop hpre01 hv1
        have hstep01:=Bh l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply AX post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum:=Bn C.gates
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
    (h:BM R T R' G d vs m fl = true):Au true R T (d,k,vs,fl):=by
  have bp:=Ag b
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
        exact AY rfl av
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
      have hh:=AY rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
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
def AV (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def C (stride len b n:Nat) (ws:List Nat):List (Nat × List (Nat × Nat × Nat)) :=
  ((U b n ws).take len).map fun w =>
    let s:=Nat.div w stride
    let a:=AV w
    let d:=AV (Nat.div w 256)
    (Nat.div s 8,match Nat.mod s 8 with
      | 0=>[]
      | 1=>[a]
      | 2=>[a,d]
      | 3=>[a,d,AV (Nat.div w 65536)]
      | _=>[a,d,AV (Nat.div w 65536),AV (Nat.div w 16777216)])
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let rest:=Nat.div w base
    let gates:=(hintWord 256 count rest).map AV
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
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=Ba hd he
def Ap:Index α → Index α
  | .nil => .nil
  | .node (.inl xs) _ _=>toC16 xs
  | .node (.inr n) l r=>Index.branch n (Ap l) (Ap r)
theorem BZ (xs:Index α) : (Ap xs).flatten = xs.flatten:=by
  induction xs with
  | nil=>rfl
  | node t l r hl hr =>
    cases t with
    | inl xs=>exact BW xs 16 xs.length
    | inr n=>simp only [Ap,Index.branch,Index.flatten,hl,hr]
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx:Index (List Nat)}
    (hc:DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp:L T k prev) (hn:nl = prev.length) (hx:Index.flatten nx = prev)
    (d:List (List Nat)) (hs:List Nat)
    (h:Al true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms (Ap nx) d hs = true) :
    L T (k + 1) d :=
  BI hs hc hp hn ((BZ nx).trans hx) h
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
def BY (tree:Code) (escape bits mask:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    bif Nat.ble w 1 then [] else
      let (v,rest):=readCode tree w
      bif Nat.beq v escape then Nat.land rest mask :: BY tree escape bits mask fuel (Nat.shiftRight rest bits)
      else v :: BY tree escape bits mask fuel rest
def Y (tree:Code) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (BY tree escape (Nat.log2 b) (Nat.sub b 1) 512)
def G (base:Nat) (pairs:Nat × PackedIx) (tokens:List Nat):List Nat :=
  tokens.flatMap fun h =>
    bif Nat.blt h base then [h]
    else match Bw pairs.2 (Nat.sub h base) with
      | some v=>[Nat.div v pairs.1,Nat.mod v pairs.1]
      | none=>[]
def BV (stop:Nat):List Nat → List Nat → List (List Nat)
  | [],_=>[]
  | x :: xs,acc =>
    if Nat.beq x stop then acc.reverse :: BV stop xs []
    else BV stop xs (x :: acc)
def MX (stop len b n:Nat) (ws:List Nat):Index (List Nat) :=
  toC16 (BV stop ((U b n ws).take len) [])
def GX (base:Nat) (macros:Index (List Nat)) (tokens:List Nat):List Nat :=
  tokens.flatMap fun h =>
    bif Nat.blt h base then [h] else (get16 macros (Nat.sub h base)).getD []
abbrev AA R T (ss:List SliceD) := ∀ s ∈ ss,Au true R T s
theorem zNil {R T}:AA R T []:=fun _ h=>by cases h
theorem zCons {R T s ss} (h:Au true R T s) (hs:AA R T ss) :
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
def Wd:PackedIx:=WX 233 18446744073709551616 32 [0xfa00f000aa000000f800f80088008800f000fa000000aa00f000f0f0f0f0f000f000f000f000f000f000f00000000000ee00ee00ee00ee00aa00aa00aa00aa000f000f00ff0000000f000f00aa00aa0000ffff0000ff000000ffff0000aaaa0000ffff000000000000fff00000fff00000ffaa0000ffaa0000ff000000ff000000fafa0000fafa0000f0f00000f0f00000eeee0000eeee0000aaaa0000aaaa00000f0f0000aaaa00000a0a0000aaaa000000ffffffff00000000ff000000aa000000ff00000000000000fa000000fa000000f0000000f000000000ffffff0000000000ffff000000000000ff00ff0000000000f0f0f0f000000000aaaaaaaa,0xf0f0f0fffffff000f0f0f0fffff00000f0f0f0fff00ff000f0f0f0faaaaaaaa0f0f0f0f0f0f0f000f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0f00ffffff000f0f0f000f0f0f000f0f000fffff00aa0f0f0000ffff00000f0f00000f0f00000f0a0f00ffaaff000f080f08ff88ff880f000f0aff00ffaa0f000f00ff00ff000f000f000f000f000c0c0c0ccccccccc0c0c0c0c0c0c0c0c0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a00ff00ff00ff000000ff00ff00aa00aa00ff00ff0000000000ff00f000ff00f000ff00f000ff000000ff000f00ff00aa00ff0000ffffff0000ff000000ff000000fa00fa00fa00fa,0xafaa0f00ffaaff00aaff00ffaaaa0000aaff0000aaff0000aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaa2a2aaaa2222aaaaa0a0aaaa0000aaaa2222aaaa2222aaaa00aaaaaa00aaaaaa0000aaaaaaaaaaaa0000aaaa0000aa00aa00aa00aa00a2a2a2a2a2a2a2a2a0a0a0a0a0a0a0a088aa88aa88aa88aa8888aaaa8888aaaa88888888aaaaaaaa88888888888888887777707077770000555555005555550044444444444444443333ffcc3333ffcc3333ff003333ff0033333333000000003333330033333300333300003333000033003300330033003232323232323232303030303030303022222222222222220fff0fff000000000f0f0ff00f0f0ff0,0xf0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0a0a0a0a0f0f0f0f030303030f0f0f0f000f000f0f0f0f0f00000f0f0f0f0f0f0000000f0f0f0f0f000000000f0f0f000ffffff00f0f0f000f0f0f000f0f00000ffff0000f0f00000f0f00000f000ff00f000ff00f000ff000000ff00f000f000ff00ff00f000f000f0f0f0f0f000f000f000f000f000f00000000000eeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaddddddddccccccccddddddccddddddccddddccccddddccccddccddccddccddccccccffffccccccccccccffccccccffcccccceeeecccceeeeccccccffccccccccccccccccccccccccc8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0b0b0b0b0b0b0b0b0,0xff00ff00ffffff00ff00ff00ffaaffaaff00ff00ff00ff00ff00ff000000ff00ff00ff0000000000ff000000ff000000fcfcfcfcccccccccfcfcf4f4cccc4444fcfcf0f0cccc0000fcfc5454cccc4444fafafafafafafafafafafa00fafafa00fafaf0f0aaaa0000faaaf000faaaf000f8f8f8f888888888f500f500f500f500f3f3f3f300000000f2f2f2f2f2f2f2f2f0fff0ff00ff0000f0fff0ff00aa00aaf0fff0ff00000000f0fff0f000ff0000f0faf0fa00aa00aaf0f0ffff00000000f0f0fafa0000aaaaf0f0f0ff00000000f0f0f0f0fffffff0f0f0f0f0fffff0f0f0f0f0f0fff0fff0f0f0f0f0fafafafaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f000,0xffff000000000000fffafff0ffaaff00fff0fff0fff0fff0fff0fff0ff00ff00fff0ff00ffffff00fff0ff00fff0ff00ffccffccffccffccffaaffaaffaaffaaffaaffa0ffaaff00ffaaff00ffaaff00ffaaff00aaaa0000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff33ff33ff00ff00ff33ff00ff33ff00ff33f030ff330000ff30ff30ff30ff30ff22ff22ff22ff22ff0fff0fffffff00ff0fff0fffaaffaaff0fff0fff00ff00ff0fff0f00000000ff0fff00ffffff00ff0fff00ff0fff00ff0aff0affaaffaaff0aff0aff0aff0aff00ffffff00ff00ff00fff0ff00fff0ff00ffaaff00ffaaff00ff0fff00ffaaff00ff0faa00aaaaff00ff0aff00ffaa,0xffffffff0a0a0a0affffffff00ff0000ffffffff00000000fffffff0fffffff0fffffff0ffffff00ffffffaaffffffaaffffff0fffffff00ffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff00aaaaaa00ffffff0000000000fffff0f0fffff0f0fffff0f0ffff0000fffff000ffffff00fffff000fffff000ffffaaaaffffaaaaffff3333ffff0000ffff3300ffff3300ffff3030ffff3030ffff0f0fffffff00ffff0f0fffffaaaaffff0f0fffff0000ffff0f00ffffff00ffff0f00ffff0f00ffff00ffffff00aaffff00ffffff0000ffff00ffaaaa00aaffff00f0ffff00f0ffff00eeffff00eeffff0000ffffff00ffff0000ffff0000,0xffffffffffffff00ffffffffffff0000ffffffffff00ff00fffffffff0f0f0f0ffffffffccccccccffffffffaaaaaaaaffffffff0f0f0f00ffffffff0f0f0000ffffffff0f000f00]
def n0T:=0x3e3e3e3e3e3e3e3e
def n0R:List Nat:=[0,1,2]
def n0E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n0B:Bp n0T n0R n0E:=by decide +kernel
def n0Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok:AA n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t:Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp:TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg:Cf n0R n0T n0E n0t 0 5 3 n0X:=AE n0B n0tp (AC _ _) (by decide +kernel)
def n0w:Code:=K 15 0x7914 256 512 [0x8e6d5c296381f9e9]
def n0d1:=F Wd 233 ((U 256 64 [0x8e63]).take 2)
def n0x1:=(B n0d1)
def n0d2:=F Wd 233 (Y n0w 249 256 [0xce893])
def n0x2:=(B n0d2)
def n0d3:=F Wd 233 ((U 256 64 [0x81635c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L:Lo n0R n0T 4:=by
  have f1:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 0) rfl rfl
  have q1:L n0T 1 n0d1:=(f1 n0d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n0d1.length:=by decide +kernel
  have f2:=S n0cfg (nx:=n0x1) q1 e1 rfl
  have q2:L n0T 2 n0d2:=(f2 n0d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = n0d2.length:=by decide +kernel
  have f3:=S n0cfg (nx:=n0x2) q2 e2 rfl
  have q3:L n0T 3 n0d3:=(f3 n0d3 (U 4 256 [0x39]) (by decide +kernel))
  exact AG n0B q3 (by decide +kernel)
def n1T:=0x9898989898989898
def n1R:List Nat:=[0,1,2]
def n1E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n1B:Bp n1T n1R n1E:=by decide +kernel
def n1Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok:AA n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp:TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg:Cf n1R n1T n1E n1t 0 3 5 n1X:=AE n1B n1tp (AC _ _) (by decide +kernel)
def n1w:Code:=K 15 0x7914 256 512 [0x958144435c63f9e9]
def n1d1:=F Wd 233 ((U 128 73 [0x2e44]).take 2)
def n1x1:=(B n1d1)
def n1d2:=F Wd 233 (Y n1w 249 256 [0xfc893])
def n1x2:=(B n1d2)
def n1d3:=F Wd 233 ((U 256 64 [0x81635c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L:Lo n1R n1T 4:=by
  have f1:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 0) rfl rfl
  have q1:L n1T 1 n1d1:=(f1 n1d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n1d1.length:=by decide +kernel
  have f2:=S n1cfg (nx:=n1x1) q1 e1 rfl
  have q2:L n1T 2 n1d2:=(f2 n1d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2:2 = n1d2.length:=by decide +kernel
  have f3:=S n1cfg (nx:=n1x2) q2 e2 rfl
  have q3:L n1T 3 n1d3:=(f3 n1d3 (U 4 256 [0x39]) (by decide +kernel))
  exact AG n1B q3 (by decide +kernel)
def n2T:=0x8898889888988898
def n2R:List Nat:=[0,1,2,3]
def n2E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n2B:Bp n2T n2R n2E:=by decide +kernel
def n2z0:List SliceD:=[(0xff,4,[0,1,2],false)]
def n2Z:List SliceD:=n2z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok:AA n2R n2T n2Z :=
  (show AA n2R n2T n2z0 from zCons (mkMap (m:=0x642) n1B n1L (by decide +kernel)) (zNil))
def n2C:=(BC (JC 16 5 0x4714514314110))
def n2X:=cutIndex n2Z n2C
def n2t:Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[3,4,7,11,15],[0,1,2,5,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp:TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg:Cf n2R n2T n2E n2t 5 5 11 n2X:=AE n2B n2tp (AC _ _) (by decide +kernel)
def n2w:Code:=K 9 0x1c4 256 512 [0x635cf99d81]
def n2d4:=F Wd 233 (Y n2w 249 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L:Lo n2R n2T 5:=by
  have f4:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 3) rfl rfl
  have q4:L n2T 4 n2d4:=(f4 n2d4 (U 8 170 [0x23011]) (by decide +kernel))
  exact AG n2B q4 (by decide +kernel)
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
def n3d2:=F Wd 233 ((U 256 64 [0x81635c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L:Lo n3R n3T 3:=by
  have f2:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 1) rfl rfl
  have q2:L n3T 2 n3d2:=(f2 n3d2 (U 2 512 []) (by decide +kernel))
  exact AG n3B q2 (by decide +kernel)
def n4T:=0x2e002e002e002e
def n4R:List Nat:=[0,1,2,3]
def n4E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n4B:Bp n4T n4R n4E:=by decide +kernel
def n4Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok:AA n4R n4T n4Z :=
  zNil
def n4C:=(BC [])
def n4X:=cutIndex n4Z n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp:TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg:Cf n4R n4T n4E n4t 0 4 12 n4X:=AE n4B n4tp (AC _ _) (by decide +kernel)
def n4w:Code:=K 9 0x1c4 256 512 [0x635cf99d81]
def n4d3:=F Wd 233 (Y n4w 249 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L:Lo n4R n4T 4:=by
  have f3:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 2) rfl rfl
  have q3:L n4T 3 n4d3:=(f3 n4d3 (U 2 512 []) (by decide +kernel))
  exact AG n4B q3 (by decide +kernel)
def n5T:=0x8282828282828282
def n5R:List Nat:=[0,1,2]
def n5E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5)]
theorem n5B:Bp n5T n5R n5E:=by decide +kernel
def n5Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok:AA n5R n5T n5Z :=
  zNil
def n5C:=(BC [])
def n5X:=cutIndex n5Z n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg:Cf n5R n5T n5E n5t 0 2 6 n5X:=AE n5B n5tp (AC _ _) (by decide +kernel)
def n5w:Code:=K 13 0x1c94 256 512 [0x81634e295cf9e9]
def n5d1:=F Wd 233 ((U 128 73 [0x2729]).take 2)
def n5x1:=(B n5d1)
def n5d2:=F Wd 233 (Y n5w 249 256 [0xfa871])
def n5x2:=(B n5d2)
def n5d3:=F Wd 233 ((U 256 64 [0x81635c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 4:=by
  have f1:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 0) rfl rfl
  have q1:L n5T 1 n5d1:=(f1 n5d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n5d1.length:=by decide +kernel
  have f2:=S n5cfg (nx:=n5x1) q1 e1 rfl
  have q2:L n5T 2 n5d2:=(f2 n5d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2:2 = n5d2.length:=by decide +kernel
  have f3:=S n5cfg (nx:=n5x2) q2 e2 rfl
  have q3:L n5T 3 n5d3:=(f3 n5d3 (U 4 256 [0x39]) (by decide +kernel))
  exact AG n5B q3 (by decide +kernel)
def n6T:=0x8082808280828082
def n6R:List Nat:=[0,1,2,3]
def n6E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
theorem n6B:Bp n6T n6R n6E:=by decide +kernel
def n6z0:List SliceD:=[(0xaaaa,4,[3,1,2],true)]
def n6Z:List SliceD:=n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok:AA n6R n6T n6Z :=
  (show AA n6R n6T n6z0 from zCons (mkMap (m:=0x2641) n0B n0L (by decide +kernel)) (zNil))
def n6C:=(BC (JC 16 5 0x4214112212110))
def n6X:=cutIndex n6Z n6C
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,7,15],[0,2,3,4,5,6,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg:Cf n6R n6T n6E n6t 5 3 13 n6X:=AE n6B n6tp (AC _ _) (by decide +kernel)
def n6w:Code:=K 9 0x1c4 256 512 [0x635cf99d81]
def n6d4:=F Wd 233 (Y n6w 249 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 5:=by
  have f4:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 3) rfl rfl
  have q4:L n6T 4 n6d4:=(f4 n6d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact AG n6B q4 (by decide +kernel)
def n7T:=0x6a6a6a6a6a6a6a6a
def n7R:List Nat:=[0,1,2]
def n7E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem n7B:Bp n7T n7R n7E:=by decide +kernel
def n7Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok:AA n7R n7T n7Z :=
  zNil
def n7C:=(BC [])
def n7X:=cutIndex n7Z n7C
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp:TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg:Cf n7R n7T n7E n7t 0 4 4 n7X:=AE n7B n7tp (AC _ _) (by decide +kernel)
def n7w:Code:=K 15 0x7918 256 512 [0xebe9812b5c61f963]
def n7d1:=F Wd 233 ((U 128 73 [0x30dc]).take 2)
def n7x1:=(B n7d1)
def n7d2:=F Wd 233 (Y n7w 249 256 [0x9f9713])
def n7x2:=(B n7d2)
def n7d3:=F Wd 233 ((U 256 64 [0x81635c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L:Lo n7R n7T 4:=by
  have f1:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 0) rfl rfl
  have q1:L n7T 1 n7d1:=(f1 n7d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n7d1.length:=by decide +kernel
  have f2:=S n7cfg (nx:=n7x1) q1 e1 rfl
  have q2:L n7T 2 n7d2:=(f2 n7d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = n7d2.length:=by decide +kernel
  have f3:=S n7cfg (nx:=n7x2) q2 e2 rfl
  have q3:L n7T 3 n7d3:=(f3 n7d3 (U 8 170 [0x306a]) (by decide +kernel))
  exact AG n7B q3 (by decide +kernel)
def n8T:=0x3eee3eee3eee3eee
def n8R:List Nat:=[0,1,2,3]
def n8E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem n8B:Bp n8T n8R n8E:=by decide +kernel
def n8z0:List SliceD:=[(0xf0f0,4,[0,1,3],false)]
def n8Z:List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok:AA n8R n8T n8Z :=
  (show AA n8R n8T n8z0 from zCons (mkMap (m:=0x6142) n0B n0L (by decide +kernel)) (zNil))
def n8C:=(BC (JC 16 3 0x2212110))
def n8X:=cutIndex n8Z n8C
def n8t:Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp:TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg:Cf n8R n8T n8E n8t 3 11 5 n8X:=AE n8B n8tp (AC _ _) (by decide +kernel)
def n8w:Code:=K 9 0x1c4 256 512 [0x635cf99d81]
def n8d4:=F Wd 233 (Y n8w 249 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 5:=by
  have f4:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 3) rfl rfl
  have q4:L n8T 4 n8d4:=(f4 n8d4 (U 4 256 [0x9]) (by decide +kernel))
  exact AG n8B q4 (by decide +kernel)
def n9T:=0x8782878287828782
def n9R:List Nat:=[0,1,2,3]
def n9E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem n9B:Bp n9T n9R n9E:=by decide +kernel
def n9z0:List SliceD:=[(0xcccc,4,[0,2,3],false),(0xf0f,3,[3,0,1],false),(0xff,4,[0,1,2],false),(0xff00,4,[2,0,1],true)]
def n9Z:List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:AA n9R n9T n9Z :=
  (show AA n9R n9T n9z0 from zCons (mkMap (m:=0x6412) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x642) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x1264) n7B n7L (by decide +kernel)) (zNil)))))
def n9C:=(BC (JC 32 8 0x428c3040852208a26500))
def n9X:=cutIndex n9Z n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[[]],[1,7,8,9,10,15],[0,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg:Cf n9R n9T n9E n9t 8 6 10 n9X:=AE n9B n9tp (AC _ _) (by decide +kernel)
def n9w:Code:=K 19 0x75298 256 512 [0x814ef9625c9529e9639d]
def n9h:Code:=K 17 0x1f424 16 1024 [0x374682105]
def n9d3:=F Wd 233 (Y n9w 249 256 [0x271dc4fbc7b1])
def n9x3:=(B n9d3)
def n9d4:=F Wd 233 (Y n9w 249 256 [0x127ab8f6f1d51])
def n9x4:=(B n9d4)
def n9d5:=F Wd 233 (Y n9w 249 256 [0x9d5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 6:=by
  have f3:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 2) rfl rfl
  have q3:L n9T 3 n9d3:=(f3 n9d3 (U 8 170 [0xa2]) (by decide +kernel))
  have e3:3 = n9d3.length:=by decide +kernel
  have f4:=S n9cfg (nx:=n9x3) q3 e3 rfl
  have q4:L n9T 4 n9d4:=(f4 n9d4 (U 16 128 [0x650a932322228932007865]) (by decide +kernel))
  have e4:3 = n9d4.length:=by decide +kernel
  have f5:=S n9cfg (nx:=n9x4) q4 e4 rfl
  have q5:L n9T 5 n9d5:=(f5 n9d5 (Y n9h 8 16 [0x2e1035468b80061d33552e]) (by decide +kernel))
  exact AG n9B q5 (by decide +kernel)
def n10T:=0xacacacacacacacac
def n10R:List Nat:=[0,1,2]
def n10E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n10B:Bp n10T n10R n10E:=by decide +kernel
def n10Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok:AA n10R n10T n10Z :=
  zNil
def n10C:=(BC [])
def n10X:=cutIndex n10Z n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp:TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg:Cf n10R n10T n10E n10t 0 4 4 n10X:=AE n10B n10tp (AC _ _) (by decide +kernel)
def n10d2:=F Wd 233 ((U 256 64 [0x81635c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L:Lo n10R n10T 3:=by
  have f2:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 1) rfl rfl
  have q2:L n10T 2 n10d2:=(f2 n10d2 (U 2 512 []) (by decide +kernel))
  exact AG n10B q2 (by decide +kernel)
def n11T:=0x1a1a1a1a1a1a1a1a
def n11R:List Nat:=[0,1,2]
def n11E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n11B:Bp n11T n11R n11E:=by decide +kernel
def n11Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:AA n11R n11T n11Z :=
  zNil
def n11C:=(BC [])
def n11X:=cutIndex n11Z n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 0 3 5 n11X:=AE n11B n11tp (AC _ _) (by decide +kernel)
def n11w:Code:=K 23 0x7c9868 256 512 [0x6c6361604b43f981e9ea6d5c]
def n11d1:=F Wd 233 ((U 256 64 [0x816ce9605c]).take 5)
def n11x1:=(B n11d1)
def n11d2:=F Wd 233 (Y n11w 249 256 [0xa54dcc9bc8b])
def n11x2:=(B n11d2)
def n11d3:=F Wd 233 ((U 256 64 [0x81635c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 4:=by
  have f1:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 0) rfl rfl
  have q1:L n11T 1 n11d1:=(f1 n11d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n11d1.length:=by decide +kernel
  have f2:=S n11cfg (nx:=n11x1) q1 e1 rfl
  have q2:L n11T 2 n11d2:=(f2 n11d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = n11d2.length:=by decide +kernel
  have f3:=S n11cfg (nx:=n11x2) q2 e2 rfl
  have q3:L n11T 3 n11d3:=(f3 n11d3 (U 4 256 [0x27]) (by decide +kernel))
  exact AG n11B q3 (by decide +kernel)
def n12T:=0x7f207f207f207f2
def n12R:List Nat:=[0,1,2,3]
def n12E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n12B:Bp n12T n12R n12E:=by decide +kernel
def n12z0:List SliceD:=[(0xaaaa,3,[3,1,2],true),(0x3333,4,[0,2,3],false),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false)]
def n12Z:List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok:AA n12R n12T n12Z :=
  (show AA n12R n12T n12z0 from zCons (mkMap (m:=0x2641) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6214) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n3B n3L (by decide +kernel)) (zNil)))))
def n12C:=(BC (JC 32 10 0x10928912389125a88e4d244a82300))
def n12X:=cutIndex n12Z n12C
def n12t:Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp:TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg:Cf n12R n12T n12E n12t 10 8 8 n12X:=AE n12B n12tp (AC _ _) (by decide +kernel)
def n12w:Code:=K 31 0x77262c98 256 512 [0x63eabd95542d18ec9da69029f95ce981]
def n12h:Code:=K 21 0x1ce4a4 16 1024 [0x2176543980a]
def n12d3:=F Wd 233 (Y n12w 249 256 [0xe4693e591a4f1])
def n12x3:=(B n12d3)
def n12d4:=F Wd 233 (Y n12w 249 256 [0xdace9ba7ca9f16a9f66a9fba7d154f93])
def n12x4:=(B n12d4)
def n12d5:=F Wd 233 ((U 256 64 [0x9d81635c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L:Lo n12R n12T 6:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3:L n12T 3 n12d3:=(f3 n12d3 (U 8 170 [0x965]) (by decide +kernel))
  have e3:4 = n12d3.length:=by decide +kernel
  have f4:=S n12cfg (nx:=n12x3) q3 e3 rfl
  have q4:L n12T 4 n12d4:=(f4 n12d4 (U 16 128 [0x10011811ab0076076cd329]) (by decide +kernel))
  have e4:7 = n12d4.length:=by decide +kernel
  have f5:=S n12cfg (nx:=n12x4) q4 e4 rfl
  have q5:L n12T 5 n12d5:=(f5 n12d5 (Y n12h 10 32 [0x5a378fffdff3dca27130590274fbf]) (by decide +kernel))
  exact AG n12B q5 (by decide +kernel)
def n13T:=0xacccacccacccaccc
def n13R:List Nat:=[0,1,2,3]
def n13E:List (Nat × Nat × Nat):=[(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem n13B:Bp n13T n13R n13E:=by decide +kernel
def n13z0:List SliceD:=[(0xf0f0,3,[0,1,3],false)]
def n13Z:List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok:AA n13R n13T n13Z :=
  (show AA n13R n13T n13z0 from zCons (mkMap (m:=0x6142) n10B n10L (by decide +kernel)) (zNil))
def n13C:=(BC (JC 16 1 0x0))
def n13X:=cutIndex n13Z n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 1 8 8 n13X:=AE n13B n13tp (AC _ _) (by decide +kernel)
def n13d3:=F Wd 233 ((U 256 64 [0x9d81635c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 4:=by
  have f3:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 2) rfl rfl
  have q3:L n13T 3 n13d3:=(f3 n13d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AG n13B q3 (by decide +kernel)
def n14T:=0x788078807880788
def n14R:List Nat:=[0,1,2,3]
def n14E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n14B:Bp n14T n14R n14E:=by decide +kernel
def n14z0:List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n14Z:List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok:AA n14R n14T n14Z :=
  (show AA n14R n14T n14z0 from zCons (mkMap (m:=0x6421) n11B n11L (by decide +kernel)) (zNil))
def n14C:=(BC (JC 16 3 0x4714410))
def n14X:=cutIndex n14Z n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp:TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg:Cf n14R n14T n14E n14t 3 5 11 n14X:=AE n14B n14tp (AC _ _) (by decide +kernel)
def n14d4:=F Wd 233 ((U 256 64 [0x9d81635c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L:Lo n14R n14T 5:=by
  have f4:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 3) rfl rfl
  have q4:L n14T 4 n14d4:=(f4 n14d4 (U 4 256 [0x2400]) (by decide +kernel))
  exact AG n14B q4 (by decide +kernel)
def n15T:=0x8e8e8e8e8e8e8e8e
def n15R:List Nat:=[0,1,2]
def n15E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n15B:Bp n15T n15R n15E:=by decide +kernel
def n15Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok:AA n15R n15T n15Z :=
  zNil
def n15C:=(BC [])
def n15X:=cutIndex n15Z n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp:TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg:Cf n15R n15T n15E n15t 0 4 4 n15X:=AE n15B n15tp (AC _ _) (by decide +kernel)
def n15d3:=F Wd 233 ((U 256 64 [0x81635c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L:Lo n15R n15T 4:=by
  have f3:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 2) rfl rfl
  have q3:L n15T 3 n15d3:=(f3 n15d3 (U 2 512 []) (by decide +kernel))
  exact AG n15B q3 (by decide +kernel)
def n16T:=0x808e808e808e808e
def n16R:List Nat:=[0,1,2,3]
def n16E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n16B:Bp n16T n16R n16E:=by decide +kernel
def n16z0:List SliceD:=[(0xaaaa,3,[3,2,1],true),(0xcccc,3,[3,2,0],true),(0xff,4,[0,1,2],false)]
def n16Z:List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok:AA n16R n16T n16Z :=
  (show AA n16R n16T n16z0 from zCons (mkMap (m:=0x2461) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2416) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x642) n15B n15L (by decide +kernel)) (zNil))))
def n16C:=(BC (JC 32 3 0x2010))
def n16X:=cutIndex n16Z n16C
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[[],[0]],[1,2,3,7,15],[0,4,5,6,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp:TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg:Cf n16R n16T n16E n16t 3 5 11 n16X:=AE n16B n16tp (AC _ _) (by decide +kernel)
def n16w:Code:=K 23 0x7c2790 256 512 [0x5352bd5c81e929f9b44e9d63]
def n16d2:=F Wd 233 ((U 256 64 [0xbd6353]).take 3)
def n16x2:=(B n16d2)
def n16d3:=F Wd 233 (Y n16w 249 256 [0xda8caa7cb8de5c7e])
def n16x3:=(B n16d3)
def n16d4:=F Wd 233 (Y n16w 249 256 [0x2f46551bcaa331547e])
def n16x4:=(B n16d4)
def n16d5:=F Wd 233 ((U 256 64 [0x9d81635c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L:Lo n16R n16T 6:=by
  have f2:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 1) rfl rfl
  have q2:L n16T 2 n16d2:=(f2 n16d2 (U 2 512 []) (by decide +kernel))
  have e2:1 = n16d2.length:=by decide +kernel
  have f3:=S n16cfg (nx:=n16x2) q2 e2 rfl
  have q3:L n16T 3 n16d3:=(f3 n16d3 (U 8 170 [0x1c]) (by decide +kernel))
  have e3:4 = n16d3.length:=by decide +kernel
  have f4:=S n16cfg (nx:=n16x3) q3 e3 rfl
  have q4:L n16T 4 n16d4:=(f4 n16d4 (U 16 128 [0x78344061392]) (by decide +kernel))
  have e4:4 = n16d4.length:=by decide +kernel
  have f5:=S n16cfg (nx:=n16x4) q4 e4 rfl
  have q5:L n16T 5 n16d5:=(f5 n16d5 (U 16 128 [0x60020202729101013151214]) (by decide +kernel))
  exact AG n16B q5 (by decide +kernel)
def n17T:=0x2eee2eee2eee2eee
def n17R:List Nat:=[0,1,2,3]
def n17E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem n17B:Bp n17T n17R n17E:=by decide +kernel
def n17z0:List SliceD:=[(0xf0f0,3,[0,1,3],false)]
def n17Z:List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:AA n17R n17T n17Z :=
  (show AA n17R n17T n17z0 from zCons (mkMap (m:=0x6142) n3B n3L (by decide +kernel)) (zNil))
def n17C:=(BC (JC 16 1 0x0))
def n17X:=cutIndex n17Z n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 1 10 6 n17X:=AE n17B n17tp (AC _ _) (by decide +kernel)
def n17d3:=F Wd 233 ((U 256 64 [0x9d81635c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 4:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3:L n17T 3 n17d3:=(f3 n17d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AG n17B q3 (by decide +kernel)
def n18T:=0x88fe88fe88fe88fe
def n18R:List Nat:=[0,1,2,3]
def n18E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n18B:Bp n18T n18R n18E:=by decide +kernel
def n18z0:List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n18Z:List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok:AA n18R n18T n18Z :=
  (show AA n18R n18T n18z0 from zCons (mkMap (m:=0x6042) n15B n15L (by decide +kernel)) (zNil))
def n18C:=(BC (JC 16 1 0x0))
def n18X:=cutIndex n18Z n18C
def n18t:Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,2,3,4,5,6,7,11,15],[0,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp:TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg:Cf n18R n18T n18E n18t 1 9 7 n18X:=AE n18B n18tp (AC _ _) (by decide +kernel)
def n18d4:=F Wd 233 ((U 256 64 [0x9d81635c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L:Lo n18R n18T 5:=by
  have f4:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 3) rfl rfl
  have q4:L n18T 4 n18d4:=(f4 n18d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AG n18B q4 (by decide +kernel)
def n19T:=0x80808f8e80808f8e
def n19R:List Nat:=[0,1,2,3,4]
def n19E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,1,17)]
theorem n19B:Bp n19T n19R n19E:=by decide +kernel
def n19z0:List SliceD:=[(0xaa00aa,3,[4,2,1],true),(0xcc00cc,3,[4,2,0],true),(0xff00ff,6,[0,1,2,4],false),(0xff00ff00,4,[4,2,0,1],true),(0xffff,5,[0,1,3,2],false)]
def n19Z:List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok:AA n19R n19T n19Z :=
  (show AA n19R n19T n19z0 from zCons (mkMap (m:=0x20461) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x20416) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x21486) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x6842) n18B n18L (by decide +kernel)) (zNil))))))
def n19C:=(BC (JC 64 11 0x1a514645111410914044820460018))
def n19X:=cutIndex n19Z n19C
def n19t:Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,2,3,7,8,9,10,11,15,23,31],[0,4,5,6,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp:TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg:Cf n19R n19T n19E n19t 11 11 21 n19X:=AE n19B n19tp (AC _ _) (by decide +kernel)
def n19w:Code:=K 11 0x724 256 512 [0x9d81635cf9c0]
def n19h:Code:=K 23 0x772618 16 1024 [0xa98653b1742]
def n19d6:=F Wd 233 (Y n19w 249 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L:Lo n19R n19T 7:=by
  have f6:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 5) rfl rfl
  have q6:L n19T 6 n19d6:=(f6 n19d6 (Y n19h 11 16 [0xf13a07619fba8467eea6d56899fba96e6a53]) (by decide +kernel))
  exact AG n19B q6 (by decide +kernel)
def n20T:=0x8e008e008e008e
def n20R:List Nat:=[0,1,2,3]
def n20E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n20B:Bp n20T n20R n20E:=by decide +kernel
def n20z0:List SliceD:=[(0xff,4,[0,1,2],false)]
def n20Z:List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok:AA n20R n20T n20Z :=
  (show AA n20R n20T n20z0 from zCons (mkMap (m:=0x642) n15B n15L (by decide +kernel)) (zNil))
def n20C:=(BC (JC 16 1 0x0))
def n20X:=cutIndex n20Z n20C
def n20t:Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[1,2,3,7],[0,4,5,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp:TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg:Cf n20R n20T n20E n20t 1 4 12 n20X:=AE n20B n20tp (AC _ _) (by decide +kernel)
def n20d4:=F Wd 233 ((U 256 64 [0x9d81635c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L:Lo n20R n20T 5:=by
  have f4:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 3) rfl rfl
  have q4:L n20T 4 n20d4:=(f4 n20d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AG n20B q4 (by decide +kernel)
def n21T:=0x9998999899989998
def n21R:List Nat:=[0,1,2,3]
def n21E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n21B:Bp n21T n21R n21E:=by decide +kernel
def n21z0:List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n21Z:List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok:AA n21R n21T n21Z :=
  (show AA n21R n21T n21z0 from zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zNil))
def n21C:=(BC (JC 16 5 0x4714514314110))
def n21X:=cutIndex n21Z n21C
def n21t:Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[3,4,7,8,11,12,15],[0,1,2,5,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp:TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg:Cf n21R n21T n21E n21t 5 7 9 n21X:=AE n21B n21tp (AC _ _) (by decide +kernel)
def n21d4:=F Wd 233 ((U 256 64 [0x9d81635c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L:Lo n21R n21T 5:=by
  have f4:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 3) rfl rfl
  have q4:L n21T 4 n21d4:=(f4 n21d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact AG n21B q4 (by decide +kernel)
def n22T:=0xaac0aac0aac0aac0
def n22R:List Nat:=[0,1,2,3]
def n22E:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem n22B:Bp n22T n22R n22E:=by decide +kernel
def n22z0:List SliceD:=[(0xcccc,3,[0,2,3],false)]
def n22Z:List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok:AA n22R n22T n22Z :=
  (show AA n22R n22T n22z0 from zCons (mkMap (m:=0x6412) n10B n10L (by decide +kernel)) (zNil))
def n22C:=(BC (JC 16 1 0x0))
def n22X:=cutIndex n22Z n22C
def n22t:Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp:TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg:Cf n22R n22T n22E n22t 1 6 10 n22X:=AE n22B n22tp (AC _ _) (by decide +kernel)
def n22d3:=F Wd 233 ((U 256 64 [0x9d81635c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L:Lo n22R n22T 4:=by
  have f3:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 2) rfl rfl
  have q3:L n22T 3 n22d3:=(f3 n22d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AG n22B q3 (by decide +kernel)
def n23T:=0xefe0efe0efe0efe
def n23R:List Nat:=[0,1,2,3]
def n23E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n23B:Bp n23T n23R n23E:=by decide +kernel
def n23z0:List SliceD:=[(0x5555,3,[1,2,3],false)]
def n23Z:List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok:AA n23R n23T n23Z :=
  (show AA n23R n23T n23z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zNil))
def n23C:=(BC (JC 16 1 0x0))
def n23X:=cutIndex n23Z n23C
def n23t:Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp:TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg:Cf n23R n23T n23E n23t 1 10 6 n23X:=AE n23B n23tp (AC _ _) (by decide +kernel)
def n23d3:=F Wd 233 ((U 256 64 [0x9d81635c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L:Lo n23R n23T 4:=by
  have f3:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 2) rfl rfl
  have q3:L n23T 3 n23d3:=(f3 n23d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AG n23B q3 (by decide +kernel)
def n24T:=0x8e8f8e008e8f8e
def n24R:List Nat:=[0,1,2,3,4]
def n24E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
theorem n24B:Bp n24T n24R n24E:=by decide +kernel
def n24z0:List SliceD:=[(0x55555555,4,[1,3,4,2],false),(0x33333333,4,[0,3,4,2],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff,4,[0,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
def n24Z:List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok:AA n24R n24T n24Z :=
  (show AA n24R n24T n24z0 from zCons (mkMap (m:=0x64820) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x64802) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x642) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n20B n20L (by decide +kernel)) (zNil))))))
def n24C:=(BC (JC 64 5 0x18408020))
def n24X:=cutIndex n24Z n24C
def n24t:Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[[],[0]],[1,2,3,7,8,9,10,11,15,17,18,19,23],[0,4,5,6,12,13,14,16,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp:TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg:Cf n24R n24T n24E n24t 5 13 19 n24X:=AE n24B n24tp (AC _ _) (by decide +kernel)
def n24w:Code:=K 17 0x1cc98 256 512 [0x9d81f9eb956d635cc0]
def n24h:Code:=K 11 0x718 8 1365 [0x220e9]
def n24d5:=F Wd 233 (Y n24w 249 256 [0x4f2d4ec72])
def n24x5:=(B n24d5)
def n24d6:=F Wd 233 (Y n24w 249 256 [0x4ef2])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L:Lo n24R n24T 7:=by
  have f5:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 4) rfl rfl
  have q5:L n24T 5 n24d5:=(f5 n24d5 (U 2 512 [0x1]) (by decide +kernel))
  have e5:2 = n24d5.length:=by decide +kernel
  have f6:=S n24cfg (nx:=n24x5) q5 e5 rfl
  have q6:L n24T 6 n24d6:=(f6 n24d6 (Y n24h 5 16 [0xaaf5cefbe5afbef384d139cc3218a8]) (by decide +kernel))
  exact AG n24B q6 (by decide +kernel)
def n25T:=0xaac0c0c0aac0c0c0
def n25R:List Nat:=[0,1,2,3,4]
def n25E:List (Nat × Nat × Nat):=[(0,24,25),(1,4,6),(2,2,6),(3,17,25),(4,9,25)]
theorem n25B:Bp n25T n25R n25E:=by decide +kernel
def n25z0:List SliceD:=[(0xcccccccc,4,[0,2,3,4],false)]
def n25Z:List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok:AA n25R n25T n25Z :=
  (show AA n25R n25T n25z0 from zCons (mkMap (m:=0x86412) n13B n13L (by decide +kernel)) (zNil))
def n25C:=(BC (JC 16 2 0x6810))
def n25X:=cutIndex n25Z n25C
def n25t:Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[6,7,14,15,22,23,25,27,29,31],[0,1,2,3,4,5,8,9,10,11,12,13,16,17,18,19,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp:TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg:Cf n25R n25T n25E n25t 2 10 22 n25X:=AE n25B n25tp (AC _ _) (by decide +kernel)
def n25w:Code:=K 11 0x724 256 512 [0x9d81635cf9c0]
def n25d4:=F Wd 233 (Y n25w 249 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L:Lo n25R n25T 5:=by
  have f4:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 3) rfl rfl
  have q4:L n25T 4 n25d4:=(f4 n25d4 (U 2 512 [0x2]) (by decide +kernel))
  exact AG n25B q4 (by decide +kernel)
def n26T:=0x7fff2a007fff2a
def n26R:List Nat:=[0,1,2,3,4]
def n26E:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
theorem n26B:Bp n26T n26R n26E:=by decide +kernel
def n26z0:List SliceD:=[(0xaaaaaaaa,4,[4,1,2,3],true),(0x3030303,4,[0,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xff00ff,4,[4,0,1,2],false)]
def n26Z:List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok:AA n26R n26T n26Z :=
  (show AA n26R n26T n26z0 from zCons (mkMap (m:=0x28641) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x64002) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x20864) n17B n17L (by decide +kernel)) (zNil)))))
def n26C:=(BC (JC 32 12 0x6b8b4c5162c51608a14506245182300))
def n26X:=cutIndex n26Z n26C
def n26t:Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,3,5,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[0,2,4,6,7,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp:TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg:Cf n26R n26T n26E n26t 12 18 14 n26X:=AE n26B n26tp (AC _ _) (by decide +kernel)
def n26w:Code:=K 11 0x724 256 512 [0x9d81635cf9c0]
def n26h:Code:=K 25 0x1f930a8 16 1024 [0xa987546013cb2]
def n26d6:=F Wd 233 (Y n26w 249 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L:Lo n26R n26T 7:=by
  have f6:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 5) rfl rfl
  have q6:L n26T 6 n26d6:=(f6 n26d6 (Y n26h 12 16 [0x10dfe851f50a4a8243bd9ece7ddd6b98e4c]) (by decide +kernel))
  exact AG n26B q6 (by decide +kernel)
def n27T:=0xf808f00f888800ee
def n27R:List Nat:=[0,1,2,3,4,5]
def n27E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,32,36),(3,1,9),(4,1,17),(5,0,32)]
theorem n27B:Bp n27T n27R n27E:=by decide +kernel
def n27z0:List SliceD:=[(0xf0f0f0f0f0f0f0f,7,[0,1,4,5,3],false),(0xff00ff00ff00ff,7,[0,1,4,5,2],false),(0xffff0000ffff0000,5,[3,0,1,2,5],false),(0xf0f0f0f,6,[0,1,4,3],false),(0xffffffff00000000,7,[4,0,1,2,3],true),(0x1111111111111111,5,[5,2,3,4],false),(0x2222222222222222,5,[4,3,2,5],true),(0x4444444444444444,5,[4,3,2,5],true)]
def n27z1:List SliceD:=[(0x8888888888888888,5,[2,5,4,3],true),(0xa0a0a0a,3,[3,4,1],true),(0x5050505050505050,5,[3,5,1,4],false),(0xa0a0a0a0a0a0a0a0,6,[4,1,5,3],true),(0x55005500550055,4,[1,5,2,4],false),(0x555500005555,6,[5,2,3,1],false),(0x222200002222,4,[3,2,5],true),(0xaaaa0000aaaa0000,4,[3,1,2,5],false)]
def n27z2:List SliceD:=[(0x1111111100000000,4,[4,2,3],true),(0xaaaaaaaa00000000,6,[4,1,2,3],true),(0xc0c0c0c,3,[3,4,0],true),(0x3030303030303030,5,[3,5,0,4],false),(0xc0c0c0c0c0c0c0c0,6,[4,0,5,3],true),(0x33003300330033,4,[0,5,2,4],false),(0x333300003333,6,[5,2,3,0],false),(0x444400004444,4,[3,2,5],true)]
def n27z3:List SliceD:=[(0xcccc0000cccc0000,4,[3,0,2,5],false),(0xcccccccc00000000,6,[4,0,2,3],true),(0xf000f000f000f0,5,[0,1,4,5],false),(0xf0f00000f0f0,5,[3,5,0,1],false),(0xf0f00000f0f00000,4,[3,0,1,5],false),(0xf0f0f0f0,6,[0,1,4,3],false),(0xf0f0f0f00000000,4,[3,4,0,1],true),(0xff000000ff,4,[0,1,5,2],false)]
def n27z4:List SliceD:=[(0xf000f,4,[0,1,4],false),(0xffff000000000000,4,[3,0,1,2],false)]
def n27Z:List SliceD:=((n27z0 ++ n27z1) ++ (n27z2 ++ (n27z3 ++ n27z4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok:AA n27R n27T n27Z :=
  (zAppend (zAppend (show AA n27R n27T n27z0 from zCons (mkMap (m:=0x86a042) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x860a42) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0xa12864) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x12a864) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x286400) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x824601) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x824610) n8B n8L (by decide +kernel)) (zNil))))))))) (show AA n27R n27T n27z1 from zCons (mkMap (m:=0x468211) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x42061) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x482160) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x628141) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x480620) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x206480) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x602401) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x812641) n13B n13L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n27R n27T n27z2 from zCons (mkMap (m:=0x126400) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x128641) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x42016) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x482106) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x628114) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x480602) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x206408) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x602410) n7B n7L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n27R n27T n27z3 from zCons (mkMap (m:=0x812614) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x128614) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x860142) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x402186) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x812164) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x68142) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x142086) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x600842) n23B n23L (by decide +kernel)) (zNil))))))))) (show AA n27R n27T n27z4 from zCons (mkMap (m:=0x60042) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x112864) n22B n22L (by decide +kernel)) (zNil))))))
def n27C:=(IC 96 (IC 48 (IC 16 (BC (JC 512 16 0x4060003818121f0d08030150103c181c0f0)) (IC 16 (BC (JC 512 16 0x690cb430520d031683cb40e610828158081d0a02c1a100d8)) (BC (JC 256 16 0x88442143516b692823412041408901706b316b39985020698c11)))) (IC 16 (BC (JC 256 16 0x8d214589659941a121814159655169d169594669200120194469c8b84151)) (IC 16 (BC (JC 256 16 0x226920426a42206a447181683a41c98168324189612189204287418a6bc96b898f2169c96989)) (BC (JC 256 16 0x213961014219420169e9213163896359618961596b2969292109426940694771))))) (IC 48 (IC 16 (BC (JC 256 16 0x20c965440245d940198d401ab14002422947b920422a692144b96b5961d141d922292029)) (IC 16 (BC (JC 256 16 0xa6420282461a6ad9a2460240890221683a61998940024001615140691a69401a6120ca216832406102614002)) (BC (JC 256 16 0x61890261c962218a20428268322281ab61026ba1650142691a69a189420269421a428169228286421a)))) (IC 16 (BC (JC 256 16 0x41206a46c96ae920b165d1690162a16259456963a146b161a162e980218221896102)) (IC 16 (BC (JC 256 16 0x22b14120b262c9628942a142594220b263c92042b269890289690220416a42c94289ad8902b16222)) (BC (JC 256 5 0x41b1416942b1410943d9))))))
def n27X:=cutIndex n27Z n27C
def n27t:Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[[],[0]],[1,2,3,5,6,7,19,23,27,31,32,33,34,35,44,45,46,47,51,59,60,61,62,63],[0,4,8,9,10,11,12,13,14,15,16,17,18,20,21,22,24,25,26,28,29,30,36,37,38,39,40,41,42,43,48,49,50,52,53,54,55,56,57,58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp:TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg:Cf n27R n27T n27E n27t 181 24 40 n27X:=AE n27B n27tp (AC _ _) (by decide +kernel)
def n27w:Code:=K 129 0x1f2f298f264c92ecb0b591d6c9c1571c4 256 512 [0xe9d87837271b2ad7b34ebcd0cec6b8a56d1410c5a92e2463f9ddd2e726e60c9828edeaefb6968d8c3eeb5ceee3f0dbab4933219958c09d81ec6f36559359e8a39b]
def n27h:Code:=K 363 0x7d62eb2c83bee4c03fe00df4995c991647d31bdf132713c98c68aad0d9ec64962df44c197ee49c98e4a552b8ad0 256 512 [0xb50e232426191d658d743788736663130a070c4e625133302d2ca3772f1c2008a06482523b32121b021a4a5f5a9d85816b3a46aeabaaa9a59997901f058a9161570306151e282b220d565545a49b9896807b716967b3b2a7939279726f6eac7f4b6d7c5b8417315c3449682eb444100b4c146c43417e504d3c3625359a5d476000163eafa68983784f42a1180f0411018e9e958f86ada89f877558403d947d766a543853a2295e488b702127593f9c392a7ab1b08c09]
def n27j:Code:=K 555 0x7f714a8d2ff93193927264e11fd44964da94aa6743f9e219e13649bdb01f904fd26330dde4c64f1318f6a81e8fc5c989d8c36370bb21ecf93189b894d27d5b219e263a1c744 1024 409 [0x106115ecbafedd15aa0036d8ae699088010180c2949925c90154452909b260962007b1c46919cb32c8a724c921e4721bc6e1a0ac1fc6dbaee4b281a1f05b12c44ba2e6b7eaa0c69db5ed2b42cf13017ba4841245cbdee0052ae0a0341b008042bdb16c2a7c02b36c910c411f85013425072ab2683c0d85dbcad50d6a2b32c1aec6006c16000470f82e2d2c7226d1ac81520c7813c42b9ea9a7820a86dc2848ebc6dbb5ac6ac42badeeeba8180440ab20af2989e2548f218ad2a09f21c75160402507d1d86a15038bc2ef0a6e214c3d1e8b12c048af821064070269a2d45eb96ac09ca222c701643f0aade03c23ae89c0e6f8bd6edb100b09abc194240748d1d2f3adaa40dc8c220731984eb0013ad07718c62144330c02d28ca0192b8bb2da0bc82bdae3b66d3aa2c3acc0ea9ea3a6c12abc521282c2b8ab2a8a917c320eece16846274852046b0eaf4ad6e122aa500c1eac29cab6d4246a607c05]
def n27g:Nat × PackedIx:=PX 64 96 4096 170 [0x6c73021db34804045a1c368771c24108b0cb8070c610b3c8307184287a0b79e3cf2001c90496911ca40808c6442e81e02150000086412c21060592041081012470470c20c4107103119a0c1c11d018669a2011c424904420f32808338e28a34732b2102cb34d30b2cc447410acc1d14071c030c0481cd1d96db0073876478201ce0c30826594511c82071040412081c7]
def n27m:=MX 181 1229 256 256 [0xb0c0bb50c280c280c28b50c0b0c0b0c0b0c0bb50c280c280cb507080708b50c280c280c280c28b50808080808080808b50303b50202b5010101b508080808080808b5280c280c280c28b51919b51111b50c2b0c2bb50c280c280c280cb5070807b5280c280c280cb5080708b52b0c2b0c2bb5080808080808b52b0c2b0c2b0cb50c2b0c2b0cb5280c280c280c280cb52b0c2b0c2b0c2b0cb50807b50708b52b0c2b0c2b0c2bb50c2b0c2b0c2b0cb50404b50c2b0c2b0c2bb50808080808b50101b50c2b0c2b0c2b0c2bb508080808b50808b5080808b50707070707070707b507070707070707b5070707070707b50707070707b50707b507070707b5070707,0x8070807b5280b280bb50b280b280b280b28b50b280b280b28b502020202b50d07b51907b5030303b507080707b5280b280b280b28b508070808b5280c28b50c0b0cb50b0c0bb50b280b280bb5070e07b51b1bb50c280cb50700b5070eb5080807b511111111b50719b501010101b5280b280b280bb50b280b280b280bb50b0c0b0cb5280b280b280b280bb5070808b5040404b52020b52b0c2bb50c280c28b50c0b0c0bb5080707b507070807b50c2b0cb50c0b0c0b0cb5111111b50b0c0b0c0bb5020202b50b0c0b0c0b0cb50c0b0c0b0c0b0cb5070708b50e07b50b0c0b0c0b0c0b0cb5280c280cb50c0b0c0b0c0bb5280c280c28b52b0c2b0cb50b0c0b0c,0x80708070808b508070708b50e070707b5070d07b5070007b5071111b5280cb50302b5070708070707b507080808b507111107b5070e0707b50e0eb50a0ab503030303b5070db50b280bb5000707b50708080808b50708070707b5101010b52b0cb50c0c0c0cb5010801b51008b50807070707b50101010101b507070708b5070e0e07b50b0bb50707070708b50807080807b50707080707b508070707b50d0db50b0cb5070807080708b5070700b50b280b28b50c0bb5202020b50711b51010b50807080708b50c2bb50710b51107b50d0d07b50e0707b50c0c0cb50007b50e0e07b508070807b50c0cb50707080708b507080807b50801b5280b280b28b507,0x3b5020302b50104b50709b508080807b50701b50d0707070707b50202020202b5080101b5030203b50203b50403b50807080808b50708070708b5190707b5070e070707b51904b50704b5030404b50304b50c28b510101010b5080708070808b51007b50f0807080807b5070707080707b5070807070707b50107b504040404b503040403b51b1b1bb507070eb50807070807b508080707b5060404b5040101b5191919b5070e0eb50e070eb5070707070807b50606b5070719b50708070808b50707070807b51a1ab50b0b0bb50108b507070700b5080707070707b5071919b50707070700b5280b28b50909b5071907b5111107b50407b50401b50f08b507,0xb5280bb52007b5070710b50d070db50c0c0c0c0cb50a0a0ab51508b50f0f08b5080f08b50f08070808b507070e0e07b50e070e07b50007070707b50707070007b5040804b501040401b50000b5041904b5070101b507070007b503020302b501010801b50800b50119b50e07070707b5020bb506040406b50604b51a1a1ab51111111111b5070d0db5081008b5010108b5191907b5110707b50d07070707b51901b5000700b50408b5070d0d07b50804b5190719b5010404b50808080807b50708080707b5040403b503030303]
def n27a:Code:=K 513 0x1fbe4c645723b52c97262e392a738ec9c4a99d1e0f1fa64e49c932b0f7264e364e4c95c4f38a68f51b2711fa8f42e299d30eb93275322d647c7c8e24f8c954b48 1024 409 [0x22c7ed0b2ea01b45bdf757d1b3dc2c0f0401b1f344d07390c44c05eabd72df172c0a948412414e5b93e436fa8834d6402c6323b9b73d172da8e9c1b395dc408002d8adc200a31e1f8501343c0db60d6331a9c25bbf6e0240a26b720d416cac5d182a1a6c1902c1111f83d4b16304be2d88920c7813f7cde70dbf6f0b8781dd303af299aa842d939101c15de33cc9719c26fa2848ed973e06333c7300bc8cb31cbb2507d1d86a1505306ab8deb4de5f13b642b0a438e1b4fc1b5ad1f36be2bb0845e1236a36427d20d63188b1c0590ff242703900c23d9f0eb8c26a6b4ecc8650901d23474da3290df9404c04d0b70d4ece13877070010bf87e1377d5738bc482e2b07b2b63d2f08bfab214812030320ec4ad8adaa7406036bd0389d214811af920eb7bd7f21c081f0148ad3388c06fb24461a92e415f61c981edfe9f15b82b80b5]
def n27d4:=F Wd 233 (Y n27w 249 256 [0x5f5477b0df7dec3209fef68181cff7a3307e437e8dec3302cfed8660b3fed86601a3])
def n27x4:=(B n27d4)
def n27d5:=F Wd 233 (Y n27w 249 256 [0x17def84cb3fb22165ed68e39a5ed811b22165ec34734bda08f32f82103fd4bdf119febe2c30e1febef61acffaf8857dec30d1fe5ef98232f7c0791ff2f7c070b3,0xc734bda060fa97be343fde65f189fef32f8c0fe89d21be8abdf30067ea702f7144f10df47997b6045e944e97db997b41157be608abda083b9fef4be25f17b0d1,0x6be2320d7cc86f17aac38734469e6ca84e5efbf5f54700d7c381835f7e006beedc761bf5f161904ff6702fa36442cbd86])
def n27x5:=(B n27d5)
def n27d6_0:=F Wd 233 (Y n27w 249 256 [0xdefa2a5efa0f23fd5ef833157be7388ffaf88d7e8d909b2f7cc117d9f2f7cb31b21365ef80f8cff997be0b3fd909b2f7c070a3fa917c127f52f7d152f7ce7083,0x1b2f7cc08d909b2f7c8237997dc603ff0f2f7cc6fd522154bdf0f9fea97be1e3fd52f7c3a7faf4d7c8b0d1af8be1359fea5ef8322e7f52f7ce7163fbedcd913c,0x6f68232f7dc68abdf41e2a5f8b0e2a5ee6773fd50a550d969eca025efa35e9af91052f61a2fb3e5ef9046be2f84cb3fd9c39b0ef1f36d9c39b0ef1a97be8d909,0xbd2513a79b3f0f386c7512a4437be8d7a6be4414])
def n27d6_1:=F Wd 233 (Y n27w 249 256 [0xa03ec808797bee37ea97be313fd52f7c607faa5ef8bcff54bd868e652f6820ff407a97b99fef4944e9e6cfc3ce1c3a895121bdf465efb8d157be83c54bdcce19,0x185e65ef934ff5f23928ff5f2f7c26fd52f900fef52f7c7e7fe65f043f7a97be3c3fd7cb0d1af97c26f3fef3208187670e652f7d1b2f7c8183f33cc8205a650e9,0x1900de65ed68ff9b997b8d534bdf303f4674de537c74d44f215e0100d7a6f29a89e42be45c1af8e0b0dfccf4e6e539913cbdc6be235c1aa6b5c8397be41fbcc8,0xde601379a0390af9c082890c1488615f21cef71aa5ed7ce2a5ed78fbf79])
def n27d6_2:=F Wd 233 (Y n27w 249 256 [0x379d3a6f36069bcc026f34072017a934102d3290f07ad1e0f71d2fc3a764ed9676ca3b58f6c4349aaf8d379b734de685379d3a6f3606955a69558694048797be,0x3550a6a8088c0d51190790d497306a990de2f52ed6717a976738bd4bb21c6f321cc1])
def n27d6:=(n27d6_0 ++ (n27d6_1 ++ n27d6_2))
def n27x6:=(I 64 (B n27d6_0) (I 64 (B n27d6_1) (B n27d6_2)))
def n27d7_0:=F Wd 233 (Y n27w 249 256 [0xf9e354bdf41e35f6af90952f7cb31afb57c8beb3e33fbcc885e65ef828ff548be8d522f9ce107f7a97be073fd522f818ff54be353053fbd45f2cc548be073043,0x1c3994bdf46a8be0cc6a8be73c55ef96447fd7c8be0f3fd7c8be0d3fd511ae0d19ed79b5f1ed513c4d780442bed79b544f135f22f0af8e0be8d7c8b4c38d7cbe,0xc5f46a9161a35f6af917c8235eaf8d4ecffaf522fa3548538c9fea88d706f32217997be8a97be59183fa97be153fd7c88297be91fef52f7c267faf917c227fd9,0x1bca97be03febd45f111fea88d706f36b87910aa3f1c2f369952f7d152f7cb2c6fd7a8be203fd5429aa86d569ed5404])
def n27d7_1:=F Wd 233 (Y n27w 249 256 [0xbd26bf0db1d488297be8d522d039ff550a6aa1b55a7b5501220f497a97be8d522c346bed5f212a5ef90454bdf29d67f5ea2f894ff79b5c379522179b552f7c07,0x32150e9d9b4cdb35abed32ad50f2f0b7723bee37f670e652f7d1aa5ef9046a97be53c1ffb3699b721db35abd26aa7397b99ff5e935f86e1d488289522f7c19fd,0xd7a97c707faf52685d93b57dae89a4d57669aa853569d3540483d4bc2a8ee70af4e277d1aa5868d52d5ce35f2f9079ff54885c35ea5ef983f79])
def n27d7_2:=F Wd 233 (Y n27w 249 256 [0x1afb5e6d513c4d7c8bc2be382f907ef36a89e442f36a89e5ef94ffaf917c26fbd4bdf241fd4bdf043f52f7c7a7f52f7c787faf52f8ecff5ea5f1d1febd4be393,0x3550c705c6a916bc7dfbcc885e65ef981faf90aa004035485522e0d52382c37ea97b573fe6b6bb46f4d798f201cca5ee35446b83467b5e6d7c7b544f135e0110,0xe1d27670e644e9aa853569d2ac8d2a4c9a90e9aa9cd2b474d5012154e042a92270aa451c2a91270aa439c2aa1b55a7b550122e0d521dcc1bb86a3b18355dc8c1,0x33387373671ed9276b9076])
def n27d7_3:=F Wd 233 (Y n27w 249 256 [0x6a9c0855248e1548a3855224e0f5218e01af5200c1af51fcc1af51f8c1af51f4c1af51e4c1a90f0d9b4cdb35aa9ad5fca6a9ac8187670cce1cd86bedb3ca97be,0x1520152ece71af52190e35ea429835ea4d0af5a3c2a9ad5fca6bdc74d7e61a6bf0e9aa6b5d93b711bed754ec81a876b63dae21dae11a4d56a7215508042a92870,0x6bd44688d7a88d78d7a900a976b38d7a90d471af])
def n27d7:=((n27d7_0 ++ n27d7_1) ++ (n27d7_2 ++ n27d7_3))
def n27x7:=(I 128 (I 64 (B n27d7_0) (B n27d7_1)) (I 64 (B n27d7_2) (B n27d7_3)))
def n27d8_0:=F Wd 233 (Y n27w 249 256 [0xfebd48be0e3fd522f834ff5f135400885513548bc2a91c17d1aa5f79e3548be598d522facf8cfebd48be073fd7a917c0a7faf522f810ff5ea45f46a917cc6013,0xdf2cc6a917d67183fd522f854ff548be91ff5ea4414bdf099fea917c247faa45f089ff674d9aa910aa5e154851efa354bef3c6a8be598d517d6711ff548be0f3,0x1fccd5221544d522f7d1aa5f79e3548be59637ea917c407faf49af522fa3548be411aa45f29e3548be6359ff548be193fd513548bdf46a9169671aa5f79e3548,0xd52f94fe7fd7a917c6a7fb2216d54bdf71bf54bdf41ff54806a97b8d52f7d33fea917c19fd522f9cffaf49af5220a5efa3548be411aa45f29d67f548be253])
def n27d8_1:=F Wd 233 (Y n27w 249 256 [0xfebd488297be483fd7a917c8e7faf522f90cff54be3a3fd52f8e4ff54be383fdb57dae49a4d52690aa4d1c2bd4882978551d4e154713be8d52f9046a97ca87e7,0x7f548b563fe6a93518f22e35f135400885513548bc2a91c17c83f54bdf2a1fea916a27faa45a81fea9169e7faa428f1aae4e4035400885513548bc2a91c17ca7,0x83547c306a8f660d51e8c1bca766d336cd6b6afb5e526a2790aa4d1c3670cce1af522e0d7a90ec60d50e660d7a8e006bd4851ee3645ae9f7ea9161bf548b573,0x2a479c148b382910700d51fcc1aa3f183547d3])
def n27d8_2:=F Wd 233 (Y n27w 249 256 [0x704d26bd5e9a6a274d57469af463a6aa14d5a74d56469aac4d35579a6aae34d5264d55069aa98d3568e9aa90d354026a9f34d53c72154e1c2bd0042bd49538be,0xd53e70bca6e69a784edc076df3b2069b674d33a6e53d366d35c3770f0dda37da8cf6bac76afd43b57e99daf36be3dab8f6b9a76b9876b9276b8e76b87b5c33b5,0x3544688d511af1aa4359c6a90d271aa4341c6a90ce71aa4331c6a90ca71aa421835483306a90460d55070])
def n27d8:=(n27d8_0 ++ (n27d8_1 ++ n27d8_2))
def n27x8:=(I 64 (B n27d8_0) (I 64 (B n27d8_1) (B n27d8_2)))
def n27d9:=F Wd 233 (Y n27w 249 256 [0x548be2d3fd522f8a4ff548be59fd522f98dfaa45f59ff548be183fd522f84cff548be11ff548be0e3fd522fb19fd522f80cff548be023fd522f804ff548be003,0x1e006a90a3df7ea917cb67faa45f20fd522f950ff548be523fd522f94ffaa45f241fea917c8c7faa45f229fea917c867faa45f211fea90aa45f79ff548be323fd,0xece199c3ca78735b57dae99dae79a4d57e69aaf4d3518f215400855268e154953806a90aa45c1aa43a183548])
def n27x9:=(B n27d9)
def n27d10:=F Wd 233 (Y n27w 249 256 [0x3548be])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L:Lo n27R n27T 11:=by
  have f4:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 3) rfl rfl
  have q4:L n27T 4 n27d4:=(f4 n27d4 (U 32 102 [0x1b]) (by decide +kernel))
  have e4:8 = n27d4.length:=by decide +kernel
  have f5:=S n27cfg (nx:=n27x4) q4 e4 rfl
  have q5:L n27T 5 n27d5:=(f5 n27d5 (U 256 64 [0xb9b876bcbbbbbb751bb67db7b581ba751b6d201b01201b4c1bba1b18731b1b181b1b721b1b1bba1bb719187318c11918b6bc7db5bc81831b]) (by decide +kernel))
  have e5:48 = n27d5.length:=by decide +kernel
  have f6:=S n27cfg (nx:=n27x5) q5 e5 rfl
  have q6:L n27T 6 n27d6:=(A (f6 n27d6_0 (Y n27h 181 512 [0x177fd6bf34d74469e74478d64d35d132c9e34d35c3fd4e88d34d99478d34d6c9af3fbcbfa8d34f6a3c69bf6b2c9e34d444d34e34dc4f1a69ab5934d4456d822d,0x2d96d965b2cea65965ad5acb2cb2cad65976b33688771fcab156847c1688ab15683fc7b45722b457b915a22222bdee5f07bfc8af7b915ef72f85c7bbdbfa9e1f,0x16593c69a69a6ea34d34d5b7cd35d11a79d11e35934d744cb278d34d34dd469ba9d11a69b328f1a69ad93751a6ea3a2f51b86766ea66b3cd934d359a69a6bb58d,0x1356df5f7dbff6591e4160fc70afbe3ddbbb6db6d9a6b7811e5290f235e521e525bcf285d7e21bdf5cfe21294c370348e91a88adfe6da2b4469ed47969ac9a6d0,0x6ec7fdd8df394728e51ca43948728d36f7838f1e6594ce99c8933dee4499c8889e9f2222af02222bdc89339157811022acb2c4fdc897bf9c16bf60fdc1f6475,0xead5293638fcfcefed6db5ab5bd4838eb56ad5ab29654a4df3f38e3deeb4568ad15a28b45168a49168b2cb23cb15a3caf7bdd8ffbb17e94deeddfae7e9637fed,0xeb596ad6594687d6ad34d65938e3c79965b8610c1b1c76f56a7a9ead5aa526f9f9c71f56a6db7f9647db7f90166596d6ad659949ea6db5a838ed6ad5b60b56ad,0xb2cb7347e89a6b2cb678f32cb2d6a32fe69a6b2cb2cea5a934595f34d34d659656b35b2cff9cef766fefeb04213d165ff532cdfb2cbfea657d91f667d6ad4,0x165964fd9d4cb2b5936b6afc19659659659bf659fb596752d67532cb2db6b56b719d99f6596e33ae52d65b3fecb3a9b705a0b373459df]) (by decide +kernel)) (A (f6 n27d6_1 (Y n27h 181 512 [0xb6d9ada5f34dfb5b6db669a69ad9e3ccb26b34d34d34d37ed34d34d34d34d6cd697ccdb6db7f6bfb6526f9f9c71c76db6d9a6b7293fb5b6db683b949be7e71c7,0xb7ff2dbff96db65136dbbadb4768ed1da23aca563aca6d68b53e3b38b4fe3c8791ca3afaaec8f9cc8d66476b28d35a3f37ed34d3c1d63c6b3f6b2cd669a6b6db,0x32c1a2b7fb27ecd7c1adf38d900d1671af09759adf6cfcd15cd36f7678f32cbbb36f293ef06ffe4a2b3ffc944516aff9288a26db6513badb4768ed1da23b289b,0x13cd934d6597cb2d93ccbe6469b152349c8f1e349964c39cdc1934d35c5fbde3b85e2221b81a6a8dddef7b9e3ccb2eecd895dc8368fcd28879144d1f9a7a21cd,0xb20c0f320c01832cb2c8baccb3058e646b32ccfa67433a676533b210fd1a31a2f758790fcf706022f11f0589f3d722bc1a69a511a69a512f7e69acf1a69e3cf9,0x1d5b568beab9ca62fe175f6e7db1fc5cfd323f2430dcfb6be984c24d359bf6597f659646b32dc1adf6533a673cc91219d96596489964dac69acafb2befb2c830,0xb22eb32cc164ceca722ec0fe45f313917ee197ba6e9bdd77f49a6b1ff7637ef7bbf9886bfeeb8fb6fe78f11219d9648a29f34d39575ffef117d58f1ed5b56659,0x17f93ad10ea4444b45967ed67ca653ca34d464cc9e651946596587fc8be61a69cabb0bf788beac78f6adab32ceadab1a6b3becb07ecb20c190607990600c19659,0x4790f24ced9fb24469acd6db333c79b6596cd356b2db6733c79b7f939965b]) (by decide +kernel)) (f6 n27d6_2 (Y n27h 181 512 [0x2cb6cb2cb2cb2d967532cad16595a2d4fc996568b53e3c9a7f90f23646c9945272948d948f1e9499665234d6e2fc9ca5266523c7a521ce932cca521ce63c9653,0x191a78d91e64d93269aa6c8d91a78d91e64d93269abcf9b236469e36478d64d34d364cb278d3569ba8d6afcdd469e3751e35934d34dfb5964f1a6ad65b2d96c9e,0x944516aff9da3b44a2289b65131d944adb6dbff9da3b45b7ff3b4768b669a6b35b34d3ccf1acb64d34d669acd66b678d679b269a6b34d66b35b679b269a6ac8d,0xb269a6b34d35b34d1d9ad9e34d3c69e679934d64d65b269b855e22f7bc8f1e7cea659bddf3167cbe625110b0ae1c419b8336db6d945ff2511445159ffe768ed1,0x2ad63c795d64d4e3f9e3c9f9ad9ad9acb71c71c735996596cb2cb6cb23b65b3ccb27993ccf32cb2cb2cb64d34d669a6b669a3b35b3c69a78d3ccf3269ac9acb,0x4792d11e478f2bac967727cf1e4fcd6cd6cd65ab56adc7358f1e807cf59cf1e3c78f1e3d9e795ad673cad63c78f2d5a78f62ad6]) (by decide +kernel))))
  have e6:160 = n27d6.length:=by decide +kernel
  have f7:=S n27cfg (nx:=n27x6) q6 e6 rfl
  have q7:L n27T 7 n27d7:=(A (A (f7 n27d7_0 (Y n27h 181 512 [0xa1a6d0be69b44fb34d669b4df9e34d37dbf64d8bdf25998b91919239f627038ef111117ccc06453f18005c1700240b800a2c00028833019999800380442dff80,0x62d7e5fdf37bfd1e7bdddb7885b7ef19f6607e064b33111c8c8cd48e677ecc4e668398b5f8fc4475b934034d359a69ad9a68ecd6cf1a69e34f33cc9a6b26b2d9,0x38ab9fe45f3303981f9df310a966664e1948fe38ccbd199ccffd9932becc0e1a6e1575c7ef1178b1e3d168b32cdc7bde2d167cbe5def242a57bdeeef33fde99f,0x70ac2930a6d1c744c2910d36f7838f1e6591c75471fd474c287c07d139de79d11118e89ab0a41e0ab44447acdc2d1156884a622d9fb6b4444bad110b091e2d7f,0xc2c4442c446c3f6d68883461475f55daa2d0fc0596faaf7bdeebefded15ee444494dee558ab5ef82f915ef722bdee5f0ba57bf1ef81fe0ffb6ebefdd7bfc2b0a,0x1e0fd72ad141562acc0fe1564970f9211f07f03f055ad126130984fac984a53bffc8a5294a701706022f1911f6624adf0421ccccccdb7c397bc1a0788226e1788,0xf0fe457bdc8ae69b855d77fbc45e2c78f45a2ccb371ef78b459f2f977bc90a95eeef7bdef2779a7ef2bde99f8b5e5c2fbe6f7fa3cf7bbb6f17d57c29b1077d57,0x1ccc4e1b2ef07e717e746e9ba6f72ac902489204a53c4fc8a5294a4d357dfbaf7f7bddfcc42fff72ac558f1e2260fd966e3dee440891115eeef7bdd6f7bde5ff,0x1c53917c4e60537cd66662732391f91ccc4e2f3f917ccc0e607ebe62152ccd6666664e1949fe4665e8cce3ffecc995f660713917c4e605392d6666272338df91,0x6233eccc0e6042e7e0eb33313999239989ccc3c7b0a4b3b07e78f27c5a2d16c4158e3671c7c71c718b31f19419e588e38ef1a9ff1a87f1c79d573e38cb18b4b1,0x3a085dac16eeeec7c2f7fb5b6dbe217bfdadb6df101f0e21f6bbddaab6db6db6a2eedddbbb776eedddbbb6ef7c58bc644073599989ccc91c4e65ef7cfbad178c,0x5b3ccb6cb2cb2d96754f7ecb2cad65965965b3265b2b56b2cd862cb28cb2cad659662187fbc26f991192cccccc76b65eec2fdd84211e9b842d86410eb4108421,0x39814eb333139985691ccc4e661a6b0fe6b34d359a69ad9ad9e359e64d6cde69a6a1a69a69acd91acd43c69af278d351934d6d64d34d3585f65b2cb2d96596d9,0xea3d89aab1d478dd4cad36f5ba9934d34d669a6b669a3b35b3c69a78d3ccf3269ac9acb64d669a869a69a69a6d13ecd359a6d3be78d34df77d936e9c4c5e1389,0x1358ff3756ad46b1be6ba2627dd1317ee88f2d34d5a78f2d3cb4f6a5af2796ea5ac9ab4dd4cb28ca33413532e8b532799d4b56ad3752dbe6ead46ba238dd5a8d,0x13ccf33cdb3cd934d6596cb65b6cb64f3288cd6cd6cd6a6b66b3d89aab1678d6cad353ad6c9b2cbdf1118863fef1119f6b03981fb599989ccc2b48e662733356a,0xc9f23f63f7bbe471e4dc9f3cfcef96dfdadb6ceb33acdb6a28e3ab688d6536af1c5ad4eb5fda9f6a0e38ed8e9cfce8aab475af1341db359adb359adb6cf1a69e,0x32c47b3e367c471f1e7e7c658b9638b70839a3084e010ce0f984079487f57f321008651124f0fbe842709c1be5b6eced359359b6f98c1f2c71db6f97cb1dc90a,0x53e7b47a53e7b53b93b929eddc9dcb93b929dc94ee4ee4ae5cb9172e5cb9727b572ed6b4b972e5c9ddbb76e4b46f1c53db7882b1c6cf8b1c7c71c716c7c65067,0x2003704cf10dc3d6b57cd6d634426734400252aa96e1eb2a4208888040145c44442c8020110bdd170d74b827b4198006222222251123d29ed4a67b533da899ed,0x84210abd0741085421888835704c42568d70003a9584a5294a529484294a53284a5299460ca8667e197f3b564c424e55efab770ccd5a212991fbe914842931a2,0x1688bf97f2db6e492445aadef26e48744e8a24678ce8d7ed56db0eb7dadfdbf6b6db47eb29b6add9dea55517f68ed8e9cfce8838e8c76f135943843155a0213d1,0xbf97f2fe58ee492444755bde4dc939f9d1071d1d06d55b337677f2fe5b7a9fcbf96d8ee4854a80eddef26e4f9e7e77cbe471df2db445b775baaab6d117f2fe5b,0x6cf676dbd4deab3d9db63b9419e5671db767b3f3f3d9e4dcb11c7c5296cce4645291e521dbcc944493c3ef8d0804264a5b68fdb91914a471dbcc88badd55bf9,0x16d9fb6e7ef7bdda5f77572bbb8000bdee0b82e000000607676dbb3b767]) (by decide +kernel)) (f7 n27d7_1 (Y n27h 181 512 [0xb6dfd71f6afdb63b921526d7c76ef793727cf3f3be5f238ef96d9fb77776db6dbbc7eb7fb9fdb6d8faefed3fb6a3b9249aff1d5c9ddbbde4dc96f3f3adc471f1,0xce138664a2249e1f7c9e1080430864e1938375cfdd3ebcfb53e3ca43a670c78c199288948fdf48a4214e6663ba299c331b6e7dbbbbb6da5f6dbbdfeb1fbafdb,0xfda9f6a2a393ea3a42c38e3f3f3c2cb2910e3931c7185916ad5b0b258580f61610b0f9917c8cccfb037beb1733173223270c9c1bba2eb3fbb7d73f6b7c79487,0x3e527943a368e8da9e5220e3b544737dcbf451d3ca1d39f9d11196510c6c71467533e52364796fd9f287fb7ed85a1685a1647947948591b51b52161f9db79c7,0x4e5253dc333b85efab446ad23f7d229085200111137fe4499ef7bdc888afbf222222bdd29000d11a2224ce455e096f7c8811548521fb7ed6fffed6f7fcaf2bca,0x16da8b516a2d45aafdafed7756ac763b6db7ce9ce95dfdfbec3adf836c741d17bf6f7dfda08b6db3474358ecda17cd77bc33c79966e9ba5f9bb8bf770fd11c1f4,0x1ea7494b8fe91e58ddd4546ea376a2a3751bbfc2f70eb7e15efdef7fffdad454545458237bfda08afbf7bb7fff6b51515151608fe008fdaa2a374bb5151ba8ddb,0x1b0c6c16b5ab56ad4bdc785dbf0bb3e88ebfa27d6b5a0875a4df3021fbe08649926f744737d168a5200752924d70ae0945a294a52e5fa4214a4294b93e91e4991,0x1787dba7edbcfedd82db05b60b56d82d5b60e8fad79b05a9d6a2d75fd16ad45ab5ad73fd13ad69d6ad5af2b752dbeb5fcfbeeffea5ab56b3991f987dddf6b71,0xc358ba31745b7cfce38f208437bbd3f7f583a09e884210842edf84211e0be83a08423c216c2de3fd23b3e0cc0030210bbffa60c1fa985f6f4fbc7edd5fd4de5f,0xbf7edbca3ca34796f2bf479796da8da8d1b5b7afd1b5b5a22236ef7cfd6522233327f31fbe3ed3179c5e5116b6ad6d488ba2ee8b6db6db6da5d16db4ba2db888,0x11e438e3e3ce38e0a1c71c71d071c71d8e38e3a4b3333221fdfbc67d8105f58f331e6440018df7fcc0273331f3f4e3fb587f6fefbefedefffb5bf3efafb7b7db,0x388f8ad5a3ad1f11d6ad63b9249fff1dd06d45b6eceecedb6dc9c9b6dd9f9c15ce0a22226dd01f11f122227418223a31c7924871c7a03d9c76e80f88e38e38f2,0x38f3cb1c658cb1c71c71c71c71b0c71c71e7e7c71a09249239fe92493d4e833a612984c25309849c9cb15b2c64b715b8adc56e2b65305b30c64d8fa87c474c47,0x1726e4dc9c9cb172c64d1111b6e4db726e49268888db6d1a22259f19632c711fc658cb1b3bb3bc5bc24de0de126f06f093939638f3e3cf8f3a63cf8f3e326f0e7,0x185b72805b729aa23916e38ad5b6160b5b6f5fa4924ecee8348a945454a2a2a4e4e58a4b1922222344728a8a8a8a922492488888d11c524522223724936db6db,0x134d72936878f346596c4faa274fd5136d5136dc9cb0cea89b6dfe601f6dfe405a61f544d95acb7a9965ca4dadc715b8b2ce3e5403ed51190d19fe3ab15977f1,0x68221428506db6db6db6dbb3b6db6db6db6dbd4db6db6db6dead5ab536e836e83720f51b51b51b519b7b7d5136d5136dc9cb0cea89b7f9544dcc7ea899a86b66,0x870c45b6dc92599d6526add17efbc16f743a27451233c67463b96679417e3a8b6e0ff6d99b6e4e4db6ecfcf88f3e22f559db6f50f888f88bb3ea6dba0db6ccdb,0x1d588b1dcb33ca0df1d45b6ccdb72726dd9f9f11e7c45b7a87c447c45b741b6ae416f7222222226dcb33cb33b6db6dbbca13fbb93cce3db888f6e22dbcce1c311,0x32799e6127272d50c2599e50c00421800843094c2184c00424d8e3e223b94c07980f2d43c301f5430d599e599e599f53d5ab53986a9843001001086188ea1c7,0x166a141c5508ac44da8d889b519b6dc9c9c9b9667936db936dc9b9667936db936dcb11c4711c45b9667936dc1fedb84fde223da3db88e221c038622eafe679667,0x59a828b6dc8509044351b550350d46d540cf7fe6796679334549c9cacf88cb33cb11788d9dca2a2a2a2a5ab1196679622f11d4e5151515152c4711c47116dd0,0xd9f53d5ab56abddeef42edb6e83350a0f51b51b51b51945a8c23ea2cd20e41c83516a36751767d567d4e42424241a8b51d4a2f559f559dc84848483d5ab56a51,0xb6c77249437e3caeeedb93720e416f75bcfceb711c7c5c37ed46f7bc8336576e419af7a1777bdde13fbb697ef777bbd9eeecf7bea7aaceef77d577aaf7b3b,0x98c634430000003600480180160f8181f028e096444b018c004801200025c81180948fdf48a4214b867d45b6db6dde1dfbb906db7abfd7ffaafb6e17f5ffe15f,0x188bc5d6f755585854fbde114f888453e114f845dee9e4084427aa7aa7a7a7a7a7b558888585884613e13e1608888c6bdc7881db87acdc08b5ff32adb58d10446,0x1888894440f10d616220d067110b1178ba5ee9a8bb84443f1dc13ef7a527c45293e949f4aa55ee9f4a884fa527d293e954aa55290e3a2220e83a29509f09f14a,0x188e7a573d2bbdbded1d3c74f4f4f4390e944a222162215c449c35e788cf83363c41d066e14d8a0fcd8834d88a3fd62f078f32cca51289444444a2528894a2252,0x188973c45287884f711111103ca438f106443193d3f9e95cf4a1e074f4f4f434a250630f290f04220d4aa5738fcf4aa55287e71d3d3d3ec0e944a079487588588,0x310b11289444a50bcf114a1e213e83f944444a2f117bc2c442f3c452a0c3c427c1af1111111128bca222f7588585e788a54187884f835e22222222503c444358,0x21906e10dee150842a9e10e827a21084210de22202188881e21ac42c2c442c1a0d47fb8885]) (by decide +kernel))) (A (f7 n27d7_2 (Y n27h 181 512 [0x11d6ca603e4b2f997be2e662fd99f67c1cc0e06f11119911192cbe65ef8b998bf667d9f0730381bc4446644444a2f117bc2c442aa88cf8327883a0d7888888888,0xc975388fdcc2612984c24e4e560b6c16d82db05b2982d98584938e70e71c39c3b5b2980e9e60b479271d68e72d91c74fff23a471d36fc9ad5b2963618c96c96b,0x2adc54a2a2a4634dff2714694b136323496996c8caaaadc9b92ac95658674c33a2aaac9b6e4ff28ff28aaab26db92222495681f92c95564ad652c57192c96aad,0x11cf1ec4f6041b3d89a790d3c78f1b43f9a78f33ccf1e3ccfbfec9e33338a8a8a944be68a8a9393918c633461a2e5151515152318c6694345ca2a2a2a2a488892,0x11f9f9ce485b3c16e2b958adcf06c42c16d82d6efc1f021ff8afd95f05fec91c9107c0f82191914a5647ecc729fbe49e3c799e3c79b3c787679b3c78f1e3c799e,0xee4ee4c20f9859f30812b5129359f3183e5359f3f45f3f44944a82cf9fa2f982cf98c1f318128943f3c61ce3b1e3464854a34478bfef77cb7cce7ee44a25487,0x29098d12674812689294ce984a53eb0132294a610254204a4f07c8429e132a107cfdf4213443f4d1f823ca43c63f99084e10852ff384a22410fdf12a47a9d467,0x5daed66f1dfdd91ef71df3183b5daf97cb1d9921526471c76f99d7dc9daed93e79f9df37b990d1aff951cfe3a9b1078cf3f8a6731a2344009a24970bd1f5921,0x14a52cb2dff9137be44446318d0afc6be688d16043020451bfb378f7eec8f7b8e4408910224444cb3b5f912a914cbe44457bb2cf94f969fe35f33b4ced4d64d6,0x29cc6a7c267684370873030807e086411c21098338060320fc1366252676a429cc4a5290a4214a52148539800bb5210a429224812444468929ba4094a4880991,0x2b56f949e5259e37fc714f76bb5db882b1c75ac988f8d9c7c7e8b1c7176b1f19419e588e38ef1aa7f1c79f9f1962ed9638a52444490a731294a421485294a421,0x1d4cb28cb2ebfa328ca6a1accc7bec8d638e3b50d6663bf6418403e0c239f0618ad671656e2cb2b715b8adc516eb5b15a88cad5acb38b38b298fc7ece2b59c59,0xe38e38a5398edf85d9f086f708d6086f78f7efeb2674cff042108427a37cccb825b01808bc47d9b6fe07021f9214e62411485294fac08fac9484294a5294a429,0x294a60e526e91fdc13926fe25294eac94c8c8a5294a5dee97bb777756eeeeaaaadddddab6b8e37c6e0ac6f705620ac4158b053c414ddd2f8a5ef8ae2f16f16f1,0x56ad5b1072928483e71d17bc1d7beac76ac76ad103fb86ad927fe6adab275692fd37be38e2b715bf6b5691eeadf48ad5ab715b887bab275ab05294c7ff093b56,0x5294a685ee97bb83e974ba50d5791fefa8e38ea1aaf22fdf5680ff5690ff56c71be375b8deeb715b8adc516eb5b15ab56dd6df15b7be2b715b8ad4c7e5f5b8ad,0x317891fe41f8cc84b33ecbfc47fe9fa47e91fb3245323229fa47e910a4290e625294a4290a4290a529ba529927ee9448fee09c947f1294a5113ab425323229,0x3e53e5abf94fe1076d9dda9ac9aced76b37957eec8f7b8ef98c1daed7cbe58ecc90a93238e3b7ccefee4ed76c9f3cfcef9bdf2f97717dc3f4de49f48f1e3e21f,0xea4c1ab826168a4094a6b825297e42892dfa794948470e6052814860320fc19140870296b7c3083b421b8439818403f043208e1086100ce0180c83f0610cc659,0x312889444b251990994272216223e91fa44290a72f998080453f90dba0daaab6db6dab6adab6ad5ab6eced9b56a336db6adb6adbd4d9b56a336db6adb6bab56a,0xaad5ceb62d1644d438e924c5c587c522d8c5b1441e4b44cb259570ae000a4214d704aeea423c8e5958487d2fe996e4c8f53a1e472c9643e93f4c87a577523e52,0x51b51dc924839af732b1e4db6de38e38f3ade75adb4dca46e4f16c7c51e2f144c2930a4d52ffa8e7492483b716bdc792b37fa94e8b45af4cfde2d7be38f3a22d,0x15b60b56a58582d4b04b0973f3bb01f1425636188fcff45ce3ba0db6a3b924a80eae4eedabbc9ba066db666ece8850e75bceb5107a9b7aa8501f11f1a0ecedb,0xe3ceb79d6bb5daca7c7e8c8e9180e918492edda3e28edc5db8a242c90b2580f612b09580f617b9ac19dfb058204a251296adc52c2c314b04b090e3bb0e75a84a,0xa490777bab8fe97bdee71daa69f817e5aa58e3ceb79d6a54fe89a907c47c71c5352232cf9494265f51d9924991c71e4eeed76ab3ff3cfa99db40ced76bb71c71,0x471c71c741c790ec71c71d8e38e3a36d1b6dd13edb6db6db56db6db73e1c3467c3bc316f16db6db6db2d6ef02d6ef05adad6db6db6db2d69f02d6ef0d48c7d52,0xcaeeedb516dd17edb336e41b336db72bc9b6dd9d10a1ceb79d6bd5676dbd54280f88f8bb3ea6d8e8c71e4b6438e3dee61dba03e238e38e3c8790e38f8f38e3ad,0xd863618d83c5d8638e38e3255a0fe4aaab47faaaaab726e4b293949564d646cf546c5658c9555564db7231c9ccb564b64aaaab26db9679c9ce7418ee4929afc7,0x4ce4fa2d5b040ea139fc0ff2b09638f38fceb56ad4b05ab47e71f1c714b06da36db78e38b6db6adb6db6f14c531c5e38bc7178e2f16de2ec31b0c56d862b6c31,0x1719e39f6716716e33ae532cb1d9924991c7bdcce6fa397e886363898d4275f827e53cfcab8570c71e75bceb52a9f6591ee3e38e2808d04b01ec25612b01ec2f7,0x165b2799594d98ccd435b31a6b7efd8836e52620db6dc9c8e8b103c879b719d88328cb6d8bf62071cd95acb7a9965bcfec41b7293106db6e4e47458862b715adb,0x6fb9fb6cb23def8de33f6db3713e7e6a1ada3f5946d0be6b35e6de6bbef36f35b6de278dc4d3c78d34f1e21a2799ebefbcf35ac9ab4d65934d659594cb66fbef,0xc51b259396278dc4d3c78d34f1ecf3ca7a2a2a28f496b26ad35964d35964e65598a8a8a664c9e64e773649236e69b7ba8dddeee575bac4395e4eed9e3dcf7bad,0x4da1fcd664350d77de6de6b6dbc4f1b89a7b13c6e269e3c8799e44bcf35ac9ab4d65934d659c59c594c6f67164f338aa9a631b41f9aa634d58a91b146ca2a28d,0xb26b285326b2cb2f0fb2d8fb2cbd4cb2d9983330d4ccc19664799c59656c68b2cc16984c19656b2cb2ca32ccd16596598efd96660cb3ab1c4db3a1a86bb3ea,0xadcd9248dbbb9b242a46de52bb77babbddddddc27f772bc8f1e3a37ba7d1bddf2db2cc67bdd230bddf2d9cc9acad64d658df]) (by decide +kernel)) (f7 n27d7_3 (Y n27h 181 512 [0x177bdd621caf2776cf1ee7bdd6dc89b6591ef7c6e44da9a6b34d34d7d7cd6cfcd35d034d663628d8aa06c51a6c8f1a78d34f1e34d3d1479935934d65934d66299,0x163fd934d65965e9f65e3f659651165965b311fc2fecb32d4cd7c2be0799c59656b26d6d5f832cad65965946596598f7d966832cea773649236e69b7ba8dddef7,0x26ca81a7a23d11e34f1a69e34f22079935934d64d66832ee6c9246dddcd36f7ba8dddddef75bab95e4eed9e3c746f74b9136cb319ef74b9136b6fb26b2b59359,0x1359a69a6bfbe6befe6a2269a6b3627f86fcd36506f9a5114478d3c69a78d3d9ff9e64d64d3593597ffd9669a6a1a69a69a69afef9afbf9a69a634d359a6867cd,0x177ba8dddef777bdd6221dfbb95ef2bb6cf1ee7bddf37226d9647bddf37226d6e6c9246dcd36f751bbbdeeeee22edddb3c7b9ef75b7dd7db6591ef7c6f1afb6cd,0x32afb2cbe596ccc07983329a2cc1667e8c16773648548db9a6deea3777bdddef77110efddddb678f73deef9bf27edb2c8f7bbe6f29fb6ee6c90a91b734dbde57,0x1bddf2db726db93e5f2f97caebecb28532cbcbe85328532db7f6596854c25aa613072729950599429982d1a2cb305a3460b468c1694c20b4c23464db33459659,0x9a78f1a69e3cf93ccf4545451e94d164d428d65934d6597cb2d98a8a8a664c9e65f2ef242a576dbbddb7284fdb72726e48549fd1bddf2db726db937242a4e30,0x151b3a8b3221ab550359f559f53909090906a2d47528b350d5aa81b559f559dc84848483d5ab56a6cd7e7d0a350a35b73e69ae25f42a2a5422a29c9ca651e350a,0x16f9c21d04f44210842161773649234069a0028dc000000000011704af205d8017b82e005ee0b81459a828b516a346fa8b6dc848481a41c84839090720e41a8b,0x5c5e332223eccfb3e0e6070392cbe65ef8f331c5e33223223eccfb3e0e60703794af7bdef777bdd62ee57937cf7ba5c887bdd2e441906e10dee161085c5d8432,0x5c2643833009d052db78a650dcbe91fa45fe4e033819c20674e98538e28744402220008800218219b0a6c41a6a882220d60880401b0440200de4b2f997be3ccc,0x10cbe08644e0842109c10873410a421382148521cc4a529499da908529085290a71296e709c22521d33863c604bc4b666d9a250dc91037d23f4899d030521499b,0xfc10a4290e625294a511210a5210a53894a6490224094a512b825290c8200e605200a62ab27031f0432355821c0a4c10a4238438f0214b43e1499da1085210b,0xc46647d992381ccee27303f62437c0e07490a586f79efeee02197c10c886e10e07a148420670847e4b2f997beb3123f22f19919f666b247330399dc4e60429ed,0xca17233323ecc910e626250088b820111008bc444440220100044020189083038102429bde02197c10c88401c0a56ffc06660332232597ccd66247e444fbf7,0x191c4cb333b997be3ccc4c5f2223ecc91c0e2732f999accbdf1e66262285fbc4644648e272597ccbdf1e4e117c8cc79111f6648e7c1cc4e072592cc94b162283f,0x70392cbe65ef8f332708bdec8cc7919911f667d9f0730381c965f3331732f7c799898bdec8ccc8cc88fb33ec910e6071397ccee65ef8f33131143fde23223ecc,0x6f1199111f667d9f07303818940222e080444022f111110088040011008040f10d6216162216228ff70b111110b10683665f33017ccd63ccc71144fde2233e,0x1ccbdf1e66388a77ef1199111f667d9f0730381b3ba77ddf7bbef6db78d9f1b3e2ab178df7df8bb0c6c31b0c6c31b0bf1bec31c71c71cbe5f32f7c7998e229bf,0x108421d4e9ff77deefbdb6de2b715b8adc56e37adbf15ab715b8adc56e2b6fc6f5b8ad5ab568401004208802008420f581100420f581f043f07e084210872f97,0xfddfaf458e7a506791e1cf1e6d45b6eceecedb3c7b9ff0e7fc3f0fc3f06db93936dfe0dfe03e23e2c1fc6fed85847085b0b0842dba7fdb6108edfc10fc1f821,0x3f4be1fef9bf9fdf7d6eb7df7df7df7df376eb7df49bfbe1fe]) (by decide +kernel))))
  have e7:242 = n27d7.length:=by decide +kernel
  have f8:=S n27cfg (nx:=n27x7) q7 e7 rfl
  have q8:L n27T 8 n27d8:=(A (f8 n27d8_0 (Y n27h 181 1024 [0x105ef559dc0bb7ddeab7df5eab0437666eeb756aada22fe4cd117f2663b9248c3aadef255967f3f398e1c732a8198006c141bba2ee8bba2ee8b301b72bc66c12,0x718000cc0040001c800060bec10cf7e0001ff7c0960840ef124945e22f751bbbdeeef7bade22eb2bc9b77e7bdf3ee44ee3dee75c8a22f02ef257b2ec12066002,0xe664b2f997be3ccc58b96ffc8c79111f667d9f0730381be5f1731730cf233ecfb0381c2d7f7c4960330002dbf7000000000005ee095e4a2005ee0b8017b82e0c,0x1593b1fcf3b9d5739c73b4ce516eae2a9dd9616bfbe63be665ef8f331c4173fbc4664447d99f67c1cc0e0418998cbff319cfbc8c8c2b7d98cfffecc721cca47e1,0x291d1071c75440bea3aa8ef8fd139de79d11118e9d4c1f852747c19505ffe0bef9d164c424c38e64e76157bc58d9916884a75f7da484291e521c71d4e39feb25,0x53e13e0e8773a12ee139d0a71d0967ce5886bf9e7279d0a90e4f3a0c64f583a0e858ba6e97e6e617ee60fd10c0fa614da38e888949b30d7bc5a222dafbed2421,0x52a954a7a9c1e94f53921fe452955ce94a53178ba5ee9a88d0627e0c9f7bc229f1108a7c229f089d7ba798e31d064f393ce4f44f4f4f393d0e3a2220e83a2118,0x55ca2c8b7bca7395dca2dd8b60f8b1dd96489fcf3b9d5739c73b4c9498df849d164a5318526e91e64e19bfc4a5298b253af9204a5294a529d23a6491d294a532,0x4c7f9c745ef075ef163a2c745a2079a2d8677f22d164c58ccfa6f7c71c415882be5d16d762df68e38c38e68b627621ec5923e2c14a1cc73a58a470e38ea72bbf,0x3882b1056280a343f882912e97c5b5112e98a6298c59316d4c531c714c6f6974be244bbba74bb44bacbf4777164bac1f477917e898a5de51314ba2631185250,0x14a5123a5123a5294a5529ea707a53d4e0e954c8df914a5e79d294a685ee97b981f4ba5d286ab995fbea38e3a86ab993fbc58c3fc58c8fc5b1c6f8dc158dee0a,0x39ac7294a5290a4292b0521729be5f02087e66b17147a707a572323247f959cfd8e7e738e5ca529ba52932ff74a247993867ff1294a51131684a75f24094a529,0x5766977ddc55d5df6b3ab83ac4fa5c1ee65f2e617cc1fa6e65fd23c78f313f17832be63fe332125ffcbefc18df4fd7f8b87d99f24b87c9fa3e2e01485262ff41,0x47e1a3fc1e9178441f189f2213c27faff687f7ecee2efbed7dafa3ed06e1e8fd07358b821e87a180f570577c172b9769dd7625d766b58ab9760f5cbb1c2ec58,0x132e38ee2c3cd7ddcefdace8759a0f732597ccbdf1e662c5cd9198f23233223eccfb3e0e607037cbe1b31e62e62e66618198679919f67d81c0e265f12e97ba0f,0x5616215615615615615572f97c2af7531b0d2fe29a2f17a2cb18b910b0bf5fed7d99f7dafb5f47da0dc276839ac084e0a8603160fc1d3ba61aef35ac552e3f86,0x2aa677bb6daab6db6db777777ba8bbadd6edddbbb776eedb870d6161ac44436d9a20cb10adb668832c429786bac5e03295555aaac43555555555555585890588,0xac2c2c3bac3bac263f58555867f9eaab0a952aac24ff3955613a7555858585858bdef76aef734fedb5bddbbdd8f85eefcb556ef77c42f77e5aabe203e1c41f95,0x1732291c2810863804709c15c10e839a08570735f043df821e8421d04218bc5dadeeaa655585577bb344195555deecd10655552f0d758bc351355888855855858,0x16dbe203e1c4285eddddf1377775dbeeedab6eedbbc85f46ddde5536eea87d1b776d4edbbf108e018e0109787102f08e01b858730298e0148602c214a42108429,0x73410a872e19042161905875a0877742140843a0842ef735ff7b9a7f6dddddad06dddaaaab77776adb6adddc8fdd8f85ef415b56db6dbb9adfbbe217bd056d5b,0x389bf31731331732fbe624b3331e464627d98f3f6620731b439894e07026a7c2d2150a6f70b08543010b0bbdcd6fddb7f0432210853748420670847b21f08741,0x10a4291e14847a5dd312ef35ac54f707a571c2e2c3c2b687fddc55d1ff6b3a3d3ac0b43d3dcc066665f0d5fe3cc5c4def8f3172331e4441affbc46447d99221c,0x84e7778eef157155e36b8e17161e6beee77ed6743acd07b997cbb6a6e91e3f0d8fe253c5e1b53c664253c27ebfdafb33e4ebe4fd1f68290a47e839ac1e94a529,0x2db5e5b6862bef77b59bedbbddeddf7deda0faabef77df7ba4be9efbde5f2eef756f1e2b8bc36b18b910d61afd7f9fd99f7cfe5fa3e61b858730216150c0587e,0x39f67c1cc0e04181663cc4cc5cccc08198ce7de6464615becc687ff66390e6527f0e65066cfddf7bbef6db6f2883cd06883cb77df7dedb6836d0741b5bbefbef,0x1cd60f085028180a0f0fc11fa77ee25de6b58a3cbbfe0f1eb8e17161e15b43feee2ae8ffb59d1e1d65fa1e1ee662be63be5f33332f7c7998e20d9fde2332223ec,0x178dae385c587856d3fbb8abafed639eb0eb13e987b98974cbe157be143c7e1b7fc1f8a315e0dafe24f85466446151857d7fb5f6b335f7dafb5f47da0dc283f41,0x119461c7726aaab2cfe7e7395752d7552aabd9271dde5dbbddb6f1e370ef06e7db719910e1fd7f9fd99f7cfe7f47cc370b0e6042c2c30161f828eeb8eef11e2b,0x23dbf2db6aaf5deeba97a4fa6963b789a0efca3f2838e3aa8e9cfce8aba1f5d69c4d3a3a54652b4aaa539ca38ea9ce56ad5ab554a75deeba95d2e9523ca4398e,0x14f4f393d0e6729caaaab08a7a7c229ea727b6727a1cd3cc71c9fa88e327a738ecf4f393d13ce4f554f55393ce3953da5a5bf2d9bbf6f9d6e759b51471d51129,0xc8c8ae91ec8f647bd91ef7a9def7bd96ef75ad77bdec8f7bdec8f7bd688dab5c0b2ea254f8453e114f8453e114f8453e1169e727a7393ce393d4e538e54f44f,0xb9345c6f29ce58b93eb4b11f677649cfe7e7395511112452447c8cb48a1c87221d2c70f914e748f647b23dec8f5748c8c8c8c8f647b23d91ec8f7b23d5d23d91,0x146d31587e8f14c5314c5316f168d9cd5b5399cdb6d56587b66ffe83696d2de38e20ac415d5cf5d7dd33939ca38eaf13b1d75a53bd250e63b96291c398ea061c7,0x51bb3ba0ce39d0b3b37bf41b6de3882b1c415882b105620ac4158a028e0fe20a478a262da98a262d1a23c5a62da98a638e298ded1a6389111e341131a0898a74,0x1d77baeebbad775d4faee97775aeeb5dd775d5da5dad1c3f5cbb4d72e5c8b972e32e5cb98ffae5cbb5ad35cb972ae5cbb5aef7bdd6bbdd6b5aef68344466efdb,0x190eab20a6726aaab2cfe7e731c38e656ad40ad5540aa002b56ad5a815b92aab04911111238224701f1c0e2fc704444441e9d38f8e09d3c70eebba55dd7576bbd,0x1cf54742c7273938fce9f9c71e521cc70ca329c747d64ab21c7e7e78589484a1e4a1944a389494c8f7b229d693a4aeedd2ddb974992a995581540df030ca30f2,0x176bb527794398c39c9ce4e3ca438e3aa98c757ce9f9964ab2cfe7e73458de53b51da00840676a53aef7490853d4ab0c942bd4c8650ca389492512939f0b67aa,0x2d4ca65855556a0592b0481112005e7cfe7cf6c3eeb7d5be03c14738738bef9c9f5195eb2adeed40af24b8ac12502e2e28220005fbe6a10b318e5f98e4f99da9,0xc42c48444443515163c221be066c7f10ebfcce21b51517eb440ca317ff88397e6710fd61e1eb0ca5156b20ef39558589066558589072120aad5ab563ca43aab5,0xaaeed6ed6ed6ed6ed6ed6ed6ed68ed3d1da36b4bad2e974bad6b4aa8aaad554b8faaa9975ad2af5555575aeeeeeed6babad6b5d5851870686ab0a30e2419c7f5,0x16cecfb71d67e5f97e400301b3c3efcb036d558f72ce598f6c76f137e4755516fc8eaa3a73f3a20e3a31d9983137e58e066bcd5555554ebfaaaaaade555555555,0x1318c65d958165688a22cda88c6319702db297656cad95b2a819994caaaaa6532994cad98c866d55531f98d9e6319518c638c6327318caa6318caac0c0d5f95,0x2d81b767440ccc66c7b1f2ce59bd540ccc66e59cb0f63db1dcb148c3aab3393bca6bca6726e4ccc0c4fd99c819fcfce63871cccc66d5a9954c655688a22cd7a2,0x59a86ad540cecfa9ba167793fa9ead5ab55ee8343624a088b6db5dbf4283740cb17e8369a951956a4326a4e64fa90cccdb53299ab6a6666db6aa603678fccc00,0x2d81b7249222d56f792ac90e89d1448cf19d2833504459d9f6cedfb741ba141b319d0333bbf41b6dd9da23674459910d5aa819eab3b6886a3cbf677a9a23a911,0x2aab9e72739551555aaab55532aaaaaaaaaaae97abd5d2f574ba5ea800db0222d81b6060badd4cd5a9dff6db3b7edb445116fe5fcb445116fe5fcb6cd2024911,0x1859f9859109471c4ad48a77bd85a47a94d6b50b27494ddb87ddba16d24766bcd5555554fafaaaaaade5555555555579f799b3d519555555559d7998e4e655555,0x80210223b4c676ebbdd752811e1f293d4a308eac7c3e57523a2512fcbf2887dfd216444794794446d46d1f9db79c71d1077e51f945440fea3aa8e38fcfce948f,0x37dedb5e5b4fbfdf7b5bff7bc57b77bbdbbef6aaf77ded3ded12897e5f93fbefc9fbf443f3e9e5220e8da3a36a20e8838e3b544417e827d147551d39f9d11129,0x1045801880de0e98d80772078cbff182f7710c7fdf3960859d9f34fed01fa01f77deefbddeddedbcb65f797bbedcffbcb77df7dedb4c0fb69f9f66efdb5bbef,0x1082789ca8a8dd2e6665151ba8dcce41b720d45a8b516a2c7c4c0d8e055b82e1303f2df97756ada01f6d4751db6f9d39d1b3fbdff71d6fc18e83a183f3f7edf9,0x75ad752e85b7ee9751bdef7bb77516a37ba03f51516a37bb51bddbbddfe17bc75bf06d3f7bbe1f7e5a8a8b77bb046f77e41130bf7b9fdf7e5a8a8b047f0045f9,0x2fdacdb6f76b76b76b76b76b5bb5addaddad269a7d26906fa6b49ad3d269a7d6b4f3a57d4446cc3cbbf975f647e847cc3f5ad36bed65f6b37ad7777776b5d7a,0x51e5b4ba2da236d46d468dada5d168888acc888dab6ef437e67e5111b5ba2b745bd275e7af3a4ea69b74dbd4688da346c79a9f6857d09fbc4f13683ff1277ed6,0x58e83a6283a637b41d07c4883b1e80e98d01d3163a62b3fc778ec83a0e98a0e98b63b446d1a36fc9abf687fd0efbc4f136867f1217f7745dd16db6d11bca3ca3,0x1d91112f1d1107bc768c7b3ba0ced87db61f6d8763b1f11c158e23e20ac415882b1050fb02b6c47bda0e83a25f441d8eda3a62da3a62c74c5b4778bd876dd907,0xf575efa9d3b2dd96ebeb9eecfb7b6ef7bdeded115fa3bdb453edd0688fddfb3db67b6cdb6ef6889fd1f7c13be08d3be0dedb6db3bda225f474128234443ef66d,0xa31f6f728c3fee522ff56d5b6dbdca016dca45bf7b6dae26db5a0daae1f6d5b56da36aa9b546d53b6ad11b6dcb372ef6decf67b36dbeaeeaeeaeeaeeaeeaeeae,0xded0d89285edb6d5afba0e81981fad1fa141bda86c9a951956a4326a4e64fa90cdb467eddedb56dab56aaaadb6db6db6adb82bed80b36bf016827eadab6db6db,0x1be85eddeda39f6e819b477f41b36cf66d22fd0db66db6ef77d9ef63da644350f6eaa067aacededb6db3bddfaaf61c0d435070d540cecfa9bdb6db67ab56ad57b,0x2ddfb36dbbddf087ef6d101ed6f6db6d9deef47bf7b7403837b6db6cc380f6870a17bbd20fded1afba090fd1bfbd922fec880f68f6d0a01c03850bddeef3241f,0xc329fbc43888cc89004439044660ffbe8960861b6ef6decdb6ddf7b63e59bdb66efbdb961ededb31e3c78fbd99cdedcb33972f67b5ed98f30f30f30f35eda3ff,0x15a5679d4a38ea521c71c71c71c71c71d4a4f393e94727d28ea5279d4a582074105a54020110a2080444022ab16ffc85c88cc38fe08880440200088040187fb8,0x34a44fa527e7d29527d293f3e94a93e954a393d2949f4a393d3d293e94727a7a5279d4a3a949f3cea5382075292083a51a081d4ad45040d4a582075292dfc10,0x144444444d95a8b516ca4fcf]) (by decide +kernel)) (A (f8 n27d8_1 (GX 665 n27m (Y n27a 181 1024 [0x577babe0b868b868b868b868b868b86855c55dfaefd71df5ddffdae5cb97444ba225d7a1ae2ea86b8effe5ddae6aeed77fdae88abe0345cb868b90d776b91bae,0x15c345c345c34fff5cdfd76995d7ff7fffaedbf5cbbf5cd5cb8b315cd332e98f1e62b92e1c75df975eb9abaf5dfdeb9b312689a1a2e5c34bd76995d7aeee63c7,0x52908729df0f09c7844c07709b3074d5fd5efc5e13f775d0d54e9abfed7e2f09ff7b7709fbfdbf8aba4262f098bba424242764d16ba65261315c345c345c34,0x5b6f528865cdeda5e1b9553a6ad4e3fe1a0777b7fbaafd5eaa74d5a9c7fe65f77b7ff5b757b7fbf997fb97b77d46f2e5be9bea63d37d37d37d37d15d2efba237,0xbdcdd07bceb8e958ee7dc4eba2ffd5f8ffabf7c4cfb57fdb8ffeddf13b4fdfedfdee76b88bd0dced69087f2d5f9ceebfeeff73bdbfefb2df52ae9ddfdcf66f,0x665ccb99732e22af857c2be1d37d27522a5cf73ed44ac765226c5226c77acc48a6546754fdd5fd958a753feafecac7b2ae0ee4ee6541dc917120fe7519d1d8b7,0x174d5fd5ef43fcdd76d0f6d0e9abfed7a1fedecdd603f7fb7eb488aba4221c24262f09090909dfbaba03add835e17e2f8b826ab01fbbae878b826ab01ff7b1df,0x1554c7f755fad33538ffabf728aa98ffd6dd699a9c7ff6eff7fb7eb8872f6e63d5e5cdf516fa6fa6fa6fa6fa6fa2ba0bfdf0f097b6869906fb953a2374cc77b68,0x1dbafcbade620a8930e3975227644a32442eabb04ac152a05ca641b9dea948a8a662a3467aa33d113a2275d9bdb6f529d96fa044358ba7731a8a643a43bfb994,0x7f6eaffb71ffdbbfdfb7fda71ef46ffbbfddffdffdf65beb7a049acd7ba8cc23e677793551bee214d57a33fbaafd7e2bc5edb0a90c0e395e28cd6f4d6c44ffa,0x23ade8dff77fbbffbffb72f6dee76d1d5341de6e2f4109fddfddfddbddfddedd97fe7973bf2d7075bd1bbbcbe607f09ef55b6981d53115bfe6eafeafc7fd5eb7,0x1bff57e3feafdb7f6ff7ffb71ffdbbfdfb7ff9e5cefcb5c1d6f46ffbbfddffdffdeab6d303aa6a2b7fcdd5fd5f8ffabd6ffb757fdb8ffeddfefdbffcf315f23e,0x21034a0079826c24f9818450b9b2f1cdf7f9b9b9ba0b993e69042f8285e85fb9a4b05f960a5cc5046fb3016e6cc228450b983de04e5edbdceda3aa6c3b6fe6fe,0x1b5528dca5ca5ca6951b38d90b30b3e60e730b30b9b3a321ce7cd9d19cfd0b6eb0525b99b70b1be166167cd9859bc285e84ef31411be7d6e6cc2cc2285d684a0f,0x10a5cc5046fb3216e6cc228450ba0b98a0f081a5803ccdc54ec30ec3c1e96d2da5b496971ae52571a5c6971a5c697172971c5b33ab5ca5720da47d4ad40b48fa9,0x6538c5545e7db4d29f126ad864e9cedcf9ce1989a9b9fb9f973e22af2e7c45519a608a127cc0c2285cd2a9d895e64e8f0b9b9b9b993e69042f8284de692c1356,0x2ece9ceda72654dc5b46db8a77fe478ffabc3b94716f633638ca0dcb6f980639f9663e60373b1e74e9c331f98f4c6345e76cef4e198d318e7188b8caeab8938c,0x16a2edfff3198ff31fe63fcc7f98ff31fe6379e3198d40044c6639cc69f89cc663a7f5a6d3fabfeaf48d48d9c98c648c721837fb346ff6ff61a91a9ed4c78863,0xb46c548c30cda713461a919b4da1a919b4da1a919b4da1a968cd1ad358d6a717168c8dae2e25188b8b4622e2d18ae2d196b0e2518ae2d19630e2519ac66b1917,0xcf89355a193a73b67ce71444d5cb9f1157973e22aa73f738cd3116b0fb0d6772247bffffe47b98d3e044c68b031a7a0c6d968d69ad91a968d8a91a968d8a91a9,0x67ed67e60620c94fb4a12ab29f973e2624f29e53e54275a4eb419cbd34a794f29d693aab554510d9de9c511a66b9cc7fce31a3312ae24e32538c556cf6b4d2,0xf8ecef8ba708f1d9df177c5df1bd4159b829db6c6c53a1ed6f49a31683241e31683314ed9de9c3e7848cae180686031570c0078601e18b4193d70c04fdacfcc0,0x7c6bda436fe35ea61568ab414b4aeb4f0e0e1e52ab9b9c7e5fe0f273c5ca9810f5c8afc01d69adeb4d769e28a7b6fdbfdadbfdbf7bfdbfd9d0b87885c1df174a,0x1f752441d2441d3940a65696d25a5b49691653e1a727e97af2ac58df65caac07fc4fd4c2b915f803b15edbf135e2bca2afaf7b6fc55ef26abdf5e58bc6bda40a,0x19fbd32b234cdcfdcfdaac9558a0ab255193ced303eaf769435e19d0d7436586d961d2c3a5874b0e961d25619696183a4594b696d35a0a7aa56906d99d78014a3,0x2ddecbf77abe3b94266f74b65f294ca032269d8b04c0c9b9ff4e9d7cdef55504673de4da62681e76cf7e6aaa40064c932af6aab03aae72664aaf499d939db9f3,0x6076dea109893135e4d7935e4d7935e4d7935f99302a48049b39c99471393134eac3a58782026ed49b39fffd9bfa7314ffd89a9be90644d3bc4d0efc589deda3,0x34b0e961d2c3a5ac352c52c37bf4a981efd2dbdb4da2d69b4da499b4da6b65b4b5b36a7bf4a36e6829d9b7f874ad805949499b4ac80594b696d2da5b4b5d331,0x555aab9c9992abd265a9ced9f39fbd331a34ddaac9558e0ab2554e7ee7193ced3116ded779f81ac23791514112688de4ca20224c8b82650c1336586d961d2c3,0x338be20c8be20c8254ea78071012a75383a0aa953a9a27da442854fb787335170281ef4ddcecd6de142a728a9d55ba6518673b67bf35552803265ae726bd57b5,0x39c94b902abdacf6a866a120bcf4fde9bb9e14c4851d9c1cc1ccfe07e89d654613cc734985eb37a8a14219bcce73941c82f5044e2f88322f88339bcce78322f8,0x64f6af1db083582507d04b284bc903205b2f20e720c818483983982d9da0e202f4ef3b0eb53b677b39d4d10e5a4fb0c41a310b5b66f339de2aec3109ed519bc,0x7f2ff0721c872c9b20f907c8b22a4597e072d3d79e360bf41f5060d05a0b5c96bdb7c153c03b7dbb7de3dfdbed92a606ecddbef36fedf81f6fc0f9c83207b5,0x253c52aa0a79281fb7f54c2a43f2bf7bf3987ea88b30592213610b084bfe1a720a82a938952a031becb21c872c9b20f907cbb91f9165d81de1c1c3ca5573738,0x83983d02590213c74109e14084084ee4425910db83384a081c6fb4aad6cbbd45b6356d456f3eaef2f97090f74ae9f3e7ddeddedd2c265f79dbca6b78ff0d6aa0,0xd48cc66d8df30b0e659932faa68aa1a8a08cdb1be6161cc894648819805a0a6f2291405e82c0c91229fbc4c884407d04aebcf1563aacf182cd10b6be5416710,0xa737d2fb68fde757f3d7c5655f8fd6fff9d5fdebe2b2afc4bfdfbdff59f59f59f59f75199d765862b7d77accbe2b0e77b0e77e7518736161ade64cbea9a2dc0,0x78ca840ab7d6f94128a1f4c02825e9beb3a97dd6651cd62b13b95b0b016c398b7cfacd2247062c39d461cc0bcea67d66174168d4cfacc1e81cf57c97ccabce37,0x66a35f2b7fb046fcfbd8beb7fd96ec32ac256c52519942edb2c3337cd95985d9a199d1619561ccb4d5199dfa77e6e44680ab7d6f942db95e69814206444ff4ff,0x328d92915948aca77082f8be86aa8417c5f46aa7b1af6372f128defcd6ee98d0be8d5507360e6e5e251bdf9addd31a2d4a9f4da36fa4ea21cc07cbeaca92b05,0xf1f5c6aae1f8f8dbaede91f4dbea5fd5d2cbc6db7af3d71ba71f1f1f1b7b37a47d36fa97f57585e36dbd79eb8dd38f8f8f8db2d45f46dcaa73e62bc3c57876c,0xf7efc74e4595ed3144efcbf7efc74e459b5df08bbf7efdcbd942c23e91f5abd2c7cf9a8f1f4da8f1f5e78fae3ebcf9e3eb8faf3d71b7e7ae36efe36cabf8f8fa,0x68944a25125f00c410dd010446a018b2bd1288b680620032008014300c59b41e8820010408013d12a46575d18a8223562411e2408cae4e33a1ae8c746501bb97,0x35fd6c4391644dd8f722f636044b10e445e267c3e045cc56bb5c2df76f5a46e1b84c91edc3ea8808948dc25e276970e457091955b80d5074707232abd828d507,0x1234b88a16281cc508b1feb7d46d5d412ec7fae7ac00717504bd1ee022e82b53d41e80117b12dcee044117c1e8d48d119f24408cf81375035024ca2b5af9137d,0x65ba3a08fabe096ec20d84a9d8049a456b5c396fb5fd6c421cb7824c6e0896210e41c0622169407258b4022ee2b5da28df76f5a462865092a28225231406888,0xa316576d76f5572f133e1f7523166cdd9bd5b1789da16b6a2e47adf51b57a04b8e192bc89347a0226200011781ecc291224489104220d3109582a48123008bd8,0x5731e14607856d1e1ae30c8c619c467119c467119c60503627119211b619a32981a334668c8906ec378761861b10ce75236d728c1912aec07df389e26546aea,0x951f08e02afe174107afd48c5989b89bd5881c0c1b8b1176ea462cb4db4deab40d140db568a5a9b4118c8c64683846323191f7d42bb8ee8d3808d1e1dfc2bf0,0x2451a7411a4008f1b001751c68c8e35b871d76b46d789b89b89b89bc70386e2c5c7b35a36bb4db4db4db4de345436d5ae32d4dc1d48db8a03b4157805469c8,0x35cafe019ec0abe81f234910f9ba863e7016ac89ae1914900ae80c88bc4ed18f5f85aae12f05c2ab029bc2e12f13b4b8722b853e0e24286046d46d4644d70bc8,0x1765f050fc54fc54fd2ee4abe637d960a626e26f67cfa82969b69bd9f3ea5ab9aa8db073315ad880f01d0af87aad7afea0f2807f0f55af5fd4f140396ac7b001c,0x958315ccb28742b768bd0425ae95d6bad75ae95df93e74aecbfe1c1de2edeb99650fba8b9c3a8daebcebce95daeecb1d9f427c5df177c5df177c5df177c5df1,0x7f7ef7fe1c1c895851ad880f01d0a82989b89bd588a01c14b4db4deab4500e5af87073bc158415ccb28742a0a626e26f5622807052d36d37aad140396be1c1de,0x27d0dc9539abfabf1ff1fadff5aa22d5ff6e3fe7eb7fed57c8fdfedff1caedcbd87ad04456a6cd96e4a9cd5fcf71ff07f63efcdac45abfbdc7fdeec7dfb6b7c8,0x1e3edfbbfab5d12ad96e4a9cd575e77b76bba3e75c6bb6a75b213e2ef8bbe2ef8bae78b8ef8bbe2ef8bb2fdf4bde3ed745f8297])) (by decide +kernel)) (f8 n27d8_2 (Y n27h 181 1024 [0x16aac11fc0116f685023842a2a150842a1b85e8212e3f81d6058cf842134bf81c721084ebfa8421003155a0218880c7421d04f47e0847d560842108421084301,0x84ad55a2225d009705c1702a81442679fc2018000180a2b7ba8b05ee005ee00482ac801deec17b800defef78e3e0004101aab77bb05ee00197fbdd46f8001040,0x3d5dd4e87e8fa4a577523aee8e3a474b68e91dca749ea749ea53d4a7a91d23a5b4748ef296646d5a99425c4ad71356ad5555a23320f328412b556d1199079942,0x40cc66d1181078340ea687f403c0883c7a0198cd11107441d8e89d0ea930ee52e47324744a34cb394b9729ef538871c7c439c39c3aa58ea3b4a47691d7747eae,0x14f529ea4e49c91fd4f47a58100da011140c0a00806028b4023510180e40e406018c0c4dbc4c0cc05036a6603014599a881a23020f0741a4ecb6812c04496964,0x23c7a743d52817d2891e3d23c7a7bd4a59f390e597eaefce1e70f54b1ea734a4e7f9c9eaeeaeeaeeaeea74bbbdd252bba9eaeeae44a2478f48f1e9d27a9d27a9,0x14eb36db6db6d99b6aaaad5ab6a66adb6ad5b56ad55b556d5aab56db318c6ebd3ebd356d5aab6db318c6d3ebd3eb56d5aab37590689bad03447a20f63d1288d26,0xa4748e96db6d5b6d99b68d5b6db6db673edb6db6dacdf6db6dab6d5b6db6db73e040b4f8275baf4faf4db6db6db6cb593ac5ac9d6d3ebd3eb6db6db2d69f02d6,0x475498754b91d523a552aa972a9ef52a38e3de1d4751d52a3e8754aa475548ebba3f57757753a1fa3e9295dd48ebba38e91d23a474e93d4e93d4a7a94f523a47,0x10281c8140aa05555bca0550281555540a05555503cfbcc19e3c1d0697aba02833d659540aaaacebcc070f0681d5d2f40a03947aa8155573ce1e70e641d8ea94,0x5ac964b2bcab2592c9564aab2555939499b3d51baba9765a5555592ac9ca4cc7273697b2d4baaaaab2559679c9ce60bc06aa04550302802028145541795406,0x1d6b5ad6b5ad275ad6b49d275ad275ad6b49d275a4e87a749d2749d253a4a749d2749d693ad25ca4dc964e4b23495595fc955aca4aaaaacefd5555564b292d3f,0x17dee97bd7deaf57af7777777777775bbbdd6eef7777777777777bdef47a20fd6913ad34eb43d3ad192f29448f48f4eba954721cf2a8e1e70f54eb5ad34a551c9,0x10741a1fdee81d00fef41d3747eeeeee83bb81a077baddd003bb81bbbbbbdef7adb6db6db666de7b6dab56ad7bdeb56adab56aba6aadab556bd7d7dcfee7f7ba,0x1eeeeeb777badddeeeeeeeeeeeeef7bdebc81e40de5008f2c1a028020180f2f207979018000181de81519519e5500c60281aa53300152a32a0747f478150feaa,0x3d91d2749d2749d27a9d27a94f529ea749d26453a4b6de9ab6db336d1b6db6db6df7bd6db6b57db6db6adb56db6df5f5f53a9dee9f7ba7debef5f5f5eeeeeeee,0x5214b9441fbb722776e69ddb9ca776e32503fa5123d2e53ad252df9c872d7f57be739387aa776eddb9a52747ce4f647b23d91ec8f53a91ec8e929d48c8e93d91,0x14a31bf498090993dea52ef990cb67d5ff802102a58542d293abe74fccacfd3d5dd5c00841d4e83d0e9295dd4f577570521485214e93d4e93d4a7a94f52148521,0x702e42909b1fc4e390a411082105214842f5811508478085fac17421d04f47e0847e821485c85214a9bf0a4210840108f080206144a05a7415484132505fa09f,0x581c302c2c050e1b03603022181b03870dc4442c3858710d6181b6c1100e8351d8d000d81c436db0440340ec6a3a00360710c78f1e3c2811d290dc2f410f713a,0x5b336d96fb6db56d5ab56db56adab56d55b55d9b6d5aab6adb6745bef9d18e7fd7a7d7a6adab556db719cccfc6751ffa7d7a7d6adab55719ce8c674fff008038,0x31f30dc2f41ee6b3a10a6620421040180b0fc14870e222f0d621e42e438887918e21ac2c442c842c35888871111100855119f06fa3e69e20e830602db6d5555b,0x10dc2f41ee6b3a10e6042a150c0543f04653c4026306201300ab8a2c17080602e058a002e6283145e3135878b8e233221601f5fe7dfb59dcd7df26627df05f03e,0x586e17a0f7359d08730217e42c30161f82fcae25d71df2fbdf97578b7baaaae2e2aaae2e2ac5e365585c5c5885cc588585faff3efdacee6befb33ef97e5fa3e5,0x3986084e08030161f8272e1ae98eef2f8eede3bdde2437eb898acf0fbf38cbff1df17de16ffdf7b5878b8e2f8cbf221c3faff3efdacee6befb33efa3adf3fa3e,0x150c0641f8273c3013183018055c60b80c05c0b14005cc501a2f179ac3c5c70b18b91120b1200faff3efdacee6befb3f30df7d9ff03e8f986e17a0f7359d084e,0x6498e4f258eeab8e5253197195fe2a9b314d115285c7f7c54af1961e2e19c1963170d112897d2f9f7ed67735f7d99f7d9ff2fd1f48320bd07b9ace84398109c1,0x397ef71deee5b3d733f15cb1b198fe3cf8bc6cd6358b8e21e638870febfcfbf6b3b9afbbf6773efb3fe7f47cc370f741ee6b3a10f733a10f43d0c07a1f83d786,0x8405c0b140aa2f0f2d61e2e385878b8e21601f5fe7dfb59dcd7ddfa5b3b92df7c17c0fa3e61b87ba0f7359d0ee0f73767421e840180f43f07af12f9f8ef97def,0x6172fa5ed61e2e38be32fc8870febfcfbf6b3b9afbbf6773ef93e7f47cc370f741ee6b3a10e6043d0f4301e87e0f5e2013181e4b01e7183bdc60b80c0d6058a0,0x41f5fe7dfb59dcd7df37ffcc8ebff7c17c0fa3e61b85e83dcd67421337f98a47c2108200c0587e0d7b7586ba63bbcbe3bf7b8ef772c8b898ae587e333fc69097,0x723bffdf221f3fa3e61b85e83dcd67433442677f268e293f0868058602c3f0683c40263065e0bf00ab8c170180b8162800b98a0be2f1b35878b8e21e638858,0x21cc087303815c35d31dde5f7bf1ddbc77bb3e3e7bfd7196fe2b3c7e678cd7f1bbe2f1b3bcb0f1736d9c5ebdb43cdb36710e1fd7f9f7ed67735f4caf9c0fe4ca,0x21000000017b82f7045e00c00bdc1f5fe05c00bdc01b8417065f2f97cbae63cc5ccdb32f999997be29f5fc5cc0b01998b175c8ccdb2323332223eccfbeccfb3e,0x20606ef76d40eeb76005ee0036d81deefa0d5fb7d0017b800d81b6ddeef40edf57e8017b800d81b6c78f1e3ddf00c97ef9988006600180c028dc000000600000,0x170b18b910b00faff3efdacee6bef9c1fe6479ffbe0be07d1f30dc2f41ee6b3a1099ffcc52be1084100602c3f05bdaeea07760b82e05018010181b05d81b01800,0xdf2fdcc363f99997bcb64b60fccca0422f1991199111f667df667d9f607581c7381cc53bf810fcf0c04c60780c6055c60b80c05c0b14005cc505f178bdac3c5c,0x1c73f7c17c0fa3e61b85e83dcd674217398e42108200c0587e08fcbe5f2f97798f3332f73ebf8b8b998b17c85c8c56ff9111f667df667d9f073021cc0e072f97c,0x210e827a21084370e8210850210854ff843558211ef10098c180c02ae28b05c2018c030170ca04c7f1785dbed61e2e388cc8890589007d7f9f7ed67735f7c56c,0x3119f060c058f107418372efe1cd043a0e327f084320dcdbf87038e4210850af8509f84210417b85110842d34f8602160fe177baeffbfac704325151f8211fd,0xbbdeea9afef178613f777baf1fbb595e4dfd7f99d1bdd2e441b85c67bdd2e4517718b10b18e222517c8c8885185880a017bc2c442a63f8888bc4444447d1f3e7,0x72f99887ff10efe60580bdf0d998d36fe46630bfc8885e7f788cc88c88fb33efb33ecf839810e60702003be1a404963b82e92049dc0ef80c7705eea377705c17,0x1ecc3abdef7bdc03ccc496325fbe3cccc43ff8877ef7c447331a6ffc8cc61bf9110bd7ef1199111f667df667d9f073021cc0e0700f317313302ccc49665f7cccc,0xde6ad5aaaabcf466cf5465cf095aab672331c9cca704ad55e79c875e321af2a2995cade5982de982cc1660aaabd5dd5dd5dd5dd5dd5dd5dd5c9d4e9bb2dd5ea7,0x1eeeeeeeeeeeeeeeeeeef7bdedf1486bca8a6572b796296f452c52c52aaaa67a679b3c79973e5962956290e438c70f329c3d629562b3ce439991b56a65096f2b5,0xb6efbdcca6bff32a49fb747f329bdb66efbdcd12f7f34557fb37ff345bdb67346654d1503ee59e5b56a1284aa95abcb56ad5557aabafb2dd96e85d5eaf5eeeee,0x64156433ce1e728990ca288a2672e4d88c86c4a26318c651328a22219079a59259144c644444320f30f41e8a263222223bef6db67cfdb37f77b6f677b67b6cdb,0x7abbabbabbabbabbabbab93a9d3765babd4fd3babdef7bd5135e328ade590572b796416f482c82c82aaaa8e7decf3678f32e7cb2c82ac8289d78e31c3cca70f5,0x1438c70f329c3d4e553b3ce439991b56a65096f56bb356ad5555e7a3367aa32e784ad55b39198e4e6538256aaf3ce43af321af54532b95bd5176bd4ca65555eae,0x13879ca8e55d5dd5dd5dd5dd5dd5dd5dd5dbbbbbae7777739eeeeeeeeeeeeeaaef7aabb7990d7aa2995cadea8bb5ea6532aaaa67a679b3c79973e5973d573d0e,0x1ddddddddddddef7bd72cf2dab50942554ad5e5ab56aaabd55d7d96ecb742eaf57af777777777777777777777777bdef5e5107bca23c8f72e47aa390e795472a,0xa756adad5ab5555eebbaeebbaeebbaeebbad775dd775dd775dd775dd6b5a77dedb6e59b43f77bbdb683f7deef77b6dbedfd7d96ecb75575f6febdddddddddddd,0x7bad775dd775dd775dd775dd6b5a6d33699b5b5b5b4ce5c99399399b5398c63193993f75dd775dd775dd775dd6bbaeebbaeebbaeebbaeeb5ad31edadab509425,0x553cb7954efd9edb3db66db6f3b6d7bbde6f7f44687fe894bfb383ff44fe8957d13cbdb6db66d11b6d8f6d27ddeef6da3fdf7bbddedb6fbaeebbaeebbaeebba,0x5df7b6db966d37df6febecb765baabaef6decf67b36dbbdb77bb3ddddddddddddddddddef7bdddddddbddef37bbdb796cf2fb697eef77aabdaa79]) (by decide +kernel))))
  have e8:189 = n27d8.length:=by decide +kernel
  have f9:=S n27cfg (nx:=n27x8) q8 e8 rfl
  have q9:L n27T 9 n27d9:=(f9 n27d9 (G 665 n27g (Y n27j 181 1024 [0x160c183061a7891a9d27d87739d893f93f93ee5672bbcfb277a7138d1a91068d9c41a367b4346ce9c30db53bd6d3e3772b3acec546ef3f3b89c6cf2e71b3cb67,0x65bfa102a8df8f13e2557cf07eed1a3d2ecacfdd959fbbb5ebb2bebb49da7eecacfdd959fbb2b3f7657a102396a3d0ec410ec6ee9dc6e9be9be9be9be8c1830,0x5355b0db4a8d18db5e12d30a94cacaad852d69f61615a18adad566e2d30cbb4c3b2d30f969874551a940f1af2d5bc5b3209f0f87c3e1f7bd02a8df896996955,0x8d1a35359593961a36d269634f8d4caa6b4b151a9cfa6e123539691a9ec48d4fc48db1a3416bd6bcc2c2c2373b637c9529c72afc384b84d56c36d2aafc6c4ec,0x75624f2e75a9a58938938824fa09a0d4e89e88f44c41131a9a531ba15392a99ce89e88d1a69c933b49da74394a3469a724f24e49d0e528d18d1a996a69bb5a,0x1dd3b97ec5f36e26f96e5d36e5eb3060c183060c182674ce2799799093e53e53ef3ef3eae77a127d123671a9d27f3ccad6424e9d3656a79fdcace5779f9dd76,0x3d0f7be5b17ab9763d5cb7f43e5b162796313cf07eefc97e0852eca5d95e8b5ebb4ed83e1fbbd5cfddcb9fbb127eefc9fbb111e45db2330184c8430584c8bc6,0x1cd5894e78865378410412ab61b697562190c214611be61569958acd566c257559bacdab5630ad6d2d58c28cb08ac618a1bc5630c5947bec661b78a3eec49fe8,0x3a141b2db5e289e37ad7aeca14bb755b572d28b634b96944618496948a5bcd25af10cb6f18cde4ac222b158c263b676cc96b76ed98ad9d569756c3b784d5eac4,0x13b12710ec49fcf3c9fdcace5779f9f573cb9e5ce24eac9f413496947bc4f19ec8103cce6d0a1428f7a028e356e04f6adc790144053609b04f09b3c80a6c71b04,0x377e67762233b34dad26d1dda12d1a8dba7735d8d66dc4dcef7349b7b4c183060c18306099d33887739d893daf2d79e5a9f79f79cd569de849f448d9c6a749c4,0x9b8d9e99dbbb4a96d4feab559a0292d77696cc366c7b4bceda54053c2e9bc36db3349bcceda5f25f86d369aa419dd899dda96d9dd959fcfa33d5e7772f3bb133,0x6d647768ece72c8ef23b4c4cb2113b47795ac8e4ef2cb2cb4106a6344d135626ad30824fa65532a9cfa7abca5a72f2113132f13f321134052ddb3658c56ccdd6,0x3b1c6c395959e13428a636850694bb2852ef57a1497a1413429e685044c44cdf6b471b5a1158209693381932d5933898e164ce4e4d964ed1de477927abcb2113,0x4ace9eb5573958fcb9cacf2e72b3f44fe96a0b5e296bc6fb18cde3a58e864081e73b6850a147bd01470bc33868dbcc8338f202880a6c2edb61ccde34db679014,0xb0f9bb0e89a53d334e6b226657559959fd56a8e3983060c183060c125672a99d39cee7ce7f279ff27caeaa77a7a7c5b42a92b3ac0c54aa749c44cace22656761,0x257d6edacb0c7ed95f254b6a7eabd52534562cd4b59356929cfdcac5efe2ceec36d29adfcdd336d2d79856162b6bcc2226c2a6b26c3d19956196698659a61f37,0x9da1a2a6933592c9a3bd567aad372bba7be4b3be5aacf546b7cb74c9b42ba47d6262a54ae9aae8479ad47e3eb3327cd1f612b1f966a3f2cd47fcde3fe6f1f8b,0x2fdf48bdfc59dfccca47e3e50d6fe6f3f76227a66a7327a66c3a669fb66c32dce59ad33966b4cfcdf4cfcdf4cf42a9952a9e99c7d644ccaeab32b3e27447fa0e,0x1351bc3d5bc97e1e8c93b1f2da1f0da1fada1eeda1f8da4bd25e9e69e691652ddb593e9b3d27d0667cb69771f291f291fd338fe894d69166a5ac9a979948fc7f4,0x11a56938854b9c42a5cf68a973a80c55a9e7ca2b3952a7e7f3c28496568346cb468dd0e0631d8fe63edb41a37496bcb4b6cda5b22d2db26d068dd3c2f1bc3d9bc,0x1bb2b3f3893cfcfe4f3f3b84793846e32104ca5ee9ddc4bde5ef96f2f7973ec2b64fb82152e7dc6498a96181819b9b82141824fb9b9b9b92fc2bc2a595a14367,0x36a7b53c54de5a9ed4e80a3de77e40d903c3e1f0fbdefb353becd4e6a735387e5f44f77c7c7c7c7c7c7c7c6f4f5a07e7d03f389d13a9edd13da0fcea0b07e79f,0xdbb6c2c32f3b6e3c9529c74f2e77d9dce776a5ab27619f39fdc7c7c7c7c7c7c7c6f4f452d4e37d6a776184b4ac9d636541ad2b27566aaab9caeaa7976a743d84,0xe52e7969cfabca5cf94e9cf971f1f1f1f1f1f1f188f52deb4963671b2f49c4969da972e7509a5da9e7d32b3954e7e7972e743984973f93c56de4b9e5cfe3b71e,0xf1f1bd3d685044e93aa2c9d27b482750dbd6a79f413e81f9c6e93a1ac2693e93c58de693e93b84dc26e1c38709882272d3969b89699c9ccb4e5cee32973e424b,0x185e85090b10a12162156a16214a2342ed153f0b2a51585cf95e7854b9652afc3de77e41990207a0ad2d4081ef412d3a4fa3ed33a674cefb4cfee3e3e3e3e3e3,0x1468536420991e8dba774259086dc4df2dcda6dd0769f615b27dc10a127dcd59485b4fb9b844e277050609388506093b90db9b9b9e152ca431a5f85690b1a50d,0x179df84f147ddddddbdec183060c183060fb4ce7739dcefbf279f0fcf3fe4fbd3d681f9f40fcfe744fe744f683f3f81f9e7eefc9e7e7f279f9cacfce223c8e56,0x2c2c27ab676d106f254a71cc183060c183060fb4ce7739dcf6aab9ed7969f79cef4f452d4e37d6a71159388ac9d59aaaae72baa9f573da9e5cf6a712d4eabf0f,0xb060c183060c1224e8bb267f1312713ccb2127459b29f79d37a127d5bd6891b38d4e93f9e2768412751584b53cfa65672a9cfcfab9e5cf2e71271049d57e2ddb,0x2773befc9df7bcef4f5a14d92d9f64b67b4827d9eb53cfa09f40fcfb27d27d93e938dd271134a673323451844c4455844cf664d29a26c8932672726db2688b30,0x25764a953fb218192e7dc10a0c0c0c0cf2595b9b9e1419ab9f73737373cf0af0af0a431a5f852afc3de77e13c51e537f6fe7bd83060c183060c34413e9e24ee7,0x129e17ade222d9ab129c1fcc49ff3a33f25f883b6c4796c47b3232191c6cbcf11ecf32f3ccbcf3cf34286ec8d2b4d9f0a309b67c284d9b451b0db3e156b667ca,0x72f07eeeec49ff27eef2cb2cbd2d7a5aad851d661d12eaaddb0feaaab9fcf40fe7a07f313a33549ba2ab9fcfa3340525af4d2dce6cd5894e0fe7ab9f97d19a0,0x19fbbbb3b9a7c49f8b9a7fc9fbbf25f884345947bec6278a3eefa2ec4e87bca5d94bb2bd16bd76a3b7aefa1f2d8bcb2b1e477e0fddddeae7e5f43e5b17965633b,0x1417679309d176b232a6dd1776bd76a437aefa102096525af6d2dcf6f326d2fd76567cacfddddb56d3fab9f5c5a7e5f42041e14f0be6f1126f1acde7aecacf95,0xae0ce27dc26d06a50c374d85fb6c44db61aedb11069f3b58ec68b5b64fec71b1096d10244da207a42cf385bc90378f96d27c3e82ecacfdd959fbb2bebb2a1f,0x19f2222339b41a9530dd0e76d06a52c3743898c9649992363fd8f96d0f163c1a7d2b6495a7cef69f491a7d056d06bcac37470be3387419c328ce1cd69f6a99a96,0x39e85152a54a969528c464ca9422768a379b32a53095d566567f55aa38e2b1f0e070381c0e07259454a2a54b7d3e888aee54adcadca4cadcacfa0a9f28aeabc,0x94611be6112d276984fb6ceda46d6eddb3aabd56657549723b8bcb24eab6161d5da96ac4a73cef28bcb24eab616112d796986da5cb2cb2d132a9e99c7d65356,0xb0aaecacaad874cede96eddb3aabd567a6ab34051c2face1d16aad8587576a5da61b695014d86036c451aab616112d796986da5d8e36214d1623d2d569b088ac,0x12be4f9454a9ff2d79e5a0e070381c9657857856adf4fa7d3e88bc2bcf0ac8a459b2561568af3cb5e5a2bc2bcf0a227218a4052d79874b5eb4c29b330e96bc25a,0x9a969cbf47e3f2ed9a9694e7ee562f7f13f3d1f8ff96f7f33b694d6fe6fb32d996850df0695a79e1466365e14265b2d6cb595a519ad78279e79e79b3ccbcf32,0x18bcb24ca6af4972d7e476f397cb62f2c9328269e4b5e7797a2ec7965965165506657d1f291f335bd1f13d6edaca92d9f4671fb657c952ab2abd55573e94d158b,0xcb2bc2bc2847d3e9f4fa7d3e888eca3bf3c2bc2bcc84f3228eca3b28eca3bf0a2210ad1027a092d283744defb189e296bcab37ad207a08b8b401f401f7bdf2d,0x95dfcde3f1ff374f7f1677f3559ea8d6fe6fa1434ec695a1deccb665e0996cd9b36087768af0ab477908265e79e79b3c2a773e5152a7cef2f3ccbcf3cf0381c,0x2226ac26ac447184d332a563fa4b4aa654aa73fd1a671f391b3618fb0acaa8d995d566567cac7e3fd02741c76868a9a966a3f1f96693352d64d4bd567aad37,0x152591d6b48336ae186d5cb411b57ab970ab6af5622fcdabd5ba4c25ad5c06d69036d5be4dab70d8456d84f1c16104f158610410c1610445584b4228cd69c06,0xe85cb0d2dd86abeda2aac67b08af309695874b1d0d695d64d9ad08208208ac11587f31f4c5b32b8c933240c54f369f2e18aab2d3e8fb0861b2a8c25a3758dc6,0x11a54acf9454a4bd86cfe83741a8d2861be685742ba15d0ae92ca1a50d29c141c0e070381c0e070392d2b4286a74f13e149291764949292515495293e1444e0a,0x3769529c7148fc7f479a4c59a96b26a5e76d2948fc7f47ee98bdfc59dfcceda535ba771a3526830d1a50d2841ba23d0ea61b68a1a55a1ba23d3232995b6c9006,0x1f15f15f3df2fc352352e3cabf0e12e12aae3caa57de786a46a767957e36276255767954af91a39fbb291f8f948b4a0cd863ec36edacab8d99fed2dcf4d520,0xa5c25c25c2744954f891a91a9d89468f62762762762744954a346acf1a2de1a91a911e8d014296905af1c6de575bc80b0d2bebb2be4c186dd8df0d7a52c35216,0x2346a7496cb46a741343ad86da48d4da1ba23d0432d95e6110261a54acfa4aa53161b3fa0dd06a34a986a44da152ba152ba15d0ae92d2352352e128d1b8])) (by decide +kernel))
  have e9:45 = n27d9.length:=by decide +kernel
  have f10:=S n27cfg (nx:=n27x9) q9 e9 rfl
  have q10:L n27T 10 n27d10:=(f10 n27d10 (U 512 56 [0x7035d7ebb6eb598ac45b37da8d361ae9b8d2612f9b2d16538a16fc64b9a10fb643aa0afa63bba04f97bad5bccf7b2e5b6ce7aaf5b0cd7a305aacc79b19a0cb,0x178b870b6980b7]) (by decide +kernel))
  exact AG n27B q10 (by decide +kernel)

def raw:Nat:=17872799070725603566
def wit:Circuit:=⟨[⟨.or,[4,3]⟩,⟨.and,[1,0]⟩,⟨.or,[5,0]⟩,⟨.and,[5,2]⟩,⟨.and,[7,4]⟩,⟨.not,[6]⟩,⟨.or,[11,10]⟩,⟨.not,[9]⟩,⟨.and,[13,12]⟩,⟨.or,[8,1]⟩,⟨.and,[15,14]⟩,⟨.and,[9,3]⟩,⟨.or,[17,16]⟩],18⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,CI legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):13 ≤ t:=by
  by_contra! hlt
  exact BG (T:=raw) (Tp:=n27T) (V:=13) (p0:=1) (p1:=17) (p2:=19) (p3:=55)
    (by decide +kernel) (by decide +kernel) n27B n27L h hlt
end PEqualNP.Outside.V_meta_130708__k13

theorem PEqualNP.Outside.V_meta_130708__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17872799070725603566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17872799070725603566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130708__k13.upper, PEqualNP.Outside.V_meta_130708__k13.lower⟩
