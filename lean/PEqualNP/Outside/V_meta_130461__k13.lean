import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130461__k13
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
theorem CY {u d} (h:allowed u d):allowed u (flipOp d) ∧ flipOp (flipOp d) = d:=by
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
private lemma Cc {u target k S} (h:Live u target k S):S.card ≤ k + 1:=by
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
theorem Ce (a:Sig):nrm false a = a:=rfl
theorem nrm_bit (a:Sig):bit 0 (nrm true a) = false:=by
  cases h:bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a:Sig} (h:bit 0 a = false):nrm u a = a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a:Sig):neg (neg a) = a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a:Sig):nrm true (neg a) = nrm true a:=by
  cases h:bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem CQ {a:Sig} (h:proper (neg a)):proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem CR {u} {a:Sig} (h:proper (nrm u a)):proper a:=by
  unfold nrm at h
  split at h
  · exact CQ h
  · exact h
def prime (d:Bool) (a b:Sig):=if d then a ||| b else a &&& b
theorem Ai (i) (d:Bool) (a b:Sig):bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem Cg (d:Bool) (a b:Sig) :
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
theorem Bz {u w a b} (d:Bool) (ha:Repr u w a) (hb:Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)):=by
  cases u
  · have e:prime d a b = bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold Repr
    simp only [Ce] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=Cg d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨BN a,BN b⟩)
theorem Ae {u w} {v:Sig} (h:v = zero ∨ v = one):Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=CR hp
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
          exact Bz d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact Ae (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l=>exact repr_neg (get_rep w i)
private lemma CA {u target} {w:List Sig} {z:Sig} {k S c} (h:Live u target k S)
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
    obtain ⟨l,T,hl,hu,hT⟩:=CA ht rep' hs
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
def AD {R} (u:Bool) (pool:List (Wire R)) (v:Wire R):Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u:Bool) (pool xs:List (Wire R)) := ∀ a ∈ xs,AD u pool a
def Reach {R} (u:Bool) (roots:List (Wire R)):Nat → List (Wire R) → Prop
  | 0,b=>b = roots
  | p + 1,c => ∃ (op:Bool) (bank:List (Wire R)) (a b:Wire R),Reach u roots p bank ∧ AD u bank a ∧
      AD u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots:List (Wire R)}:Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots:List (Wire R)} {p bank a b} (op:Bool) (h:Reach u roots p bank)
    (ha:AD u bank a) (hb:AD u bank b):Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots:List (Wire R)} {motive:∀ p bank,Reach u roots p bank → Prop}
    (start:motive 0 roots Reach.start)
    (two:∀ {p bank a b} (op:Bool) (h:Reach u roots p bank) (ha:AD u bank a)
      (hb:AD u bank b),motive p bank h →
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
theorem Bw {R} (a:Wire R) (xs) (k:Bool):mass xs ≤ mass (kept k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem AZ {R} {a:Wire R} (h:Constant a):Constant (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a:Wire R):inv (inv a) = a:=by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a:Wire R):cost (inv a) = cost a:=by
  have:Constant (inv a) ↔ Constant a:=⟨fun h=>inv_inv' a ▸ AZ h,AZ⟩
  by_cases h:Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x=>h (this.mp x),ite_false]
theorem AT {R u} {bank:List (Wire R)} {a} (hu:u = true) (h:AD u bank a):AD u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (AZ h))
  · exact Or.inl h
theorem Bb {R} {a b:Wire R} (op) (h:Constant a) (g:Constant b):Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem Bd {R u} (op) {a b:Wire R} {bank}
    (h:Constant a ∨ Constant b) (ha:AD u bank a) (hb:AD u bank b):AD u bank (combine op a b):=by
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
theorem AM {R u} {bank v} (w:Wire R) (h:AD u bank v):AD u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem CL {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
    (ha:AD u bank a) (hb:AD u bank b) :
    ∃ q next,Reach u roots q next ∧ AD u next (combine op a b) ∧
      (∀ v,AD u bank v → AD u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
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
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>AM _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem Bc {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:AD u bank a) (hb:AD u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ AD u bank x ∧ AD u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases AI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,AT hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,AT hu ha,hb,cost_inv a,rfl⟩
theorem CE {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:AD u bank a) (hb:AD u bank b) :
    ∃ q next,Reach u roots q next ∧ AD u next (comb d a b) ∧
      (∀ v,AD u bank v → AD u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=Bc hd ha hb
  rw [e,← cx,← cy]
  exact CL roots op hp hx hy
theorem mem_kept {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ kept k a xs):x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem BK {R u} {goal:Wire R} (nc:¬Constant goal) {s ws}
    (h:Run u goal s ws) (roots:List (Wire R)) {p bank}
    (hp:Reach u roots p bank) (hs:supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ AD u next goal ∧ q + mass ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p bank with
  | stop=>exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,nc,ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub:supply u bank _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=CE roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=Bw a (kept kb b rest) ka
    have hlen' := Bw b rest kb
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
theorem Bi (f:Wire Row):observe (table f) = f:=by funext r; exact AU f r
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
theorem Ci (f:Wire Row):table (inv f) = neg (table f):=by
  rw [← Af (neg (table f)),obs_neg,Bi]
theorem CI (d:Bool) (f g:Wire Row):table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [AU,Ai,AU,AU]; cases d <;> rfl
theorem Ac {u} {bank:List (Wire Row)} {a} (h:AD u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply Ae
    cases b
    · exact Or.inl (bit_ext fun i=>(AU _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(AU _ i).trans (bit_one i).symm)
  · have:=Ci a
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
    rw [List.map_cons,List.map_cons,CI] at sub
    have rep:=Bz d (Ac ha) (Ac hb)
    obtain ⟨k',S',hk,run',sub'⟩:=CA (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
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
theorem CS {u} {roots:List Sig} {p bank T} (hp:proper T) (nT:AN T = true) (nR:roots.all AN = true)
    (h:Reach u (roots.map observe) p bank) (hit:AD u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots:=by
  have hm:=Ac hit
  rw [Af] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [AN,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=BX h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact mem)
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
  ∀ p bank,Reach u (roots.map observe) p bank → AD u bank (observe T) → L ≤ p
def AG (u:Bool) (T:Sig) (cap:Nat) (S:Finset Sig):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def BR (T:Sig) (roots:List Sig) (a:Sig):Prop :=
  ∃ r s:Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem Az {u roots T L} (hp:proper T) (nT:AN T = true) (nR:roots.all AN = true)
    (essential:∀ a ∈ roots,BR T roots a)
    (noRun:AG u T L roots.toFinset):Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=CS hp nT nR h ha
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
theorem Bu {l:List Sig} (h:l.Nodup) (a:Sig) : (l.erase a).toFinset = l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem CX {u} {T:Sig} {cap:Nat} {ws:List Sig} (hn:ws.Nodup) (out:T ∉ ws)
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
      rw [show rest = (ws.erase a).erase b by rfl,Bu (hn.erase _) b,Bu hn a]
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
    have sc:=Cc tail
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
theorem CN (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem CO {rest:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem Cb {rest:List Nat} {a b z:Nat} {ka kb:Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length:=by
    rw [Be,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,CN]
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
theorem CV {l:List Nat} (h:asc l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,AG u (W T) k (s.map W).toFinset
theorem CK (u T k):LevelN u T k []:=fun _ h=>by cases h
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
theorem AE {u R T E K W'} (hB:baseOK T R E = true) (hI:LevelN u T K W')
    (h:W'.contains (R.map xN) = true):LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def AF {R S:Type} (rows:S → R) (a:Wire R):Wire S:=fun r=>a (rows r)
theorem Bj {R S:Type} (rows:S → R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (AF rows) = kept k (AF rows a) (ws.map (AF rows)):=by cases k <;> rfl
theorem Au {R S:Type} (rows:S → R) (d) (a b:Wire R) :
    AF rows (comb d a b) = comb d (AF rows a) (AF rows b):=by unfold comb; split_ifs <;> rfl
theorem Bs {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
    Run u (AF rows goal) s (ws.map (AF rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,Bj,Au] at ih ⊢; exact Run.two op hd ka kb ih
theorem BJ {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
    (nc:¬Constant (AF rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (AF rows)))
    (hl:∀ q bs,Reach u roots q bs → AD u bs (AF rows goal) → L ≤ q) :
    L + mass (ws.map (AF rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=BK nc (Bs rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def Ag (u:Bool) (R:List Nat) (T:Nat) (s:SliceD):Prop :=
  (∃ (f:Row → Row) (roots:List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,AD u (roots.map observe) (AF f (observe a))) ∧
    ¬Constant (AF f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → AD u bank (AF f (observe (W T))) → s.2.1 ≤ p) ∧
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
abbrev RF (f:Row → Row) (v:Nat):Wire Row:=AF f (observe (W v))
def PS (u:Bool) (f:Row → Row) (bank:List (Wire Row)) (P:List Nat):Prop := ∀ v ∈ P,AD u bank (RF f v)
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
    (h:av u d P v = true):AD u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := AT hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f:Row → Row} {roots bank p P} (o a b:Nat) (ho:opOK u o = true) (hr:Reach u roots p bank) (hP:PS u f bank P)
    (ha:AD u bank (RF f a)) (hb:AD u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ AD u next (RF f (nb o a b)) ∧ ∀ v,AD u bank v → AD u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn:RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,Au]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=Bc (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>AM _ (hP v hv),?_,fun v hv=>AM _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f:Row → Row} {bank P} (hP:PS u f bank P) (i:Nat):AD u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem Cd {u} {f:Row → Row} {roots} (cs:List (Nat × Nat × Nat)) {bank p P} (hr:Reach u roots p bank)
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
    AD u bank (RF f v):=by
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
      (∀ v ∈ l,AD u bank (RF f v)) ∧ acc + sumc d l = s0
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
theorem Bv {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l):=by
  cases ka
  · simp only [keepC,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f:Row → Row) (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidW rest a b z ka kb).map observe).map (AF f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u:Bool) (_R:List Nat) (T:Nat) (c:CutV):Prop :=
  ∃ (f:Row → Row) (roots:List Sig) (bank:List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (AF f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → AD u bank (AF f (observe (W T))) → c.2.1 ≤ p
theorem CW {u R T c k rest a b o ka kb} (hc:CutP u R T c) (ho:opOK u o = true)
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
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ AD u bank' (RF f (nb o a b)) ∧
        (∀ v,AD u bank v → AD u bank' v) ∧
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
    have supp:supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (AF f)):=by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb':∀ v ∈ kept kb (RF f b) (rest.map (RF f)),AD u bank' v:=by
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
    have m1:=Bv dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=Bv dom kb b (rest.map (RF f))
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
  obtain ⟨bank,b1,b2⟩:=Cd q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using Bo dom b2,lo⟩
def rename (f:Row → Row) (a:Sig):=table fun r=>bit (f r) a
theorem AP (f:Row → Row) (a:Sig) (r:Row):bit r (rename f a) = bit (f r) a:=AU _ _
theorem CT (f:Row → Row) (d:Nat) (a b:Sig):rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [AP,bit_bin]
theorem CU (f:Row → Row) (onto:Function.Surjective f):Function.Injective (rename f):=by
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
theorem CF {u T k S} (h:Live u T k S) (f:Row → Row) (onto:Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=CU f onto
  obtain ⟨fz,fo⟩:=BE f
  have pp (v) (p:proper v):proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,CT] at fresh ih ⊢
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
def CD (i:Nat) (r:Row):Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem BF:∀ (i:Fin 5) (r:Row),CD i.val r ∧ sig i.val (sig i.val r) = r:=by
  unfold CD; decide +kernel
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
theorem By:∀ (l:List Nat) (_hl:∀ i ∈ l,i < 5) {a b:Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (swapN i a) = W (swapN i b):=By l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [AP,AP,(BF ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem CP {u T k} (l:List Nat) (hT:symOK T l = true) (s:List Nat)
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
      have r2:=CF run (sig i) onto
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
theorem BW (xs:List α) (fuel n:Nat):Index.flatten (An fuel n xs) = xs:=by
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
def Bk (T:Nat) (t:Tabs):Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p=>Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc:∀ c ∈ t.cuts,CutP u R T c) (h:Bk T t = true):TabsP u R T t:=by
  simp only [Bk,tbF_eq,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem CM {u R T t k next o rest a b ja jb i} {ct:Index CutV} {nx:Index (List Nat)} (ht:TabsP u R T t)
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
        rw [← Be]
        apply CP l hsym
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
              exact hd.1 ⟨y,hy,By l hlt5 he⟩
          exact hgen _ (Cb nk)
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
    | some q=>rw [hg] at hi; exact CW (ht.1 q (hct ▸ As hg)) ho4 nk hi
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
theorem CC (u:Bool) (P Q:List Nat):∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_=>Bf u P Q
  | x :: xs,hxs=>by
    have ih:=CC u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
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
      · exact CM ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact BU ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem Bm {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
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
    rcases CO hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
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
theorem CG {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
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
      have hsuf:=CC u P Q tl htl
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
    obtain ⟨nd,ndW⟩:=CV ha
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
    apply CX ndW hTm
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
        AG u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact CG ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
      have hfl:=CY hd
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
theorem AC {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB:baseOK T R E = true) (ht:TabsP u R T t)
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
theorem CB (r:Row) (i:Fin 6):sample r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩=>exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩=>exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩=>exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩=>exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩=>exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem Ch (r:Row):PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he:sample r = fun i:Fin 6=>r.val.testBit i.val:=funext (CB r)
  rw [he]; exact ti_row r
theorem theTable (T:Nat):∀ r:Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,Ch]
theorem theEval (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:Row) :
    bit r ((execute C.gates AH).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false:=by
  rw [← b_read,Bq _ _ _ (fun g hg=>(h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5:Bool):Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem Bt (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [CB]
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
theorem CH (x:Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i; rw [Bt]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem CJ {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates AH).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x:=by
  have heq' : (execute C.gates AH).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← CH x]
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
theorem CZ (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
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
      exact CZ g (hgs g (List.mem_cons_self ..)) a b hle hj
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
        have hstep23:=Bh l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply AY post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=Ad g hgop hpre01 hv1
        have hstep01:=Bh l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply AY post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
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
def Ca (base width:Nat) (words:List Nat):List Nat :=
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
  have hs:∀ a ∈ rootsW R,AD true ((rootsW R').map observe) (AF f (observe a)):=by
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
      have av:AD true ((rootsW R').map observe) (observe (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:AF f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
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
  have e:AF f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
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
      change AD true bank (inv (observe (W G))) at ha
      have hh:=AT rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
theorem Br {R T d k vs fl} (h:Ag true R T (d,k,vs,fl)) :
    LowN true R T k:=by
  obtain ⟨⟨f,roots,_,hs,_,hlo⟩,_⟩:=h
  intro p bank hp ha
  have liftAvailable {src dst} (h:∀ a ∈ src,AD true dst (AF f a)) {a}
      (ha:AD true src a):AD true dst (AF f a):=by
    rcases ha with h1 | ⟨b,rfl⟩ | ⟨_,h1⟩
    · exact h a h1
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · have hi:=AT rfl (h (inv a) h1)
      change AD true dst (inv (inv (AF f a))) at hi
      rwa [inv_inv'] at hi
  have liftReach:∀ q ws,Reach true ((rootsW R).map observe) q ws →
      ∃ dst,Reach true (roots.map observe) q dst ∧
        ∀ a ∈ ws,AD true dst (AF f a):=by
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
      · have eq:AF f (combine op a b) = combine op (AF f a) (AF f b):=by
          cases op <;> rfl
        rw [eq]
        exact Or.inl (List.mem_cons_self ..)
      · exact AM _ (hv a ha)
  obtain ⟨dst,hr,hv⟩:=liftReach p bank hp
  exact hlo p dst hr (liftAvailable hv ha)

def U (b n:Nat) (ws:List Nat):List Nat:=Ca b n ws
abbrev PackedIx:=Nat × Nat × Nat × Index Nat
def WX (len b n:Nat) (ws:List Nat):PackedIx :=
  (len,Nat.log2 b,n,toC16 ws)
def Bx (dict:PackedIx) (i:Nat):Option Nat :=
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
    bif Nat.blt x bound then wireRows dict bound xs ((Bx dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: wireRows dict bound xs ((row.take (Nat.sub x bound)).reverse)
def F (dict:PackedIx) (bound:Nat) (ws:List Nat):List (List Nat) :=
  wireRows dict bound ws []
abbrev L:=LevelN true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=CK true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=Ba hd he
def Aq:Index α → Index α
  | .nil => .nil
  | .node (.inl xs) _ _=>toC16 xs
  | .node (.inr n) l r=>Index.branch n (Aq l) (Aq r)
theorem BZ (xs:Index α) : (Aq xs).flatten = xs.flatten:=by
  induction xs with
  | nil=>rfl
  | node t l r hl hr =>
    cases t with
    | inl xs=>exact BW xs 16 xs.length
    | inr n=>simp only [Aq,Index.branch,Index.flatten,hl,hr]
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx:Index (List Nat)}
    (hc:DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp:L T k prev) (hn:nl = prev.length) (hx:Index.flatten nx = prev)
    (d:List (List Nat)) (hs:List Nat)
    (h:Am true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms (Aq nx) d hs = true) :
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
    else match Bx pairs.2 (Nat.sub h base) with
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
def Wd:PackedIx:=WX 370 18446744073709551616 32 [0xec00ec00ec00ec00ea00ea00ea00ea00ccffcc00ccffcc00cccccc00cccccc00cc0ccc00cc0ccc00cc00cc00cc00cc00c000c000c000c000ba00ba00ba00ba00ae00ae00ae00ae00aaccee00aaccee00aaaaaa00aaaaaa00aa88aa00aa88aa00aa00aa00aa00aa00a200a200a200a200a0a0a000a0a0a00032003200320032003000300030003000220022002200220000ffcc0000ffcc0000ffc00000ffc00000ff000000ff000000cccc0000cccc0000cc440000cc440000cc000000cc000000aaaa0000aaaa000088880000888800003f0000003f00000000cc000000cc00000000ff00ff0000000000aaaaaaaa0000000088aa88aa0000000080aa80aa,0xe0e0e0e0e0e0e0e0e0c0e0c0e0c0e0c0ccc0ccc0ccc0ccc0cae0cae0cae0cae0c8c0c8c0c8c0c8c0c4c0c4c0c4c0c4c0c0c0c0c0c0c0c0c0afa0afa0afa0afa0ace0ace0ace0ace0aaa0aaa0aaa0aaa0a0e0a0e0a0e0a0e0a0a0a0a0a0a0a0a08080808080808080700070007000700050405040504050404cc04cc04cc04cc0404040404040404030c030c030c030c02a202a202a202a20222022202220222020202020202020200ff00f000ff00f000ff00cc00ff00cc00ff00c000ff00c000ff000000ff000000fe00fe00fe00fe00fc00fc00fc00fc00fa00fa00fa00fa00f800f800f800f800f0c0f000f0c0f000f000f000f000f000ee00ee00ee00ee,0x33223322332233223320332033203320330033003300330032fa32fa32fa32fa323232323232323230fc30fc30fc30fc30f030f030f030f030c030c030c030c030ba30ba30ba30ba30b030b030b030b0303230323032303230303030303030302f222f222f222f222e2e2e2e2e2e2e2e2a2aaa2a2a2aaa2a2a2a2a2a2a2a2a2a22f222f222f222f222ee22ee22ee22ee22aa22aa22aa22aa22222222222222220f4c0f4c0f4c0f4c0f3c0f3c0f3c0f3c0f2e0f2e0f2e0f2e0f2a0f2a0f2a0f2a0f0f0f000f0f0f000f0f00000f0f00000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f080f080f080f080f000f000f000f000eee0eee0eee0eee,0x5544554455445544550055005500550054fc54fc54fc54fc5454545454545454544454445444544450dc50dc50dc50dc505450545054505450505050505050504f444f444f444f444e4e4e4e4e4e4e4e4c4c4c4c4c4c4c4c44f444f444f444f444cc44cc44cc44cc44544454445444544444cccc4444cccc4444cc444444cc44444444444444444440404040404040403fff00003fff00003fcc3fcc3fcc3fcc3fc03fc03fc03fc03f3f3f003f3f3f003f2a3f2a3f2a3f2a3f0c3f0c3f0c3f0c3f003f003f003f003c3c3c3c3c3c3c3c3b0a3b0a3b0a3b0a363636363636363633cc33cc33cc33cc33a233a233a233a233333333330033003330333033303330,0xa8a8a8a8a8a8a8a8a888a888a888a888a2a2a2a2a2a2a2a2a222a222a222a222a0eca0eca0eca0eca0aaa0aaa0aaa0aaa0a2a0a2a0a2a0a2a0a0aaaaa0a0aaaaa0a0a0aaa0a0a0aaa0a0a0a0a0a0a0a08f888f888f888f888c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a88f888f888f888f888cc88cc88cc88cc88aa88aa88aa88aa8888888888aa88aa88888888888888888080808080808080777077707770777077447744774477447530753075307530747474747474747473507350735073507272727272727272707070707070707066666666666666665f5f5f005f5f5f005f4c5f4c5f4c5f4c5d0c5d0c5d0c5d0c55665566556655665550555055505550,0xbababababababababa30ba30ba30ba30ba00ba00ba00ba00b8b8b8b8b8b8b8b8b3a0b3a0b3a0b3a0b300b300b300b300b0b0b0b0b0b0b0b0afaeafaeafaeafaeafaaafaaafaaafaaaf8caf8caf8caf8caeeeaeeeaeeeaeeeaeaeaeaeaeaeaeaeae0cae0cae0cae0cacacacacacacacacaafaaafaaafaaafaaaeeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaaaaaaa2a002a00aaaaaaaa00000000aaaaaa22aaaaaa22aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa2222aaaa2222aaaa00aaaaaa00aaaaaa0000aaaa0000aaa0aaa0aaa0aaa0aaa0a0a0aaa0a0a0aa88aa88aa88aa88aa22aa22aa22aa22aa00aaaaaa00aaaaaa00aa00aa00aa00a8fca8fca8fca8fc,0xccccffccccccffcccccccccccccccccccccccccc0c000c00cccccc00cccccc00cccc00cccccc00cccccc0000cccc0000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc44cc44cc44cc44cc0ccc0ccc0ccc0ccc00cccccc00cccccc00cc00cc00cc00cacacacacacacacac8fac8fac8fac8fac8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c0ffc0ff00000000c0eac0eac0eac0eac0ccc0ccc0ccc0ccc0c8c0c8c0c8c0c8c0c4c0c4c0c4c0c4c0c0ffc0c0c0ffc0c0c0c0c0c0c0c0c0c0c000c0c0c000c0c000c000c000c000bfaabfaa3f003f00bcbcbcbcbcbcbcbcbbbabbbabbbabbbabbb0bbb0bbb0bbb0bbaabbaabbaabbaabb88bb88bb88bb88bb00bb00bb00bb00,0xeeeaeeeaeeeaeeeaeee0eee0eee0eee0eecceecceecceecceeaeeeaeeeaeeeaeeeaaeeaaeeaaeeaaee22ee22ee22ee22ee0eee0eee0eee0eee00ee00ee00ee00ecececececececececa0eca0eca0eca0ec00ec00ec00ec00eaeaeaeaeaeaeaeaeaeaaaeaeaeaaaeaeac0eac0eac0eac0e2e2e2e2e2e2e2e2e0eee0eee0eee0eee0e0e0e0e0e0e0e0ddd0ddd0ddd0ddd0ddccddccddccddccdcdcdcdcdcdcdcdcdc50dc50dc50dc50d5c0d5c0d5c0d5c0d0d0d0d0d0d0d0d0cfcecfcecfcecfcecfcccfcccfcccfcccfc0cfc0cfc0cfc0cf8acf8acf8acf8acecececececececece0ace0ace0ace0accfeccfeccfeccfeccfcccfcccfcccfccceecceecceeccee,0xfa32fa32fa32fa32fa00fa00fa00fa00f8f8f8f8f8f8f8f8f888f888f888f888f800f800f800f800f5f5f500f5f5f500f5f4f5f4f5f4f5f4f5c4f5c4f5c4f5c4f500f500f500f500f4fcf4fcf4fcf4fcf4f4f4f4f4f4f4f4f444f444f444f444f3f2f3f2f3f2f3f2f3f0f3f0f3f0f3f0f3c0f3c0f3c0f3c0f3a2f3a2f3a2f3a2f300f300f300f300f2f2f2f2f2f2f2f2f222f222f222f222f0fcf0fcf0fcf0fcf0faf0faf0faf0faf0f0f0f0f0f0f0f0f0f0f000f0f0f000f0d0f0d0f0d0f0d0f0c4f0c4f0c4f0c4f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f080f080f080f080f050f050f050f050f030f030f030f030f000f000f000f000eeeeeeeeeeeeeeee,0xff0aff0aff0aff0aff04ff04ff04ff04ff00ffccff00ffccff00ffaaff00ffaaff00ff00ff00ff00ff00cc00ff00cc00ff00c000ff00c000ff003300ff003300ff000000ff000000fefefefefefefefefeeefeeefeeefeeefeaefeaefeaefeaefe44fe44fe44fe44fcfcfcfcfcfcfcfcfcf8fcf8fcf8fcf8fcf4fcf4fcf4fcf4fcf0fcf0fcf0fcf0fcecfcecfcecfcecfcdcfcdcfcdcfcdcfcccfcccfcccfcccfca8fca8fca8fca8fc54fc54fc54fc54fc44fc44fc44fc44fc30fc30fc30fc30fc0cfc0cfc0cfc0cfc04fc04fc04fc04fc00fc00fc00fc00fafefafefafefafefafafafafafafafafaf0faf0faf0faf0fac8fac8fac8fac8faaafaaafaaafaaa,0xfffcfffcfffcfffcfffafffafffafffafff8fff8fff8fff8fff0fff0fff0fff0fff0f0f0fff0f0f0fff000f0fff000f0ffeeffeeffeeffeeffecffecffecffecffccffccffccffccffccff00ffccff00ffcc00ccffcc00ccffc8ffc8ffc8ffc8ffc4ffc4ffc4ffc4ffc0ffc0ffc0ffc0ffc000c0ffc000c0ffc00000ffc00000ffbaffbaffbaffbaffaeffaeffaeffaeffaaffaaffaaffaaffaaff00ffaaff00ffa2ffa2ffa2ffa2ffa0ffa0ffa0ffa0ffa0a0a0ffa0a0a0ff88ff88ff88ff88ff4cff4cff4cff4cff44ff44ff44ff44ff330000ff330000ff32ff32ff32ff32ff30ff30ff30ff30ff22ff22ff22ff22ff0fff00ff0fff00ff0cff0cff0cff0c,0xffffffffff00ff00ffffffff3f003f00ffffffff33003300ffffffff00cc00ccffffffff00003f00ffffffff00000000ffffff00ffffff00fffff0f0fffff0f0ffffccccffffccccffffcc44ffffcc44ffffcc00ffffcc00ffffc0c0ffffc0c0ffffc000ffffc000ffffaa00ffffaa00ffff3f00ffff3f00ffff00ccffff00ccffff00aaffff00aaffff0000ffff0000]
def n0T:=0x1a1a1a1a1a1a1a1a
def n0R:List Nat:=[0,1,2]
def n0E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n0B:Bp n0T n0R n0E:=by decide +kernel
def n0Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok:AA n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t:Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp:TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg:Cf n0R n0T n0E n0t 0 3 5 n0X:=AC n0B n0tp (AB _ _) (by decide +kernel)
def n0w:Code:=K 23 0x7c9868 512 455 [0x7a37992b937953050ab95ce00af]
def n0d1:=F Wd 370 (Y n0w 386 512 [0x2ff1c])
def n0x1:=(B n0d1)
def n0d2:=F Wd 370 (Y n0w 386 512 [0xa54dcc9bc8b])
def n0x2:=(B n0d2)
def n0d3:=F Wd 370 ((U 512 56 [0x429bcaf]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L:Lo n0R n0T 4:=by
  have f1:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 0) rfl rfl
  have q1:L n0T 1 n0d1:=(f1 n0d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n0d1.length:=by decide +kernel
  have f2:=S n0cfg (nx:=n0x1) q1 e1 rfl
  have q2:L n0T 2 n0d2:=(f2 n0d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = n0d2.length:=by decide +kernel
  have f3:=S n0cfg (nx:=n0x2) q2 e2 rfl
  have q3:L n0T 3 n0d3:=(f3 n0d3 (U 4 256 [0x27]) (by decide +kernel))
  exact AE n0B q3 (by decide +kernel)
def n1T:=0x1e1e1e1e1e1e1e1e
def n1R:List Nat:=[0,1,2]
def n1E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n1B:Bp n1T n1R n1E:=by decide +kernel
def n1Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok:AA n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp:TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg:Cf n1R n1T n1E n1t 0 4 4 n1X:=AC n1B n1tp (AB _ _) (by decide +kernel)
def n1w:Code:=K 13 0x1b18 512 455 [0x42b044cb93795f00]
def n1d1:=F Wd 370 ((U 512 56 [0x21500]).take 2)
def n1x1:=(B n1d1)
def n1d2:=F Wd 370 (Y n1w 386 512 [0x70e23e5])
def n1x2:=(B n1d2)
def n1d3:=F Wd 370 ((U 512 56 [0x429bcaf]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L:Lo n1R n1T 4:=by
  have f1:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 0) rfl rfl
  have q1:L n1T 1 n1d1:=(f1 n1d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n1d1.length:=by decide +kernel
  have f2:=S n1cfg (nx:=n1x1) q1 e1 rfl
  have q2:L n1T 2 n1d2:=(f2 n1d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = n1d2.length:=by decide +kernel
  have f3:=S n1cfg (nx:=n1x2) q2 e2 rfl
  have q3:L n1T 3 n1d3:=(f3 n1d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact AE n1B q3 (by decide +kernel)
def n2T:=0x2e2e2e2e2e2e2e2e
def n2R:List Nat:=[0,1,2]
def n2E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n2B:Bp n2T n2R n2E:=by decide +kernel
def n2Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok:AA n2R n2T n2Z :=
  zNil
def n2C:=(BC [])
def n2X:=cutIndex n2Z n2C
def n2t:Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp:TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg:Cf n2R n2T n2E n2t 0 4 4 n2X:=AC n2B n2tp (AB _ _) (by decide +kernel)
def n2w:Code:=K 7 0x64 512 455 [0xc1429bcaf]
def n2d2:=F Wd 370 (Y n2w 386 512 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L:Lo n2R n2T 3:=by
  have f2:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 1) rfl rfl
  have q2:L n2T 2 n2d2:=(f2 n2d2 (U 2 512 []) (by decide +kernel))
  exact AE n2B q2 (by decide +kernel)
def n3T:=0x606060606060606
def n3R:List Nat:=[0,1,2]
def n3E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n3B:Bp n3T n3R n3E:=by decide +kernel
def n3Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok:AA n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t:Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp:TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg:Cf n3R n3T n3E n3t 0 2 6 n3X:=AC n3B n3tp (AB _ _) (by decide +kernel)
def n3w:Code:=K 17 0x1d264 512 455 [0x10a918e6e5326f2bc6982]
def n3d1:=F Wd 370 (Y n3w 386 512 [0x26e9c])
def n3x1:=(B n3d1)
def n3d2:=F Wd 370 (Y n3w 386 512 [0x27abf4])
def n3x2:=(B n3d2)
def n3d3:=F Wd 370 ((U 512 56 [0x429bcaf]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L:Lo n3R n3T 4:=by
  have f1:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 0) rfl rfl
  have q1:L n3T 1 n3d1:=(f1 n3d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n3d1.length:=by decide +kernel
  have f2:=S n3cfg (nx:=n3x1) q1 e1 rfl
  have q2:L n3T 2 n3d2:=(f2 n3d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = n3d2.length:=by decide +kernel
  have f3:=S n3cfg (nx:=n3x2) q2 e2 rfl
  have q3:L n3T 3 n3d3:=(f3 n3d3 (U 4 256 [0x93]) (by decide +kernel))
  exact AE n3B q3 (by decide +kernel)
def n4T:=0x256025602560256
def n4R:List Nat:=[0,1,2,3]
def n4E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n4B:Bp n4T n4R n4E:=by decide +kernel
def n4z0:List SliceD:=[(0xff,4,[1,2,0],false)]
def n4Z:List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok:AA n4R n4T n4Z :=
  (show AA n4R n4T n4z0 from zCons (mkMap (m:=0x426) n1B n1L (by decide +kernel)) (zNil))
def n4C:=(BC (JC 16 4 0x2312210211))
def n4X:=cutIndex n4Z n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp:TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg:Cf n4R n4T n4E n4t 4 5 11 n4X:=AC n4B n4tp (AB _ _) (by decide +kernel)
def n4w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n4d4:=F Wd 370 (Y n4w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L:Lo n4R n4T 5:=by
  have f4:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 3) rfl rfl
  have q4:L n4T 4 n4d4:=(f4 n4d4 (U 4 256 [0x3805]) (by decide +kernel))
  exact AE n4B q4 (by decide +kernel)
def n5T:=0x246024602460246
def n5R:List Nat:=[0,1,2,3]
def n5E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n5B:Bp n5T n5R n5E:=by decide +kernel
def n5z0:List SliceD:=[(0xf0f,4,[0,3,1],false)]
def n5Z:List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok:AA n5R n5T n5Z :=
  (show AA n5R n5T n5z0 from zCons (mkMap (m:=0x4062) n0B n0L (by decide +kernel)) (zNil))
def n5C:=(BC (JC 16 5 0x4714412312110))
def n5X:=cutIndex n5Z n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg:Cf n5R n5T n5E n5t 5 4 12 n5X:=AC n5B n5tp (AB _ _) (by decide +kernel)
def n5w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n5d4:=F Wd 370 (Y n5w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 5:=by
  have f4:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 3) rfl rfl
  have q4:L n5T 4 n5d4:=(f4 n5d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact AE n5B q4 (by decide +kernel)
def n6T:=0x8e8e8e8e8e8e8e8e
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
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg:Cf n6R n6T n6E n6t 0 4 4 n6X:=AC n6B n6tp (AB _ _) (by decide +kernel)
def n6w:Code:=K 7 0x64 512 455 [0xc1429bcaf]
def n6d3:=F Wd 370 (Y n6w 386 512 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 4:=by
  have f3:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 2) rfl rfl
  have q3:L n6T 3 n6d3:=(f3 n6d3 (U 2 512 []) (by decide +kernel))
  exact AE n6B q3 (by decide +kernel)
def n7T:=0x8ee08ee08ee08ee
def n7R:List Nat:=[0,1,2,3]
def n7E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n7B:Bp n7T n7R n7E:=by decide +kernel
def n7z0:List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n7Z:List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok:AA n7R n7T n7Z :=
  (show AA n7R n7T n7z0 from zCons (mkMap (m:=0x6042) n6B n6L (by decide +kernel)) (zNil))
def n7C:=(BC (JC 16 1 0x0))
def n7X:=cutIndex n7Z n7C
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp:TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg:Cf n7R n7T n7E n7t 1 7 9 n7X:=AC n7B n7tp (AB _ _) (by decide +kernel)
def n7w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n7d4:=F Wd 370 (Y n7w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L:Lo n7R n7T 5:=by
  have f4:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 3) rfl rfl
  have q4:L n7T 4 n7d4:=(f4 n7d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n7B q4 (by decide +kernel)
def n8T:=0x3ee03ee03ee03ee
def n8R:List Nat:=[0,1,2,3]
def n8E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n8B:Bp n8T n8R n8E:=by decide +kernel
def n8z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n8Z:List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok:AA n8R n8T n8Z :=
  (show AA n8R n8T n8z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n2B n2L (by decide +kernel)) (zNil)))
def n8C:=(BC (JC 16 4 0x47144108))
def n8X:=cutIndex n8Z n8C
def n8t:Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp:TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg:Cf n8R n8T n8E n8t 4 8 8 n8X:=AC n8B n8tp (AB _ _) (by decide +kernel)
def n8w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n8d4:=F Wd 370 (Y n8w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 5:=by
  have f4:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 3) rfl rfl
  have q4:L n8T 4 n8d4:=(f4 n8d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact AE n8B q4 (by decide +kernel)
def n9T:=0x1a001a001a001a
def n9R:List Nat:=[0,1,2,3]
def n9E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n9B:Bp n9T n9R n9E:=by decide +kernel
def n9z0:List SliceD:=[(0x3333,4,[0,2,3],false)]
def n9Z:List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:AA n9R n9T n9Z :=
  (show AA n9R n9T n9z0 from zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zNil))
def n9C:=(BC (JC 16 5 0x4614514214110))
def n9X:=cutIndex n9Z n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg:Cf n9R n9T n9E n9t 5 3 13 n9X:=AC n9B n9tp (AB _ _) (by decide +kernel)
def n9w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n9d4:=F Wd 370 (Y n9w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 5:=by
  have f4:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 3) rfl rfl
  have q4:L n9T 4 n9d4:=(f4 n9d4 (U 8 170 [0x23000440]) (by decide +kernel))
  exact AE n9B q4 (by decide +kernel)
def n10T:=0x1616161616161616
def n10R:List Nat:=[0,1,2]
def n10E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n10B:Bp n10T n10R n10E:=by decide +kernel
def n10Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok:AA n10R n10T n10Z :=
  zNil
def n10C:=(BC [])
def n10X:=cutIndex n10Z n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp:TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg:Cf n10R n10T n10E n10t 0 3 5 n10X:=AC n10B n10tp (AB _ _) (by decide +kernel)
def n10w:Code:=K 63 0x7694ad19b9327898 512 455 [0x85401e8c999238a0deb98d3053691dc95f7474b15689649a34f04c1f8aeeaf74f998671d]
def n10d1:=F Wd 370 (Y n10w 386 512 [0xcebcd16c03])
def n10x1:=(B n10d1)
def n10d2:=F Wd 370 (Y n10w 386 512 [0x19877a75e0d133ae419eac1a46067dc7a7970b586f666587bd13d2e3bed0])
def n10x2:=(B n10d2)
def n10d3:=F Wd 370 (Y n10w 386 512 [0x330e0308fcfbcf5d9f6a2dea237ab26fb9fbc031ea8f7a926f67d2e7d41ef578df7642c7aa7d2935449f4263bd486f538])
def n10x3:=(B n10d3)
def n10d4:=F Wd 370 (Y n10w 386 512 [0x7eeadea8f7ab1])
def n10x4:=(B n10d4)
def n10d5:=F Wd 370 ((U 512 56 [0x429bcaf]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L:Lo n10R n10T 6:=by
  have f1:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 0) rfl rfl
  have q1:L n10T 1 n10d1:=(f1 n10d1 (U 2 512 []) (by decide +kernel))
  have e1:3 = n10d1.length:=by decide +kernel
  have f2:=S n10cfg (nx:=n10x1) q1 e1 rfl
  have q2:L n10T 2 n10d2:=(f2 n10d2 (U 16 128 [0xe82e8e00287ed]) (by decide +kernel))
  have e2:17 = n10d2.length:=by decide +kernel
  have f3:=S n10cfg (nx:=n10x2) q2 e2 rfl
  have q3:L n10T 3 n10d3:=(f3 n10d3 (U 128 73 [0x62c1441a93a704f881a28d8c3b16447014e8899724fdb1321a9311206484c101bf002cc82322d401241000c]) (by decide +kernel))
  have e3:25 = n10d3.length:=by decide +kernel
  have f4:=S n10cfg (nx:=n10x3) q3 e3 rfl
  have q4:L n10T 4 n10d4:=(f4 n10d4 (U 128 73 [0xc820b7672c4f9e0f8e8d0a27c8411f3ce90823f7eddc04bf81c3284f3c773830c101075c1ae008a05304]) (by decide +kernel))
  have e4:3 = n10d4.length:=by decide +kernel
  have f5:=S n10cfg (nx:=n10x4) q4 e4 rfl
  have q5:L n10T 5 n10d5:=(f5 n10d5 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact AE n10B q5 (by decide +kernel)
def n11T:=0x36e036e036e036e
def n11R:List Nat:=[0,1,2,3]
def n11E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem n11B:Bp n11T n11R n11E:=by decide +kernel
def n11z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true),(0x9999,4,[0,3,2],false),(0xa5a5,6,[0,1,3],false)]
def n11z1:List SliceD:=[(0xc3c3,4,[0,3,1],false),(0xff0,4,[0,2,1],false)]
def n11Z:List SliceD:=(n11z0 ++ n11z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:AA n11R n11T n11Z :=
  (zAppend (show AA n11R n11T n11z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4271) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x563) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4622) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n10B n10L (by decide +kernel)) (zNil))))))))) (show AA n11R n11T n11z1 from zCons (mkMap (m:=0x4662) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4562) n1B n1L (by decide +kernel)) (zNil))))
def n11C:=(IC 32 (IC 16 (BC (JC 128 16 0x44028a65190c04542c0c11994242828484ca84040008)) (BC (JC 64 16 0x47e58d17a45e50b944a48c1210519922e5a48ba47a487961440b841c51c1))) (IC 16 (BC (JC 128 16 0x454174ca86e90dcb5112a624754430519ca0913a22528a82899509d11c9205282e5098b0a3ba)) (BC (JC 128 8 0x654074c08ae911ca03946424445050515134919a))))
def n11X:=cutIndex n11Z n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[]],[1,2,3,5,6,8,9],[0,4,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 56 7 9 n11X:=AC n11B n11tp (AB _ _) (by decide +kernel)
def n11w:Code:=K 129 0x1df9310f6907794e4c7191ad939325e48 512 455 [0x13ba5405b06021869af0680536e7324748cfd2c82d5f050a57d0d2c5d70b6584a14818c82133797c995c22548a8396f5caeb77a04c22b1081bddac7f3a8f04a20ba52284d410b819376]
def n11h:Code:=K 113 0x1d7d7247c98c64d32a5c6ca4d8b14 64 682 [0x6376ca21637d95d74c2eae5b5f5b2aa48336da65240f4e97857263625d4471be738228c1c92c81b80c4]
def n11d2:=F Wd 370 ((U 512 56 [0x5360cd7b94ecbe4bb9414be1f]).take 11)
def n11x2:=(B n11d2)
def n11d3_0:=F Wd 370 (Y n11w 386 512 [0x4f66776d8d7631a76cb013166163a83eb9c484d76d1f1de63e5086bf4c1778dea43f631edd03a22985db82e5547ec63db3b35ac63ea4827b83cd0b1a16ed7696,0x1cf41159717d12d73ae252e75c495c5f4485c6d2d51ae2b63654d688cb5bbc6f284ce680ed7398e3bcc3a5c5c56172e793aa16ae2c75195d68267ee9e0519e,0x572a526bf07558d591b63564ef16533973db4b85c6fefd3709d86ca149fb740dc2da3f6cefb3d8aab672902b96d715b394625c6f8f2e51d3e709cd8b8ac585])
def n11d3_1:=F Wd 370 (Y n11w 386 512 [0xb7890e232fd3f34593aa])
def n11d3:=(n11d3_0 ++ n11d3_1)
def n11x3:=(I 64 (B n11d3_0) (B n11d3_1))
def n11d4_0:=F Wd 370 (Y n11w 386 512 [0x27d6ecf94843e50ed4dbcc2cd3f11031f2a087fda2ca303e5010ffa639a10980d02ca8e4ee39065da5b349ca092e72b820b9d76303d73db5c7ca221f5d8c0e5,0x4f95443e53454f94ce53e53314f9a11fda785ad1654727640fd8d3db5c7ca3d9f2b98f945b53e515d4fa8e8ecaca7ca2aa9f342137a2ca8e4ee18da0ea3aec6,0x3ed446051941ec0d27a2fda796ad3ca94c341edc26fc48e66c8f94363e55ecdbcc75223b])
def n11d4_1:=F Wd 370 (Y n11w 386 512 [0x1f69e50a63962473368e684341edae3fef3b1f3c7b35f31cf7319eb6663683aec635f51d76ecd7c831aca8fef182ef394175c6ff49b79a07d491e490980d59496,0x55581b3ce9e162e2e8be51b40b2b8cae2e995d6d04c5ff51b7fb0e0571afadd98626034ae3e53b1f2b74caeb632bb2c04ce5707d717fd26d5985f1d46be6f66d,0x795c405ce4dc72b55e3e7938a7cf330f573947cae4262f985f1d43a5c6af935f1d47caeb1b7db8e5fab1cbb578f9])
def n11d4_2:=F Wd 370 (Y n11w 386 512 [0x5a05fa7b74e6d4355871f5ca4536f49953ebb74fae221f5c2c7d73363635745cfd7c2fba151afa65a9afa206deb8d7d436ef3c3ae212e7815c7cda763ebb0996,0x18e5f6a8f95d63e68472770d361c7caab43672b8a6b9cae292e72b89eb9cae272e7f4a3e54313573ce98f2f5a7b6b8fae2cab3637ae22ae340be8dbd2e14eb2a0,0x7937c7cf0b1ef1abe4fd391d47cabd9b79e3e53b1f2b779b395c5e5ce52d14fc929fb07b01c0ae3e4deedb672b8b8b9cae2d2e736b8b2b9cae2bae265f])
def n11d4_3:=F Wd 370 (Y n11w 386 512 [0x141ae72b904b9edae2262315c5dce571f573ce9e3dae72b8eeb8be51b79ec2672b8e8b9fd3c735cf3a63db5c2d8be51f2b8d2b9cae342e3405715b17ca36f3c7b,0x4ae502e79d3c9e5ce5726d717fd46dfec773aae76ce572557395c925cfe9e48ae7f4a3e510ab67f49b3f3a63db5dbb9cae462e72b916b9cae452e72b912b9cae,0x18e4d8d8dbcdecdbc9d9b79a21b49b86db5607ca6929f299ca6dfec7f4dc73423b9d5103e530d4f94c153e52f94f94bb53e52cd7b2b2bca3f6d729173d8ae6b67,0x79772c72ea58ee658e5cab1cb8951b79])
def n11d4_4:=F Wd 370 (Y n11w 386 512 [0x1f2a5a7942d3c8569e3eb4f1c5a78a2d3c4569c494f0d530df0858afa82b2a06817edc787822c3817dc797ad3db371cbf96397d2c72f958e5ecb1cbc9639782ae,0xcec37c4549b7fb0df3b6cfce9367fd2fd536f2c43fe976a9b799b1b79a068c0fdff63c9d61be4908cba37f744de146fb51ae14ac282a8a0a3a8288be9e56b4,0xaf97429af972a9af99b1af98e7894162f9436c6af9bde2f98e6823bc5f2a898be532d717fd4433fa51f28875b1bca5c2e3794b45cf355])
def n11d4_5:=F Wd 370 (Y n11w 386 512 [0x5abfe9c4cda232e119745f8517ed45b8529ca05e93c2fcb9617e56b0b0712136817ed9b57e17fd85f9728e9fec1e1c9b3fe97da9af9622])
def n11d4:=((n11d4_0 ++ (n11d4_1 ++ n11d4_2)) ++ (n11d4_3 ++ (n11d4_4 ++ n11d4_5)))
def n11x4:=(I 192 (I 64 (B n11d4_0) (I 64 (B n11d4_1) (B n11d4_2))) (I 64 (B n11d4_3) (I 64 (B n11d4_4) (B n11d4_5))))
def n11d5_0:=F Wd 370 (Y n11w 386 512 [0x5301a0583d3fb4f5da785a98e7891c9b8e6823e51d9f2881a6c8de0fe951ca21c7ca163e5472ba18f951cae063e5472b8c0f951cae5da5b1bcae07ae3795c0e5,0x1edd3e570b1f2b998c3395c04c5f28ffa61a04d91b9179383fa0f5d078629a73025a726d472960bc7cae51a9f2b9d8caeb63e57431f2b998f9e063e57182ef174,0x3cae6b1f2b8ba7caeb63e57330367286cb9cae82672b848b8be51ff68dc8be69c9b5c7ca])
def n11d5_1:=F Wd 370 (Y n11w 386 512 [0x151cab08e510e3e575b1f2ba199b1a0f46f2bb1b17e17ca3ebb779c9b51d10e3eb9d8f95dba7cae163e573365b398e570f5717ca36f30dc8be69df74e4dae06,0x18e510e3e573b1f2bb74f95c2d6d9cae2dae75c595c5f28d37a3722f9a726d472ac38f95cd63e576e9f2b8ba7cae163e575b4367289ab8be51a6c8de0fe9a72fb,0xff4d397daeddc6f2b8899fd2a394438bb9caec2672b8e6b89b23783fa69cbed70b672b8f78be51f2bb9b3fa0f5d34e4da])
def n11d5_2:=F Wd 370 (Y n11w 386 512 [0xb41fd07ae9a726d581f29a2a7ca66a9ff68dc8be69c9b443b1bcae522e7f4a8e510e6b62f98e4da3fed1bca8e55873b672b922b9caab62f98e4da34d91bcaedd,0x14d91ab07ec1e00a3283d80e00d27a3722ffb4f3b46fae98683d1bcdb84d91bc1fd34e5f66e397eac72c48e5dab1cb9d6399b473411f286c7cabd9f28ecf95443,0x3ca5bae72968b8dfec79d27e5eb1e4915f5c89b2565723408c0])
def n11d5_3:=F Wd 370 (Y n11w 386 512 [0x5301a05f85ff49afc2f91d3e5f6ab17cabde2f9443395d6])
def n11d5:=((n11d5_0 ++ n11d5_1) ++ (n11d5_2 ++ n11d5_3))
def n11x5:=(I 128 (I 64 (B n11d5_0) (B n11d5_1)) (I 64 (B n11d5_2) (B n11d5_3)))
def n11d6:=F Wd 370 (Y n11w 386 512 [0x2be56260340bf4fed3d74c72fb8e4da3e5581f2887672b9ad9cae76ce576ee72b8bb9cae16ce575b672ba1b395ccd9caecb672b81b395c619cae5de728f95c96])
def n11x6:=(B n11d6)
def n11d7:=F Wd 370 ((U 512 56 [0x9dc29bcaf]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 8:=by
  have f2:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 1) rfl rfl
  have q2:L n11T 2 n11d2:=(f2 n11d2 (U 64 85 [0x26]) (by decide +kernel))
  have e2:3 = n11d2.length:=by decide +kernel
  have f3:=S n11cfg (nx:=n11x2) q2 e2 rfl
  have q3:L n11T 3 n11d3:=(A (f3 n11d3_0 (U 64 85 [0xb26ea69234cbeb9e391aa9a6c93186e06ad5cb1eb3cba]) (by decide +kernel)) (f3 n11d3_1 (U 64 85 [0x9aa]) (by decide +kernel)))
  have e3:67 = n11d3.length:=by decide +kernel
  have f4:=S n11cfg (nx:=n11x3) q3 e3 rfl
  have q4:L n11T 4 n11d4:=(A (A (f4 n11d4_0 (U 128 73 [0x420f1039a026c240001dfb910e4a867a1c3bd709c3870000387b21d95a32043150e0003366100bb6621c8400e1d010011e0066104470e3c006180f0ed25bb560,0x33660003f88202800e1c07702043f70ec840582fa190481c08a14fa2f4342038ae6c00b234079870200041d9b9d8874042421000d081014d1ac61f188]) (by decide +kernel)) (A (f4 n11d4_1 (U 128 73 [0x1506043d0013804da53e88a153c04d013024692002482c00000de0b7811925dba90e81b970e0aca0b183462a00008090c00179143870c6400002012017b04074,0x41e3da0e1c000001ec06015d000549bd264001000020008a262f80c161aa060200183021a9848c54484]) (by decide +kernel)) (f4 n11d4_2 (U 128 73 [0xa07bc26b2000002044c270003059bda301950a75e8724883060dca71218f4783162db729c56ede6c2c19e4fd83070e15727b8193db180c3101e240cd004019e,0x2803079c004919ebe61e583200002c060c00000ca0d000002800a00900eb153c50204081013690d03]) (by decide +kernel)))) (A (f4 n11d4_3 (Y n11h 56 128 [0x74f4fc0a3facc7adf658f4a74daf3ad5d3db9e4ffcbf548e309cf9c27f3e370273ec83c613d7c9be39c7ccb467e69e7e719563b8fff2fddb4d5ac97]) (by decide +kernel)) (A (f4 n11d4_4 (Y n11h 56 128 [0xeb8aa03d55d47fbafaaba7be6f9fcf8c537373997373ab78a2bb7b3c6bdff6d3c561615f877bc5ddf2b13c7fc4aaffbbe2b86c1449c4e0d2271c4f8513bdff7c,0x13b3f028f856cf5fa96ececc99f5a30f1d21e30e3bde8bc618c20fe9f9b33a709ca8ae2a80f1574f4f1]) (by decide +kernel)) (f4 n11d4_5 (U 128 73 [0x1b0a043051004b070e183800d303000a0430600190000e1832b0c8257a541a486370445f0a142c936a828f01882e7461aa230c025a3cc1400ea40870aa20014c,0x2844c142f54c0409b0b6c2854c9bc85]) (by decide +kernel)))))
  have e4:342 = n11d4.length:=by decide +kernel
  have f5:=S n11cfg (nx:=n11x4) q4 e4 rfl
  have q5:L n11T 5 n11d5:=(A (A (f5 n11d5_0 (Y n11h 56 512 [0x4a545133c89b24632348f0f9787646affb99e7b0428004180fa2240832252a2002043f8877b22d60815ff7a8dbebf4772b2ad50eafc388750e6d7d56a3579d7a,0xa28a252c653aa7532945591b2cd653aa75305eaffb9536fce095b725a95cc7d12e296652829ce294a89424a89314b65b594526c52557f9666dac6d052a2891e,0x25f8c723665af97d9e6f3dcc27c5dbdfb3c5f5fb2fabd1cae5f6529d3e92e14cc17bf73364f6dcaad1ceb7e1a3f9ea2ff7ffd75f68952296654404513bc7491,0xf01dfbdd045b844a544871f22ac63aeee95dcebb7d76faeeec7f1a62945f873ac0b122578a7b8a6891bbb857776faedf5e9a2894a62822769145129633048986,0x9f62a25294c504e51c2296ca53fc3e394b57e66bff6529787d1e194a52b45299229860d96ca52da26d8bf868dd92645126471918ecb65b296ee7722dc72f47df,0x10508a315129ba37c880083004b8fb1d6bf60f11a63e44eb97fe1f4411a3cc0b77e6a81023c423086ee15dd2b2a254400112951ffd94b77776524450478a52912,0x3ae690d7d6cc86e63e9030ddd43dddc750f77776774ff202d475315d9bfffffff94e254728c17bf77777776544a529414b914a6b88502a45e197d84f31b62906,0xecd988491701a41929041504d0f6902bff6ffb1bbba8600d9d9bbb7fea46dda75bb4cbfdd43d9dddd43dd93cbedfddde8ab51f4cbf7b1bb50d6e80375f50d43d,0x1e9aba66fe649dd6f7ffef91620410724e40411124a0129040c95b0f7f61294610c602183fc87ba4492b21a2ac52321a4243d43d42c8c86ea46e3775136a190a9,0x18d4160ffb08638edd4775a380ff27e9247941495ba4ecec94ca72427e8acd9755fa491a9fddff73bbf9f733662d6ccf302b84f5ef596d5aa5e4e498937722dff,0xf8ae2a89596b376cfcb6fb6e2c9640024a59bbbf65b296eeeee450ca4945122534a594749364d5676ffb93f0fffe7f249a3ca676fffdfe191a453b460218d010,0xeaaa2dfbd90dbaa9837fec2a]) (by decide +kernel)) (f5 n11d5_1 (Y n11h 56 512 [0x10e6610e06c141ff84203858210c61ddc715557638b992e57566b118e38e38c5771a4d79da2924aa917fb7f86473735655955cdce6639d6e9931ece2724dc9df,0x1922724629ff8938175449dfd917b665ff20b749ccbfac6e510e50e400009434391a36750f5696ad6d1a36750f40d59cb6b668d9d9bbb7fe92a2855b05cd032ba,0x7f367c214ec181af20857d70c61c187fb6c1bbc181a0a5ed03e4ebfffffe4924927fff4bc24ae69c5fcbf3a7269e9a4d273249a9ad32449fcd26b9927f35c493,0x59114668d343997638b1e67ce68499b39b994227cd099939b1261cca98d492492492483ba32ec719c71bced37275fffe068398540f9b3f030b060afe0b020f2f,0x210dffee6f49ab0e6a5f5fafd4556fa94e41f9f598b39ad44ef8a053275a3dab4e6ad7e797dc9a1ad7874df5fad4f5eacf3ea8590939b9b9a167364cc587133a,0x334bf56ffb8a80e7fadf6f531af38aa7531111ead591daeee4e647d586de64325637670c1d54562a000346b5ed6c5b777eeeeeef6ef7dffa0f93cfefb1787ae3,0x7f9ff03caa30d927fffe34680001ad39cb6cccceccecccc94e4579471b8e0e6618eed7f188f11471c610c9dd9532a4e3a6b49132455bd4562a2ad6324a733ce3,0x38784610c7fa1e78c5bbf785ff77dbad89915ffbbefffea184c8accc6295ae95df8be9883a2bff5bf15a4d13ad5075d26fd8915aeba2bf24b59bb2d7c3a90b57,0x23760358bdfa3cecdddbff5ed6c96f3cc624ffb75f24af3ad5b20f27336015f993e95744cf8a42e4f99ed3ded5646c924bff5e5bbf7a5de77fde52227adde50b,0xc4a865bbb11afc89ced2ed62d098737b51423b79e6456b041108b7cdaf1ae29d81d3bbb704af6f746d4adff766fdd937fdd]) (by decide +kernel))) (A (f5 n11d5_2 (Y n11h 56 512 [0xccbfb73ab46ec561ffbd1b3b37ffff0000006eca8a2944ebbbf777777aeb77eff77dfd8bc4d718437fa66ee8b76257ddbd403dd7eff0fb668abd318d442d7c3a,0x976e736a3ee79ffce3785e38d5ec5e0eff825778ad7300d357f3f01a83f777bbff7bb3e68aa334a994e3579394d4194eb9429eec926335f85dad52b158a07586,0x3b7f60da9db366fe66bffffe3764e8d9b37740f7f669eca69bb5d959bba62ad96ca229ec9d94cfcb192fdbfd1598c17bf7289b77d6451fb5905e0f497320358a,0x5bf68ff667764ddddbb85b7bbef6f7eb9cecba9ddd1b3667766eee99eb75ef6fefd64d2c86b7ad7d4fbb7777765b6eb9a9886d8af339eff665f96ce5a7f366,0x51d57e565554d95d6fafb1feab24a36af4e0a4f6baddd25b3bd7ebeeef5d6eee69eccadd9a36766ec9bbba6bae56cc6f7f76610dbd9d9bf9aaff7fff7fffecbe,0xf95b5638077fe8eac9202aab15aeb63ebef5b096aa90fb3a3eb0cacebadde2f3cd6f5d16ac9202a6b05f8fffff88ae899249b26809249a900918bebec49aaec9,0x4df6029999d345d43b4d5555999d33745daff50ad399997fcd4a7d44265cad168abacb623cf3d93907bd31bdb2a9f5f5f69b84b6f7e7b9328bda8389527ade,0x148d8ca69fd4251c249cae1f618d534490aeab2664001555557157199903ebee3ce60135ab1d11b8f2f4da4a3245d19b32ed3d3d3465a72c95759284c3aa8947e,0x7aaacd9333366baaab48687efd9de3a45eb1147ad7593253d502fbf5d3556f7bf0f7bbbbc3d6acef5bdd9248e7248e6346eeab3d8f6bf86bd9cec2d1592a4849,0x23dfb3c577f39e79ff39999775b54b5d75629ae5c33e0fcbbbc1d84377bb762ee9326834aeaabc38fbbef5f89bdddde26bbbd5fc992346eefb3adfffceb7ff5,0xea9b9a55e6cea893c6f20b763368ac9a1d200d1b8e3f5f606ee9c564cce9ccc8d1bbb38e35dbdfb84476b1762aacde7b9299f0fb3cdf5f6cca852f6bcde34c2,0xc66c4018cc8c655c55c6640000834a7acf47298f3c71999240340d9b340000924d6ad3fb6491d96d6ad9b379eafffffffff55493369459f12bb264be29958e32,0x3248001249efffffffffff92476db68b66cde7ebffffffffd2321e38c8c71c40c71c6cb629fb1c713ed8db1]) (by decide +kernel)) (f5 n11d5_3 (Y n11h 56 512 [0x40f7fffffe346b8adbcdbfffcd57ef2bffd255c6ef285e26118431fe60915f51e9c718436c9fd7f1811c78bb15471c71842000000e19595aeb55efffffffffff,0x10a9a52c108010df650410852b6360c61086d97e1fe6cffce3c1c6f4bffffcd275faf9c6afaf947d1367c3fff9c7838f8437838ff79de356d7da38d616128c0,0xfc18633cc508438308533017cc10dca18c9c707dfc4c9481e20d09a30630dfec051b0abf431900f5ae304a4005758dbdfffffc31863fff0008c218ce5143fe0e,0x1e1]) (by decide +kernel))))
  have e5:202 = n11d5.length:=by decide +kernel
  have f6:=S n11cfg (nx:=n11x5) q5 e5 rfl
  have q6:L n11T 6 n11d6:=(f6 n11d6 (Y n11h 56 512 [0x94a007714604187f13a23cff8a714225d64cac915926b03c88d003a88b02043e88910e1f94e285fddf0fdd936f7642bdd92af77ff9b972eeda35ddb52bbbbbb,0x9ae924ccb429996ad33373e7cdc82a464802c40cb18e1a578ab699a305a0770ea33c6284138265f8b3695a2e5aee8cb18e92ed3617a9d036cb57de5baf40f6,0x7c924921e68758ab69f23ddb15924d3b43f87d1f63d477a4934e91e2d126b969364933727727d7b5e49a2492641523742661be9207b0f23846d84c926a8d31b2,0xa362b49291f2323a49191d7bb4a5ef41fbf77afffdd8bbd5cd5deb3735977affeeec4924800124884a0000124883a206404859054c924655246b524c9dc9e3de,0xa9e524009104121dd00bcac0e1f1702c4994fd252d15e4f49ba2b24994c4418812824ec9aa741c932979192724cc265573d32acccc92e7abe6d540469927242,0x1f3febdbfed7bfeffbfe818d52c256ca3b55f6a5ed575bc857fffffebffff8ffba2ffe4e7ffde54fffbfffe0000b100004b47595329a0000359eb3544a5947236,0x3ec5ddbaabbbffacabbb6c5777244146b9732da525ab8b5336adedf76bbbdfbf7fddaeafc5deba6bbd9b9b2ef7ff776000000988ed2d259c3ffffffffffbfe7f,0x17ccc79874c93a8e98d6fdb9f37a0000009a8ef31261dfdd8ffdfbf7efff372e5ddac6bbb6cd7764faeed0749932a58b32fe5f53318149f76c2bdff24ffddb06,0x1fd757e00000d0cf826ed675a0050d204d79d009d30c340000fb3fb366cbeb51f332dfa958587dc38bd425264ca9ad645b333632682675db4cecccc9ab388f10e,0x6499993fd27ea5e94b8a999000025ece499f273a6e7273e6e55b2426d4b690b1b26ecdabf345ff1ff9ff9ea78b93726649c8f136e635eff255fffffec1bffff,0x5c933a9324923268b489d1127f4e39897927972491814574919b72defce37fc7924f3aa22fce199b28afffecbbc92726dffffffff9ffffc93224924cc80049e6,0x170cbf95f24a6e4b8bdf435e7fffc9f9e0db3b20aabfffb4ae0c53ae09d8f538e63dfffca7142fc7ffe0ffec2bfe94bfebbbc872a482437d2492454c668c13d6,0x91a80cec84922c249cdd97319630c6391522e889a473478cdf9c14b7a06e9e100000658c7067c13d1f23dcf59c9322eb5ac71777d6c5814622d009d70bcef3,0x129c4f8a122243dfbf67e40e14060abbf7d40cf4020a08fb3fa7cd2649249048aca49234e80c93c209fa492792797014a]) (by decide +kernel))
  have e6:24 = n11d6.length:=by decide +kernel
  have f7:=S n11cfg (nx:=n11x6) q6 e6 rfl
  have q7:L n11T 7 n11d7:=(f7 n11d7 (U 128 73 [0x1ebb9d2603a9b1dfbc971a139713e645244a54482fa443]) (by decide +kernel))
  exact AE n11B q7 (by decide +kernel)
def n12T:=0x2e002e002e002e
def n12R:List Nat:=[0,1,2,3]
def n12E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n12B:Bp n12T n12R n12E:=by decide +kernel
def n12Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok:AA n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIndex n12Z n12C
def n12t:Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp:TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg:Cf n12R n12T n12E n12t 0 4 12 n12X:=AC n12B n12tp (AB _ _) (by decide +kernel)
def n12w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n12d3:=F Wd 370 (Y n12w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L:Lo n12R n12T 4:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3:L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  exact AE n12B q3 (by decide +kernel)
def n13T:=0x3ce03ce03ce03ce
def n13R:List Nat:=[0,1,2,3]
def n13E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n13B:Bp n13T n13R n13E:=by decide +kernel
def n13z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n13Z:List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok:AA n13R n13T n13Z :=
  (show AA n13R n13T n13z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n2B n2L (by decide +kernel)) (zNil)))
def n13C:=(BC (JC 16 4 0x23121108))
def n13X:=cutIndex n13Z n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 4 7 9 n13X:=AC n13B n13tp (AB _ _) (by decide +kernel)
def n13w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n13d4:=F Wd 370 (Y n13w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 5:=by
  have f4:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 3) rfl rfl
  have q4:L n13T 4 n13d4:=(f4 n13d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact AE n13B q4 (by decide +kernel)
def n14T:=0x13c013c013c013c
def n14R:List Nat:=[0,1,2,3]
def n14E:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
theorem n14B:Bp n14T n14R n14E:=by decide +kernel
def n14z0:List SliceD:=[(0x5555,6,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xf0f,4,[1,0,3],false)]
def n14Z:List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok:AA n14R n14T n14Z :=
  (show AA n14R n14T n14z0 from zCons (mkMap (m:=0x6420) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6204) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6024) n0B n0L (by decide +kernel)) (zNil)))))
def n14C:=(BC (JC 32 9 0x8e1450a18504242106208))
def n14X:=cutIndex n14Z n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[2,3,4,5,8],[0,1,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp:TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg:Cf n14R n14T n14E n14t 9 5 11 n14X:=AC n14B n14tp (AB _ _) (by decide +kernel)
def n14w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n14h:Code:=K 19 0x6b268 16 1024 [0x3176542980]
def n14d6:=F Wd 370 (Y n14w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L:Lo n14R n14T 7:=by
  have f6:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 5) rfl rfl
  have q6:L n14T 6 n14d6:=(f6 n14d6 (Y n14h 9 16 [0x96ce4d8dd43733cfcc7e5]) (by decide +kernel))
  exact AE n14B q6 (by decide +kernel)
def n15T:=0x2ce02ce02ce02ce
def n15R:List Nat:=[0,1,2,3]
def n15E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n15B:Bp n15T n15R n15E:=by decide +kernel
def n15z0:List SliceD:=[(0xaaaa,3,[2,1,3],false)]
def n15Z:List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok:AA n15R n15T n15Z :=
  (show AA n15R n15T n15z0 from zCons (mkMap (m:=0x6341) n2B n2L (by decide +kernel)) (zNil))
def n15C:=(BC (JC 16 1 0x0))
def n15X:=cutIndex n15Z n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp:TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg:Cf n15R n15T n15E n15t 1 6 10 n15X:=AC n15B n15tp (AB _ _) (by decide +kernel)
def n15w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n15d3:=F Wd 370 (Y n15w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L:Lo n15R n15T 4:=by
  have f3:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 2) rfl rfl
  have q3:L n15T 3 n15d3:=(f3 n15d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n15B q3 (by decide +kernel)
def n16T:=0x35a035a035a035a
def n16R:List Nat:=[0,1,2,3]
def n16E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem n16B:Bp n16T n16R n16E:=by decide +kernel
def n16z0:List SliceD:=[(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false),(0x9999,6,[0,2,3],false)]
def n16Z:List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok:AA n16R n16T n16Z :=
  (show AA n16R n16T n16z0 from zCons (mkMap (m:=0x6240) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n10B n10L (by decide +kernel)) (zNil))))))
def n16C:=(BC (JC 64 7 0x11e14585041840218))
def n16X:=cutIndex n16Z n16C
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp:TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg:Cf n16R n16T n16E n16t 7 6 10 n16X:=AC n16B n16tp (AB _ _) (by decide +kernel)
def n16w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n16d5:=F Wd 370 (Y n16w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L:Lo n16R n16T 6:=by
  have f5:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 4) rfl rfl
  have q5:L n16T 5 n16d5:=(f5 n16d5 (U 8 170 [0x30a2124904c2124d2090249]) (by decide +kernel))
  exact AE n16B q5 (by decide +kernel)
def n17T:=0x22e022e022e022e
def n17R:List Nat:=[0,1,2,3]
def n17E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n17B:Bp n17T n17R n17E:=by decide +kernel
def n17z0:List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false),(0xaa55,4,[0,1,2],false)]
def n17Z:List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:AA n17R n17T n17Z :=
  (show AA n17R n17T n17z0 from zCons (mkMap (m:=0x4271) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x642) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n3B n3L (by decide +kernel)) (zNil)))))
def n17C:=(BC (JC 32 4 0xc4100))
def n17X:=cutIndex n17Z n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 4 5 11 n17X:=AC n17B n17tp (AB _ _) (by decide +kernel)
def n17w:Code:=K 23 0x7391c4 512 455 [0x854ec3582bad71bd3212dc95e4c]
def n17h:Code:=K 9 0x1b0 8 1365 [0x44c8]
def n17d2:=F Wd 370 ((U 512 56 [0x4289825]).take 3)
def n17x2:=(B n17d2)
def n17d3:=F Wd 370 (Y n17w 386 512 [0x5f70b98c9f1d])
def n17x3:=(B n17d3)
def n17d4:=F Wd 370 (Y n17w 386 512 [0x12babee627c84f99d])
def n17x4:=(B n17d4)
def n17d5:=F Wd 370 ((U 512 56 [0x9dc29bcaf]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 6:=by
  have f2:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 1) rfl rfl
  have q2:L n17T 2 n17d2:=(f2 n17d2 (U 2 512 []) (by decide +kernel))
  have e2:1 = n17d2.length:=by decide +kernel
  have f3:=S n17cfg (nx:=n17x2) q2 e2 rfl
  have q3:L n17T 3 n17d3:=(f3 n17d3 (U 8 170 [0x24]) (by decide +kernel))
  have e3:3 = n17d3.length:=by decide +kernel
  have f4:=S n17cfg (nx:=n17x3) q3 e3 rfl
  have q4:L n17T 4 n17d4:=(f4 n17d4 (U 16 128 [0x1526497600430]) (by decide +kernel))
  have e4:4 = n17d4.length:=by decide +kernel
  have f5:=S n17cfg (nx:=n17x4) q4 e4 rfl
  have q5:L n17T 5 n17d5:=(f5 n17d5 (Y n17h 4 16 [0x3a5f3a9d7a636c80170]) (by decide +kernel))
  exact AE n17B q5 (by decide +kernel)
def n18T:=0xaee0aee0aee0aee
def n18R:List Nat:=[0,1,2,3]
def n18E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n18B:Bp n18T n18R n18E:=by decide +kernel
def n18Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok:AA n18R n18T n18Z :=
  zNil
def n18C:=(BC [])
def n18X:=cutIndex n18Z n18C
def n18t:Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp:TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg:Cf n18R n18T n18E n18t 0 8 8 n18X:=AC n18B n18tp (AB _ _) (by decide +kernel)
def n18w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n18d3:=F Wd 370 (Y n18w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L:Lo n18R n18T 4:=by
  have f3:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 2) rfl rfl
  have q3:L n18T 3 n18d3:=(f3 n18d3 (U 2 512 []) (by decide +kernel))
  exact AE n18B q3 (by decide +kernel)
def n19T:=0x23e023e023e023e
def n19R:List Nat:=[0,1,2,3]
def n19E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n19B:Bp n19T n19R n19E:=by decide +kernel
def n19z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,0,1],true),(0xaa55,6,[0,1,2],false)]
def n19Z:List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok:AA n19R n19T n19Z :=
  (show AA n19R n19T n19z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4271) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x274) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n10B n10L (by decide +kernel)) (zNil)))))))
def n19C:=(BC (JC 64 6 0x81845a50008))
def n19X:=cutIndex n19Z n19C
def n19t:Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,2,3,4,5,9],[0,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp:TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg:Cf n19R n19T n19E n19t 6 6 10 n19X:=AC n19B n19tp (AB _ _) (by decide +kernel)
def n19w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n19d5:=F Wd 370 (Y n19w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L:Lo n19R n19T 6:=by
  have f5:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 4) rfl rfl
  have q5:L n19T 5 n19d5:=(f5 n19d5 (U 8 170 [0xb2caaa89a000040001000]) (by decide +kernel))
  exact AE n19B q5 (by decide +kernel)
def n20T:=0x2ee02ee02ee02ee
def n20R:List Nat:=[0,1,2,3]
def n20E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n20B:Bp n20T n20R n20E:=by decide +kernel
def n20Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok:AA n20R n20T n20Z :=
  zNil
def n20C:=(BC [])
def n20X:=cutIndex n20Z n20C
def n20t:Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp:TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg:Cf n20R n20T n20E n20t 0 7 9 n20X:=AC n20B n20tp (AB _ _) (by decide +kernel)
def n20w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n20d3:=F Wd 370 (Y n20w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L:Lo n20R n20T 4:=by
  have f3:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 2) rfl rfl
  have q3:L n20T 3 n20d3:=(f3 n20d3 (U 2 512 []) (by decide +kernel))
  exact AE n20B q3 (by decide +kernel)
def n21T:=0x733aa000733aa
def n21R:List Nat:=[0,1,2,3,4]
def n21E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,16,20),(3,0,8),(4,0,16)]
theorem n21B:Bp n21T n21R n21E:=by decide +kernel
def n21z0:List SliceD:=[(0xf0f0f0f,8,[0,4,1,3],false),(0x99999999,7,[2,0,3,4],false)]
def n21Z:List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok:AA n21R n21T n21Z :=
  (show AA n21R n21T n21z0 from zCons (mkMap (m:=0x48062) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x86244) n14B n14L (by decide +kernel)) (zNil)))
def n21C:=(IC 16 (BC (JC 16 16 0x69168123122121120163160141140166165106216118)) (BC (JC 16 8 0x6716414614714514416b16a1)))
def n21X:=cutIndex n21Z n21C
def n21t:Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[1,3,5,7,8,9,12,13,16,17,18],[0,2,4,6,10,11,14,15,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp:TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg:Cf n21R n21T n21E n21t 24 11 21 n21X:=AC n21B n21tp (AB _ _) (by decide +kernel)
def n21w:Code:=K 11 0x724 512 455 [0x2770a6f2bf0560]
def n21h:Code:=K 49 0x1f9327264e4c8 32 819 [0x139460f7358b525073148208317b5683]
def n21d8:=F Wd 370 (Y n21w 386 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L:Lo n21R n21T 9:=by
  have f8:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 7) rfl rfl
  have q8:L n21T 8 n21d8:=(f8 n21d8 (Y n21h 24 32 [0x63c869000887f7ef3f75c271fb6ebef5ad2c2b5cd3]) (by decide +kernel))
  exact AE n21B q8 (by decide +kernel)
def n22T:=0x25e025e025e025e
def n22R:List Nat:=[0,1,2,3]
def n22E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n22B:Bp n22T n22R n22E:=by decide +kernel
def n22z0:List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true),(0x9999,4,[0,2,3],false),(0xaa55,4,[1,2,0],false),(0xcc33,4,[0,2,1],false)]
def n22Z:List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok:AA n22R n22T n22Z :=
  (show AA n22R n22T n22z0 from zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x247) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n3B n3L (by decide +kernel)) (zNil)))))))
def n22C:=(BC (JC 64 7 0x2821460418008))
def n22X:=cutIndex n22Z n22C
def n22t:Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp:TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg:Cf n22R n22T n22E n22t 7 6 10 n22X:=AC n22B n22tp (AB _ _) (by decide +kernel)
def n22w:Code:=K 21 0x1ce498 512 455 [0x4295f82b9c8c4b721a4c9bd3b]
def n22d3:=F Wd 370 (Y n22w 386 512 [0x4cc67765])
def n22x3:=(B n22d3)
def n22d4:=F Wd 370 (Y n22w 386 512 [0x137695e9c9d31])
def n22x4:=(B n22d4)
def n22d5:=F Wd 370 (Y n22w 386 512 [0x9d3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L:Lo n22R n22T 6:=by
  have f3:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 2) rfl rfl
  have q3:L n22T 3 n22d3:=(f3 n22d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n22d3.length:=by decide +kernel
  have f4:=S n22cfg (nx:=n22x3) q3 e3 rfl
  have q4:L n22T 4 n22d4:=(f4 n22d4 (U 16 128 [0x750510808]) (by decide +kernel))
  have e4:3 = n22d4.length:=by decide +kernel
  have f5:=S n22cfg (nx:=n22x4) q4 e4 rfl
  have q5:L n22T 5 n22d5:=(f5 n22d5 (U 16 128 [0x30306611011910443307802211]) (by decide +kernel))
  exact AE n22B q5 (by decide +kernel)
def n23T:=0x3dc03dc03dc03dc
def n23R:List Nat:=[0,1,2,3]
def n23E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem n23B:Bp n23T n23R n23E:=by decide +kernel
def n23z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xaa55,4,[1,2,0],false)]
def n23Z:List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok:AA n23R n23T n23Z :=
  (show AA n23R n23T n23z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n1B n1L (by decide +kernel)) (zNil)))))
def n23C:=(BC (JC 32 7 0x23a585114889c4100))
def n23X:=cutIndex n23Z n23C
def n23t:Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp:TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg:Cf n23R n23T n23E n23t 7 7 9 n23X:=AC n23B n23tp (AB _ _) (by decide +kernel)
def n23w:Code:=K 23 0x7c8e44 512 455 [0xb960ae95c57cb2024110b7a770a]
def n23h:Code:=K 15 0x7990 8 1365 [0xe5eb10]
def n23d3:=F Wd 370 ((U 512 56 [0x9dcb214af]).take 4)
def n23x3:=(B n23d3)
def n23d4:=F Wd 370 (Y n23w 386 512 [0x278bc34bfc175fc165])
def n23x4:=(B n23d4)
def n23d5:=F Wd 370 (Y n23w 386 512 [0x60b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L:Lo n23R n23T 6:=by
  have f3:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 2) rfl rfl
  have q3:L n23T 3 n23d3:=(f3 n23d3 (U 8 170 [0x5]) (by decide +kernel))
  have e3:1 = n23d3.length:=by decide +kernel
  have f4:=S n23cfg (nx:=n23x3) q3 e3 rfl
  have q4:L n23T 4 n23d4:=(f4 n23d4 (U 8 170 [0x21781e0c8]) (by decide +kernel))
  have e4:4 = n23d4.length:=by decide +kernel
  have f5:=S n23cfg (nx:=n23x4) q4 e4 rfl
  have q5:L n23T 5 n23d5:=(f5 n23d5 (Y n23h 7 16 [0xc7bfd7cfaaaaa871c01c]) (by decide +kernel))
  exact AE n23B q5 (by decide +kernel)
def n24T:=0x7f007f007f007f0
def n24R:List Nat:=[0,1,2,3]
def n24E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n24B:Bp n24T n24R n24E:=by decide +kernel
def n24z0:List SliceD:=[(0xaaaa,4,[2,1,3],false)]
def n24Z:List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok:AA n24R n24T n24Z :=
  (show AA n24R n24T n24z0 from zCons (mkMap (m:=0x6241) n0B n0L (by decide +kernel)) (zNil))
def n24C:=(BC (JC 16 5 0x4714412312110))
def n24X:=cutIndex n24Z n24C
def n24t:Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp:TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg:Cf n24R n24T n24E n24t 5 7 9 n24X:=AC n24B n24tp (AB _ _) (by decide +kernel)
def n24w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n24d4:=F Wd 370 (Y n24w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L:Lo n24R n24T 5:=by
  have f4:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 3) rfl rfl
  have q4:L n24T 4 n24d4:=(f4 n24d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact AE n24B q4 (by decide +kernel)
def n25T:=0xf70fa000f70fa
def n25R:List Nat:=[0,1,2,3,4]
def n25E:List (Nat × Nat × Nat):=[(0,0,1),(1,13,15),(2,0,4),(3,1,9),(4,0,16)]
theorem n25B:Bp n25T n25R n25E:=by decide +kernel
def n25z0:List SliceD:=[(0xaaaaaaaa,4,[4,2,1,3],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,6,[2,0,4,3],false),(0xffff,4,[3,0,1,2],true)]
def n25Z:List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok:AA n25R n25T n25Z :=
  (show AA n25R n25T n25z0 from zCons (mkMap (m:=0x38561) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x68214) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x2875) n20B n20L (by decide +kernel)) (zNil)))))
def n25C:=(IC 16 (BC (JC 32 16 0x428a0c58e2c51618b0451a28b1c33459224710104608)) (BC (JC 32 2 0x1ae2d31)))
def n25X:=cutIndex n25Z n25C
def n25t:Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[1,3,4,5,6,7,12,13,14,16,17,18,19],[0,2,8,9,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp:TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg:Cf n25R n25T n25E n25t 18 13 19 n25X:=AC n25B n25tp (AB _ _) (by decide +kernel)
def n25w:Code:=K 11 0x724 512 455 [0x2770a6f2bf0560]
def n25h:Code:=K 37 0x1ec9c993c0 32 819 [0x1e5183dcd62d483148248460]
def n25d6:=F Wd 370 (Y n25w 386 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L:Lo n25R n25T 7:=by
  have f6:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 5) rfl rfl
  have q6:L n25T 6 n25d6:=(f6 n25d6 (Y n25h 18 32 [0x7d79ffc7efdbacbcc28a05016b533e63219f4ba50]) (by decide +kernel))
  exact AE n25B q6 (by decide +kernel)
def n26T:=0x2eeeee002eeeee
def n26R:List Nat:=[0,1,2,3,4]
def n26E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,18,22),(3,17,25),(4,6,22)]
theorem n26B:Bp n26T n26R n26E:=by decide +kernel
def n26Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok:AA n26R n26T n26Z :=
  zNil
def n26C:=(BC [])
def n26X:=cutIndex n26Z n26C
def n26t:Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,21],[0,4,8,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp:TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg:Cf n26R n26T n26E n26t 0 16 16 n26X:=AC n26B n26tp (AB _ _) (by decide +kernel)
def n26w:Code:=K 11 0x724 512 455 [0x2770a6f2bf0560]
def n26d4:=F Wd 370 (Y n26w 386 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L:Lo n26R n26T 5:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4:L n26T 4 n26d4:=(f4 n26d4 (U 2 512 []) (by decide +kernel))
  exact AE n26B q4 (by decide +kernel)
def n27T:=0x8ae08ae08ae08ae
def n27R:List Nat:=[0,1,2,3]
def n27E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n27B:Bp n27T n27R n27E:=by decide +kernel
def n27z0:List SliceD:=[(0xcccc,4,[2,3,0],true)]
def n27Z:List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok:AA n27R n27T n27Z :=
  (show AA n27R n27T n27z0 from zCons (mkMap (m:=0x4216) n6B n6L (by decide +kernel)) (zNil))
def n27C:=(BC (JC 16 1 0x0))
def n27X:=cutIndex n27Z n27C
def n27t:Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[1,2,3,5,7,11],[0,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp:TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg:Cf n27R n27T n27E n27t 1 6 10 n27X:=AC n27B n27tp (AB _ _) (by decide +kernel)
def n27w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n27d4:=F Wd 370 (Y n27w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L:Lo n27R n27T 5:=by
  have f4:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 3) rfl rfl
  have q4:L n27T 4 n27d4:=(f4 n27d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n27B q4 (by decide +kernel)
def n28T:=0x1aa01aa01aa01aa
def n28R:List Nat:=[0,1,2,3]
def n28E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n28B:Bp n28T n28R n28E:=by decide +kernel
def n28z0:List SliceD:=[(0x3333,4,[0,2,3],false)]
def n28Z:List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok:AA n28R n28T n28Z :=
  (show AA n28R n28T n28z0 from zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zNil))
def n28C:=(BC (JC 16 5 0x4714412312110))
def n28X:=cutIndex n28Z n28C
def n28t:Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp:TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg:Cf n28R n28T n28E n28t 5 5 11 n28X:=AC n28B n28tp (AB _ _) (by decide +kernel)
def n28w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n28d4:=F Wd 370 (Y n28w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L:Lo n28R n28T 5:=by
  have f4:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 3) rfl rfl
  have q4:L n28T 4 n28d4:=(f4 n28d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact AE n28B q4 (by decide +kernel)
def n29T:=0x77a077a077a077a
def n29R:List Nat:=[0,1,2,3]
def n29E:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem n29B:Bp n29T n29R n29E:=by decide +kernel
def n29z0:List SliceD:=[(0xaaaa,4,[2,3,1],true),(0x3333,4,[3,0,2],true),(0xcccc,6,[0,2,3],false),(0xf0f,4,[0,1,3],true),(0xff,4,[0,1,2],true)]
def n29Z:List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok:AA n29R n29T n29Z :=
  (show AA n29R n29T n29z0 from zCons (mkMap (m:=0x4271) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x6053) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x653) n0B n0L (by decide +kernel)) (zNil))))))
def n29C:=(BC (JC 64 8 0x454509180891418200))
def n29X:=cutIndex n29Z n29C
def n29t:Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[1,3,4,5,6,8,9,10],[0,2,7,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp:TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg:Cf n29R n29T n29E n29t 8 8 8 n29X:=AC n29B n29tp (AB _ _) (by decide +kernel)
def n29w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n29d6:=F Wd 370 (Y n29w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L:Lo n29R n29T 7:=by
  have f6:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 5) rfl rfl
  have q6:L n29T 6 n29d6:=(f6 n29d6 (U 8 170 [0x2aea9651646144083619]) (by decide +kernel))
  exact AE n29B q6 (by decide +kernel)
def n30T:=0x3f7faa003f7faa
def n30R:List Nat:=[0,1,2,3,4]
def n30E:List (Nat × Nat × Nat):=[(0,0,1),(1,13,15),(2,11,15),(3,0,8),(4,0,16)]
theorem n30B:Bp n30T n30R n30E:=by decide +kernel
def n30z0:List SliceD:=[(0xcccccccc,8,[0,3,2,4],false),(0x99999999,7,[0,2,3,4],false),(0xa5a5a5a5,7,[0,1,3,4],false)]
def n30Z:List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok:AA n30R n30T n30Z :=
  (show AA n30R n30T n30z0 from zCons (mkMap (m:=0x84612) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x86422) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x86242) n29B n29L (by decide +kernel)) (zNil))))
def n30C:=(IC 16 (BC (JC 32 16 0x440b1858024612209084802821400b3059420620b08608)) (BC (JC 16 9 0x6716416b16a1691681461471451)))
def n30X:=cutIndex n30Z n30C
def n30t:Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[],[1,3,5,7,8,9,10,11,12,13,14,16,17,18,19,20,21],[0,2,4,6,15,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp:TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg:Cf n30R n30T n30E n30t 25 17 15 n30X:=AC n30B n30tp (AB _ _) (by decide +kernel)
def n30w:Code:=K 11 0x724 512 455 [0x2770a6f2bf0560]
def n30h:Code:=K 51 0x7e4c9c993c4c8 32 819 [0x2d5a4e5183dcd62d4941cc518820ce2e4]
def n30d8:=F Wd 370 (Y n30w 386 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L:Lo n30R n30T 9:=by
  have f8:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 7) rfl rfl
  have q8:L n30T 8 n30d8:=(f8 n30d8 (Y n30h 25 32 [0x31f5d0fefde7eebce380003b6b6b56eb2f34ca58c3ce4]) (by decide +kernel))
  exact AE n30B q8 (by decide +kernel)
def n31T:=0xbfafa000bfafa
def n31R:List Nat:=[0,1,2,3,4]
def n31E:List (Nat × Nat × Nat):=[(0,0,1),(1,16,18),(2,0,4),(3,16,24),(4,0,16)]
theorem n31B:Bp n31T n31R n31E:=by decide +kernel
def n31z0:List SliceD:=[(0x55555555,5,[2,1,3,4],false)]
def n31Z:List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok:AA n31R n31T n31Z :=
  (show AA n31R n31T n31z0 from zCons (mkMap (m:=0x86240) n28B n28L (by decide +kernel)) (zNil))
def n31C:=(BC (JC 16 11 0x6b16814314116716414614512312110))
def n31X:=cutIndex n31Z n31C
def n31t:Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[1,3,4,5,6,7,9,11,12,13,14,15,16,17,19],[0,2,8,10,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp:TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg:Cf n31R n31T n31E n31t 11 15 17 n31X:=AC n31B n31tp (AB _ _) (by decide +kernel)
def n31w:Code:=K 11 0x724 512 455 [0x2770a6f2bf0560]
def n31d5:=F Wd 370 (Y n31w 386 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L:Lo n31R n31T 6:=by
  have f5:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 4) rfl rfl
  have q5:L n31T 5 n31d5:=(f5 n31d5 (U 16 128 [0xa9876543210000]) (by decide +kernel))
  exact AE n31B q5 (by decide +kernel)
def n32T:=0x8e008e008e008e
def n32R:List Nat:=[0,1,2,3]
def n32E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n32B:Bp n32T n32R n32E:=by decide +kernel
def n32z0:List SliceD:=[(0xff,4,[0,1,2],false)]
def n32Z:List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok:AA n32R n32T n32Z :=
  (show AA n32R n32T n32z0 from zCons (mkMap (m:=0x642) n6B n6L (by decide +kernel)) (zNil))
def n32C:=(BC (JC 16 1 0x0))
def n32X:=cutIndex n32Z n32C
def n32t:Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[1,2,3,7],[0,4,5,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp:TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg:Cf n32R n32T n32E n32t 1 4 12 n32X:=AC n32B n32tp (AB _ _) (by decide +kernel)
def n32w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n32d4:=F Wd 370 (Y n32w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L:Lo n32R n32T 5:=by
  have f4:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 3) rfl rfl
  have q4:L n32T 4 n32d4:=(f4 n32d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n32B q4 (by decide +kernel)
def n33T:=0x3e003e003e003e
def n33R:List Nat:=[0,1,2,3]
def n33E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n33B:Bp n33T n33R n33E:=by decide +kernel
def n33z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n33Z:List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok:AA n33R n33T n33Z :=
  (show AA n33R n33T n33z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zNil))
def n33C:=(BC (JC 16 5 0x4614514214110))
def n33X:=cutIndex n33Z n33C
def n33t:Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp:TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg:Cf n33R n33T n33E n33t 5 5 11 n33X:=AC n33B n33tp (AB _ _) (by decide +kernel)
def n33w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n33d4:=F Wd 370 (Y n33w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L:Lo n33R n33T 5:=by
  have f4:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 3) rfl rfl
  have q4:L n33T 4 n33d4:=(f4 n33d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact AE n33B q4 (by decide +kernel)
def n34T:=0x2ae02ae02ae02ae
def n34R:List Nat:=[0,1,2,3]
def n34E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n34B:Bp n34T n34R n34E:=by decide +kernel
def n34z0:List SliceD:=[(0xf0f,3,[0,1,3],false)]
def n34Z:List SliceD:=n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok:AA n34R n34T n34Z :=
  (show AA n34R n34T n34z0 from zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zNil))
def n34C:=(BC (JC 16 1 0x0))
def n34X:=cutIndex n34Z n34C
def n34t:Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[],[1,2,3,5,7,9],[0,4,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp:TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg:Cf n34R n34T n34E n34t 1 6 10 n34X:=AC n34B n34tp (AB _ _) (by decide +kernel)
def n34w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n34d4:=F Wd 370 (Y n34w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L:Lo n34R n34T 5:=by
  have f4:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 3) rfl rfl
  have q4:L n34T 4 n34d4:=(f4 n34d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n34B q4 (by decide +kernel)
def n35T:=0xa2aee000a2aee
def n35R:List Nat:=[0,1,2,3,4]
def n35E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,2,10),(4,2,18)]
theorem n35B:Bp n35T n35R n35E:=by decide +kernel
def n35z0:List SliceD:=[(0xaaaaaaaa,5,[2,3,1,4],true),(0xcccccccc,5,[3,0,2,4],false),(0xf0f0f0f,5,[3,4,1,0],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff,4,[3,1,2,0],true),(0x88888888,4,[3,4,2],true),(0xaa55aa55,5,[2,0,1,4],false)]
def n35z1:List SliceD:=[(0xc3c3c3c3,6,[0,1,3,4],false),(0xc0c0c0c,4,[3,4,0],true),(0xcc33cc33,5,[1,2,4,0],false),(0xf00ff00f,5,[0,1,4,2],false),(0xf0f0,3,[0,1,3],false)]
def n35Z:List SliceD:=(n35z0 ++ n35z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok:AA n35R n35T n35Z :=
  (zAppend (show AA n35R n35T n35z0 from zCons (mkMap (m:=0x94271) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x83614) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x53079) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x2758) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x42711) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x85375) n33B n33L (by decide +kernel)) (zNil))))))))) (show AA n35R n35T n35z1 from zCons (mkMap (m:=0x86442) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x42016) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x63539) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x68842) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n2B n2L (by decide +kernel)) (zNil)))))))
def n35C:=(IC 16 (BC (JC 128 16 0x461381c58808e45104b0506101010d405a4080)) (BC (JC 128 10 0x1148a191a121100903922828405000b511)))
def n35X:=cutIndex n35Z n35C
def n35t:Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[[]],[1,2,3,5,6,7,9,11,13,17,19],[0,4,8,10,12,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp:TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg:Cf n35R n35T n35E n35t 26 11 21 n35X:=AC n35B n35tp (AB _ _) (by decide +kernel)
def n35w:Code:=K 129 0x1fca950be4c968d64b93266f932726390 512 455 [0x961a0284e1cb45ac27699fdcac13b9bb55a8a953a842a0bc101e9338badd0351a8bb71b7766bab156aa542994aa2852bee69a4c25d08713811c54160882410060259ec55b9eb42eede]
def n35h:Code:=K 53 0x1d536499b783a0 32 819 [0x68c2b34ac0bee83806e54a188e5749d524]
def n35d4:=F Wd 370 (Y n35w 386 512 [0x17742ba3baf2bfbba11d1ddc968eeaff1f76c81517772ea3ba3fe3c28ccbba265a8e290f25cb1dcc1c74e5fdf7772aa3dcf2b2fa1fe5f84fcb8e71aff1ba7dfc9,0x87ddd8e937177223187d244ee8501])
def n35x4:=(B n35d4)
def n35d5_0:=F Wd 370 (Y n35w 386 512 [0x465ef11c2e92897493b1775cac77239cb96ce3b92ce3abfe3a9fe3b951c7729f8ee4337dddcaf951efb82c743fcb829fc7709f8c4b95fc97772bf947772be94,0x217f7772da3de23a14d1ef70b0fa25d488c5d244fdddc10d1de172b1d0bfcfbbbb177051f77f382c7829fa2eee18ee0a65ef7829ef1eee58e85ff1d09fe3c14f,0xc2c3e17490b9e537637bb09a463b84471dc0238eee0e3bb1770794eee0a82eee0882eee0b02f7dc16cbbb8240bbb8200bdef04b2eee0be8eee09e8f7ba25df9,0x5d069])
def n35d5_1:=F Wd 370 (Y n35w 386 512 [0x6f8f776364b8de20a0964a44e412c34b85d5a985d329b82])
def n35d5:=(n35d5_0 ++ n35d5_1)
def n35x5:=(I 64 (B n35d5_0) (B n35d5_1))
def n35d6:=F Wd 370 (Y n35w 386 512 [0x6ecbc4b552e175ca68977e70c7706d538ee1729ddc16cbbb82597742feeee088d4bbb8220d2ee897704fdddc14fbbb82a2eee0a7bbb821977762ee0afbbb82c9,0xc7b])
def n35x6:=(B n35d6)
def n35d7:=F Wd 370 (Y n35w 386 512 [0xbb82])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L:Lo n35R n35T 8:=by
  have f4:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 3) rfl rfl
  have q4:L n35T 4 n35d4:=(f4 n35d4 (U 16 128 [0xfeeef2]) (by decide +kernel))
  have e4:26 = n35d4.length:=by decide +kernel
  have f5:=S n35cfg (nx:=n35x4) q4 e4 rfl
  have q5:L n35T 5 n35d5:=(A (f5 n35d5_0 (U 64 85 [0xa3a45dc8430820821c120208228125b38208208a04f84238e8c56a0a2475e00e79b38820838e3880003cf10439f75a14739a09b3820827020870c222328e882,0x4180ac318038600602c12a267004c8208204438e186b867b11b050e38e45344e186c0f491403b493aa081a439831451c51c79853a53a718474038a082082043,0x60171a0cd554205f1ceb46]) (by decide +kernel)) (f5 n35d5_1 (U 64 85 [0x1ce6451c71e9146bc6103146101906103063803184]) (by decide +kernel)))
  have e5:73 = n35d5.length:=by decide +kernel
  have f6:=S n35cfg (nx:=n35x5) q5 e5 rfl
  have q6:L n35T 6 n35d6:=(f6 n35d6 (Y n35h 26 128 [0x54f19a4f351e69be4d3fd124b39aeb7a2fa6668abce66fa4921497a57d46b499999a9ca5a2d7fa2ec219da4ff43ce73be6676c27be41f36db6875be8bb1294e1,0x195222dde2a405b0859d8361da749e664f7db60f610ee70f601d8a5e4349061e0c7777711f67d87d63d97c1f7746b629f4b66fdb451f5fc474cd334cd26739df3,0x1cb7fee07b7de65996f0d62c58b1932dca336d80d2e1bcbd0ec7d76e49b495de03a3a22dfbce7f8e3bfbb8388bb147d0e29211657d836fdc78e34bd24854d4999,0x1db6db6000000020830c058b02362c01b767ea2f923b495dc7fb5ee58035191c7b6075cd401af247aa4b5d647db5c63e0fc9537999665996720fb6db6da5db6cb,0x76357d21521dbff521ad842cecca449a768ccea78c88e1db6db43b5f45d889e4524238764f51e67707b6c3b7beec35b1296e0ddf65e378bc44fe644912449db6,0x8005ab51e47af4ef62f2c730017a8d40191a15471c76307a5fb1ba3a3bbba8d187ed81171f53afae7ad5b9b7d6bf6edc8bd0a4968b6fe8bb0bba19199d385e7d,0xa5dd249242cfe2e292490948ca4652328aa552b2a8ab2acab32ac94dd111d1d85e1fb162af19885553aff8be0f4fe87cced3c9f07c6e03dfaded8b]) (by decide +kernel))
  have e6:21 = n35d6.length:=by decide +kernel
  have f7:=S n35cfg (nx:=n35x6) q6 e6 rfl
  have q7:L n35T 7 n35d7:=(f7 n35d7 (U 64 85 [0x81db6a904b048c4ac40dc6ee0e90df0e80d60c401a02701e026022840944003008]) (by decide +kernel))
  exact AE n35B q7 (by decide +kernel)
def n36T:=0xf7370000f7370
def n36R:List Nat:=[0,1,2,3,4]
def n36E:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
theorem n36B:Bp n36T n36R n36E:=by decide +kernel
def n36z0:List SliceD:=[(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,5,[4,2,3,1],false),(0x11111111,4,[2,3,4],false),(0xcccccccc,5,[2,4,0,3],false),(0xff00ff,5,[0,1,4,2],false),(0xffff,4,[2,3,0,1],false),(0xaa55aa55,6,[2,1,4,0],false),(0xc3c3c3c3,6,[3,0,4,1],false)]
def n36Z:List SliceD:=n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok:AA n36R n36T n36Z :=
  (show AA n36R n36T n36z0 from zCons (mkMap (m:=0x86420) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x26481) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x64200) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x48216) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x60842) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x4286) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x68248) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x62884) n16B n16L (by decide +kernel)) (zNil)))))))))
def n36C:=(BC (JC 64 10 0x6605941a1141838c10608))
def n36X:=cutIndex n36Z n36C
def n36t:Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[],[4,5,6,8,9,12,13,14,16,17,18,19],[0,1,2,3,7,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp:TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg:Cf n36R n36T n36E n36t 10 12 20 n36X:=AC n36B n36tp (AB _ _) (by decide +kernel)
def n36w:Code:=K 11 0x724 512 455 [0x2770a6f2bf0560]
def n36h:Code:=K 21 0x1d1698 16 1024 [0x543012a9867]
def n36d6:=F Wd 370 (Y n36w 386 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L:Lo n36R n36T 7:=by
  have f6:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 5) rfl rfl
  have q6:L n36T 6 n36d6:=(f6 n36d6 (Y n36h 10 16 [0x1fff02603fe8fecaaaabbbb7154cccd571559]) (by decide +kernel))
  exact AE n36B q6 (by decide +kernel)
def n37T:=0x6be06be06be06be
def n37R:List Nat:=[0,1,2,3]
def n37E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem n37B:Bp n37T n37R n37E:=by decide +kernel
def n37z0:List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,3,[0,2,3],false),(0xcccc,3,[2,0,3],false),(0xf0f,4,[0,3,1],true),(0xff,4,[1,2,0],true),(0xff00,4,[0,1,2],false),(0xa5a5,3,[1,0,3],false),(0xaa55,6,[0,1,2],false)]
def n37z1:List SliceD:=[(0xcc33,4,[0,2,1],false),(0xff0,6,[0,1,2],true)]
def n37Z:List SliceD:=(n37z0 ++ n37z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok:AA n37R n37T n37Z :=
  (zAppend (show AA n37R n37T n37z0 from zCons (mkMap (m:=0x4620) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6314) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x5063) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x436) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6424) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n10B n10L (by decide +kernel)) (zNil))))))))) (show AA n37R n37T n37z1 from zCons (mkMap (m:=0x6462) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x7652) n10B n10L (by decide +kernel)) (zNil))))
def n37C:=(IC 32 (IC 16 (BC (JC 64 16 0x6920e91a941e516142851694542891506a41a6861061800408)) (BC (JC 64 16 0x6147e90a922e48c121e4839e11d944648992065091624705851024685101))) (IC 16 (BC (JC 128 16 0x4641948a82e91dca2b943728c84a9810a0ba63457446e6011c12282828aa88609081)) (IC 16 (BC (JC 128 16 0x4072d44469a885d2239614474828c8909ca220ca6841948083290501d20913a414494828ee919cb0a33a)) (BC (JC 64 1 0x19503a)))))
def n37X:=cutIndex n37Z n37C
def n37t:Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[[]],[1,2,3,4,5,7,9,10],[0,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp:TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg:Cf n37R n37T n37E n37t 65 8 8 n37X:=AC n37B n37tp (AB _ _) (by decide +kernel)
def n37w:Code:=K 129 0x1dbc54ac37c98b075592f83a64e497a28 512 455 [0x13b91a84a92c47105262592afc481a97abee71b893dd605d2dc7aee349b572650ac15d6ed5768b252c80b91fcf9018ec007329873b1ced8682f1729f1fc5580de6a131694637d34f174]
def n37h:Code:=K 131 0x78bf25c8c7c0f564957264fc99324d614 128 585 [0x3050004da5325c9b160b512008783a74c5068b182109c7cedd382a3850956d5a325eb95283501e36669119d24f5bac5258c103e3dfb92304182]
def n37d2:=F Wd 370 ((U 512 56 [0x99ccae73294c8ee529ba49a466f]).take 12)
def n37x2:=(B n37d2)
def n37d3_0:=F Wd 370 (Y n37w 386 512 [0x1ae4cc9d5cd05cea6371d74c6cf153053bdea12cd1ac1e2cad32fa98c3a99408b2e3d2ee80aea34f8f4bba34d0b5d8642c2ebeb0c47d45c5c10be805afd1618e,0x1fb889ea35310fd5cbbf954bdc79576bd9efab94ebac1425a4622bee1dfa8c023b75316e50e0b0ed605b4bde9766bb2f6765ee697605bf7c2d97b0b113d966228,0x1ec818322eb977bf73854c6e30a982ef79643dbdad96b5b2fae96c4765ed2d60e8b65b29a535c36cb2223a97b942aed7b4f757dc4af576bdecbdcaba])
def n37d3_1:=F Wd 370 (Y n37w 386 512 [0x2c1774c17669828795f6f7ee39db20e65f5d63705bf714edfb72f4])
def n37d3:=(n37d3_0 ++ n37d3_1)
def n37x3:=(I 64 (B n37d3_0) (B n37d3_1))
def n37d4_0:=F Wd 370 (Y n37w 386 512 [0xc395e987c5a618bfb0baf332b3230c47d5d94029783d30ce7da7c1d1be190843d5cdd4c3fd5cc8bde5d816590e6ea1ce88f79915ef298842ebcc645e9916618e,0xad45fd5b30c4dd45dda5cdb30f4c3a1698757a61bcb4b0c4694d8c3a34c3e2d30f2a15d1776dc2fac9598b36cd8a500cc31eeccabdd98061d1a61ad7770dd7bb,0x2c19bcc916f30e37bd6d2cc3de601b799f2de63cb7948306073e00c02a379a36bbcd1c595aeca18cbab98631ea3530f793])
def n37d4_1:=F Wd 370 (Y n37w 386 512 [0x1ae520e56bc7bc9a73b793b81ef5316f11e21ca41cbf783978f072a20e5c9c12cc0e4ea7b189faf793f96fd9a37933076f26b5e2afb8638eae618dfab98635e,0x35cc32975730c9fd5ca41cc327757300d715f70f7c31044eafb87be18821f57656e6287bf72af7ee512bae61903a857dbeedcc3de655ef8623799410ab9863ee,0x793a0bfd5d940e4447be1a1bb7933af6fd90609d1b5ae61973ab97606a61efd90e4e85ad730cb5d523ee6f9175b66b6ecacc181e1c1efdcabdfb943aeb98653e])
def n37d4_2:=F Wd 370 (Y n37w 386 512 [0x1917bf7185bcc58f6f2ec189b96dc176ed762cd2eddea439d1072e1e096601481073c23de4d17dbca62379876ea2b98669eae619a3abc33375730ccbd5c9d060e,0x60ade19d660dba8a188ae619dfaa34d47ee4395d719d7ab98674eae52673eae619cbab977bcbb3bcbb0fb820626fbb6cd6dcc443edca6fd9f1bf670dbb300b79,0xf2940357d99bca4fe55cc33ef572ec3eccdf34b30de55dac99efab9867aeae619e7ab9875d8dca1ca90705d8b34bb7])
def n37d4_3:=F Wd 370 (Y n37w 386 512 [0xf291a53ab99e22bae61a4bab9761b3521f6e5379917bcc58f6f6b212cc3abae61a33ab9868beae61a27ab98688eafb310fd51bc343757310bd5cc341f57d9806,0x10300985bcc5c76f316ddbcb6e61c6f3167dbcb165dbca4ea75cc8bde61c6c62902e1e87ebae5dcd9661d0abb5934f75730d37d5cc3aef7ac3835730d2bd51b90,0xf2948b7949addbcdd43972778dfb8d3ede634bb79761d2b6e521ca406a661b79488b794b37b798c4ede630fb608c02de62fbb4c8b5ef6f290e670b798bbed60c,0x7971f4de521ca4d9ed])
def n37d4_4:=F Wd 370 (Y n37w 386 512 [0x6de2dd6626f056f14eb789f5bc47ade21d6f0de21d95b989c8397ff072fee0e5f9c1cbe78397b7072bd3839797072f1e0e5e1c1cbbb83975f07da883972f43,0xd8b34bd872c8b80bb350aef4c2b346f6e5641e665f50fb820fb8670305b798f5bcafade51d6f24eb3134fba697bb790f5bc7fac9535b78e75997d6de33d6f18e,0x3f661c546e50ed7bd60a1cb28e3bcbb0e0bb4bb77a94b79babd7b7949e3dbcb6e0bb76b])
def n37d4_5:=F Wd 370 (Y n37w 386 512 [0x323977ac6cec8e5e9d2becc91553fa691ccde6788baf31916bde])
def n37d4:=((n37d4_0 ++ (n37d4_1 ++ n37d4_2)) ++ (n37d4_3 ++ (n37d4_4 ++ n37d4_5)))
def n37x4:=(I 192 (I 64 (B n37d4_0) (I 64 (B n37d4_1) (B n37d4_2))) (I 64 (B n37d4_3) (I 64 (B n37d4_4) (B n37d4_5))))
def n37d5_0:=F Wd 370 (Y n37w 386 512 [0xd52cc618575eaee630f0bae52806783d30fd7bcc3abde61d1bcc3b810f57294310757290e59becd8b95b94a1ef30e0dbcc311bcc375ef30ee3793e2de61e550b,0x9b72940e61c1ef30fd7bcc34ef6f2746f30f6bbe1baf798771bcc395f157306dd52399a2b56379b94c0e6783de651bcc3daef30e57bcc3e2cad79becc317f57,0x1e61d5ef8623798746f30ee2575cdb94a190ab90e618f7aa3721ca41cb615ab1aac8ab40eabe6e59bee6f0fe])
def n37d5_1:=F Wd 370 (Y n37w 386 512 [0x61d5ef30c46f36e61d1b5af37d986b5afbb48e60733c1ef30fd7bcc3abde61d0eba15e6dcb940e6780e6218f79945c5730c89d5cc321f57ddb966fb36e52872b,0x9d7ab98673eafb21ca5379483130ad58d5645562af9b966fb9bc11b72e56e5281cf80f54c020e6308f7986228ae61983ab9865feae520fb30398863de61c1b79,0x6379b94db97287575e1a1bab98606ae61fcabcdca61bcab96d1aac8e6dca50399e0c45721cc3])
def n37d5_2:=F Wd 370 (Y n37w 386 512 [0x1fb330dbcc116f319bdbcb68d564736e52886de645ef30e3798b1ede61d4ea34dca607310c7ebae530e8551b981ccf0706ae61a53ab9915d7d90e529a2bcc3ab,0x1b786710fb72015ab22af9becdb97248397ef07293e3839ba872f4e0e5277f073a20e5441cb9383970f4de6367b79922de635bb7948234dcb37d9b7294f1be6,0x7d52cd2ed5eeaa2b563559157cdd2b372eede45d6f5766b6ecade0addeb6e62])
def n37d5_3:=F Wd 370 (Y n37w 386 512 [0x647d995cc8ba8dca1dacef294b79baef2ec3b2062dd2b615ab22af2db82eddacc3])
def n37d5:=((n37d5_0 ++ n37d5_1) ++ (n37d5_2 ++ n37d5_3))
def n37x5:=(I 128 (I 64 (B n37d5_0) (B n37d5_1)) (I 64 (B n37d5_2) (B n37d5_3)))
def n37d6:=F Wd 370 (Y n37w 386 512 [0x1159a34d23db96df6439720e529bccf1bcc431d730fd75cc3835730eaeb98622b98745730f6b5cc375d730ee2b9872bae61f15730f2b5cc310f5730d0b])
def n37x6:=(B n37d6)
def n37d7:=F Wd 370 ((U 512 56 [0x9dc29bcaf]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L:Lo n37R n37T 8:=by
  have f2:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 1) rfl rfl
  have q2:L n37T 2 n37d2:=(f2 n37d2 (U 32 102 [0x294]) (by decide +kernel))
  have e2:4 = n37d2.length:=by decide +kernel
  have f3:=S n37cfg (nx:=n37x2) q2 e2 rfl
  have q3:L n37T 3 n37d3:=(A (f3 n37d3_0 (U 128 73 [0x40842544128650a0810504141221d24450848812244432624a144252109884d0a112204a1842521410211a2548c489110443e]) (by decide +kernel)) (f3 n37d3_1 (U 128 73 [0x50421110d1154284409]) (by decide +kernel)))
  have e3:73 = n37d3.length:=by decide +kernel
  have f4:=S n37cfg (nx:=n37x3) q3 e3 rfl
  have q4:L n37T 4 n37d4:=(A (A (f4 n37d4_0 (U 128 73 [0x320180cb02625ca220648b1404327271d78c8a952860714b132d1a3960e4c3278c5a4130c9e2132642203069c98618208e77a14f9f0258b1e0e5a1418655e83,0x1e3d36807413c0ce19c809e9d4309e047b19e9f34282200c02561501869724601]) (by decide +kernel)) (A (f4 n37d4_1 (Y n37h 65 256 [0x3e6644953bdec51a160618220252a88e5fe6df6529866c9bfadd6f8cc8b24e5a8b576d4d94631745dadd467618393724acb]) (by decide +kernel)) (f4 n37d4_2 (U 256 64 [0x7c06015700027b5662000b610a0b02600b5f030a015e770b0b554e5d5b570b0b250b5601014f0e75065a0103250b59000a0b005800010b015561666302010006,0x176600750764000000030009495d095e475c020259088908627e5805055b8801055a877d6183627f7c836107015c152801095f07820953600702591f071f7f61,0x6a07016a0a05016961006901110b0b68030a6700110565020211111155650c]) (by decide +kernel)))) (A (f4 n37d4_3 (Y n37h 65 256 [0x6bf8df6b5b745f2597f9ba0b4a9f659ef963f4b8cc338d40ba4a6b85463bcd5ac81adf3f6db364c335d62dd19859e0276ea8bbccdb1e5d252eb6c9d02d7075b,0x1f488792e73aa41cec172a7b72fba35fa]) (by decide +kernel)) (A (f4 n37d4_4 (Y n37h 65 256 [0x92e72e572d2e749126f30c837289264f101270612c1c16fdf2e1efb6c355d9f62f70e7e5cc3cadd1ea330cfd31d90b7da2d660e6a6c82ab73dbcc320d15d1035,0x126f092384925a2709c0a9a2f9a2ef51a2db34a144d113dd45bb4030d46cd659daaa496c312d8226e37857e6e9d2699c65eae492492493c815d96a579da6da3c1,0x1672d92f5355e3712561]) (by decide +kernel)) (f4 n37d4_5 (U 256 64 [0x860c0807150707201e07075251898887000516013d1515163d]) (by decide +kernel)))))
  have e4:329 = n37d4.length:=by decide +kernel
  have f5:=S n37cfg (nx:=n37x4) q4 e4 rfl
  have q5:L n37T 5 n37d5:=(A (A (f5 n37d5_0 (Y n37h 65 512 [0x1aecec537b3c64cfc2121b1f32909e193c867c983eef3b2c8f08bc1c6264244991a77741eb3b7bceda2458952d26a78c48636e8b316eedb6899b8dcf59590d053,0x1f9e561e7e13627d7324b67cb12753e49f1cbee67fc72842193f88cc9b4f6cc835a7ee79cfbea9adb66cd94642454485b22449adbe545e8d1905f2bb1df0f0926,0xfc47e22569613266120c99b9b92c4548c11722bc62a868686e686e4b516e8d311584c3193342558bf50d0dc97ab92cd725dae7ffffffffffffffe132727d4aad,0x5ce703f4d173a9a9b7237fedd566dc8e6548e11be6d360ada2c0569b2a365a34c95b690d34569aa33c6d8cd594d95a34c95212131c6b884cb5a69bffffedffff,0x4f709ff279ea0b358ad0638f91e6078aab5aeeb4caa7680833dcea628133a4768e71e23acb280964ef38c2037e1450c684e2749cfb01057d5a1855020cf267fc,0x111ea3914db47cdc8e39c869b48c62dddb68f9a96d3986db61ba62c4abaddb5b6ae987575a3e554ed194fafdc924923bbbc920000590005959185d64ff2c890c8,0x36dda46c05aed6ecadb72490b38eb9eed4a663519fb662e36cc5db6d1f47eeb6c391ccc922a7adcab739424d0d075dd61809b316feba34d1f39241b444d1d4f,0x1b15752649cad4c49b92f2669ff2d76b0e470b6a5e7a8fa492491ddde38ddbb49cd2938e376eda4a4ace3afdd6d87f96d98ba1e31314446290a4b4c4c5ddbd9d9,0x29f9d433915981024b810205d90185c0a7a9ea5b8eb9ba82]) (by decide +kernel)) (f5 n37d5_1 (Y n37h 65 512 [0x1bcd1a75d6dbadd9d81ceffdaa494b47f2d76b071a4d0ff514a3a7fcff76b12024ad124924b814f49f8927c124924d0a04924fc7fb5cc6bf097f9f034d16b65d9,0xb7422b39dd592b62499ccf759c0770b3a835fa3093b6c744ac1ceb2be08fd2cb6ad5b5758421b4aa5654e55f36d3836283ca68512bf525513867bd3a96a15d9,0x12434da94bcabc5a165356d7b2fe53799e040bd83567152749772953ea5755ada967414b2252ecf84484ad5ad6cbf5d16d76bbda5896f1beab896d30e1caf2c6,0x5b6d39af06c527a51375598f366cdfa22ed9ddf56fa9fd42d583577ebb2da2cc2bf7e716055dfaf6a75b5d9766db38ecd53b36de2fb6d02dbf1845774e2ad349,0x20069b0ceeb7b44da7315c34baab4eda96d19b907a67c75498aff3f904d94a96da51da6dc186db52dbf6f65a96a5bfcbf6ca94b3acd99ce2dc9e72e9b7ff97f9,0x16da91de704c72dcfcb944ead36ff2d83397cfdcf536f33d81311d73d4b5d4e7e5b52db4e0df986e46ffdb77559b7599665cddae2ad986cd4aa6cb33d2b59b56,0x16e402ee6dcb6ad6d4ac90d39271ce29b319c4465c13bb62aeed79c338097ad6ed6dcadb526699f29684dd1431e3c4e49c735665546fb516a52b9933b776aea,0x314aa8a79ff27994c4ef3848eb5c4ea05de537a1cddddc00000e03a26e99bb76186bc9baa6edd876038fdbbadb0eb275236db9a0e46eb6eeaf36fdd65a9bd27a,0x152879fd7ff8e4f53feb60e5fffc738d599ddaed3ccfbad9ff03aac1daed344f9ad7e5437ad38099e78405e31127a4ee30863cf3a433b76f759d493bd292d6bcf,0x1b089b8256c8d342ab62141e7b5cd39c2e8740047e3d3e8eb735ece09300060377776eec00e00103fe7ba0329a8053fe0903b5ffa9]) (by decide +kernel))) (A (f5 n37d5_2 (Y n37h 65 512 [0x1b43aaae7731499b8a4eedb77713a3f60375b6eb91cdddde916b12abd7000000005a0b743e4fd0e80b55b44232660b0770037e099abb5d6dc0eadb84cfdbdb6,0xcffff973008ed7fff72eed6a197fececa269053ec740d629ddaffdeb45e6dbfb191114761cffc6fe7c8ecfdad8f709cd59ee51e66aa355b1babea7b5cd3ac0a,0xb731a3aebf6db1f976d75b0eadb75d2262462c59fb187aaaa47cdde7f906f9259301ddae8341c251f9ddddb15b0dad57524a7fc09aa876b6731e8fd6026db249,0x3b3b36ecdea545b2d8d9a79adf35b6397f1ad2a3f095ccda5bdd26dc1a6a9e6dcd671fbad80db6e693aecb94ce736a6f570da9c2fa6e6547eebaacdb0d8ac864,0xdfb2a6aaecea45d6d02bb45168a2ffdaed767db6bdbf1c9cb5a1995f3cbf73fabf75c6db9f4c5366febf6eecb36cff61a73d9d8dfbbafdc75b6e79314b993ed9,0xd4b55ec4756d76fd16fdbb37ecaebd23d67757af680ed02d13fe501ddde91575a38e1e776dbb535547d6fd95d046ad7b5f55ad9b5aecbf5d88cadaeca853d368,0x507120e24924dfa26e77089382492e04120925b943abf6992727b3ea010aecf967b0bf654d55eeca3eb6b6eb05dbf35d74dcf6695ee6fdf2a76b3652b51f9aec,0xbb5cc50000009ff1baeb6df50a1df5a272492d92baed8886907da2d33abc53fe282a756d75da1800376004fffb087ffc85baeb6ded0b141dd59ef2561249249,0x192c649258c92575acab8520f1e0488b4f924924b4b4997f2f511c1c12495bc70ab94ce58d6fac6c5a5a6c706c705bd43e9fe51be4ad4a18a15b6a7cdd75ac2,0x5474069ff3e130181c6b6bd7c52cf7f9ff0333fe7c51ce644ff2f5f234924815d6f758c9970e006fc0dd34982ae4d3759b4fb8d757e2fd30bb459aceefb83b8e,0x34d95f24568dfa6caa2ab4915b4f35f35b1a9e35ca6856492c92ca8aa9e6491e11e4f95c6afc7967ccbade6b0a8bd4f69]) (by decide +kernel)) (f5 n37d5_3 (Y n37h 65 512 [0xd7d56d767cb3fafdb25f28dc4d7fed92b746db5bb7d5687bacd3ad87992487991b92badb888690f2ae934abd55db2576fd7ccb65b6bd7fc31e9b43dce68d6c2e,0x7133f211b83bb92714d5af7442394528a75bab4d6a97f3b64d613b5cc0000003003ffffff7fed5f24677dacd3ffff76c8087388ac30e58e7f2effdb25a9aad,0xd92491ed79f86491f15b199ddefd3bdb79b66d47d46da2db5eda2879d7bab4e7777a4baddeaf5c000000016824db5c626e518ab7cc0b5c0935fe775c4e6f3c11,0x99330cc8f0cc693264cb92485933869676267777a4aae0eaeef5e8242887616c0d829ddddb15b0dad1b65b6cb6bd7a62fead18ecf4aff57cc]) (by decide +kernel))))
  have e5:207 = n37d5.length:=by decide +kernel
  have f6:=S n37cfg (nx:=n37x5) q5 e5 rfl
  have q6:L n37T 6 n37d6:=(f6 n37d6 (Y n37h 65 512 [0x128d1ddde7ff9428eeee4e89b14a27dfff246edffee0bffc7ffb36fff9ffe48a47ccff8c8910a64b89539ff08b10624c46990e23cfffdffdbbeff7231fed997fb,0x2e69999a3bc6d9c375efce547038ed1c27760d516a6ce8d9065c9cc5397620c618bf396e304e0031c03800005e800041e3c40f9806ac0070c0000479ff24fff,0x8af080aeb8500479249248e659073c921fe72e48490539fa3ec81901493e46a52471524124bcc90cb39d673444299e23a4dccf39da384ef9cf3939c6b9cb71be,0xdbcc95ddde912a8f9ccf3bd77a734e52123a77748cee8cad46d1fefbcaeef039eb120eef61d33e7714fb13645c8aa90ea89a99aa8880000010f0028107df12b8,0x216129a0878057ca383bcc504a1bdc1ef56ca9a374fc5a9bca52cec06eb95f28e9248f992c94d154cd270c9225a2ec9a9312564a553754bd24792bc692fca24,0x5aa20c007f9ddddd2d1165bcb49ddd713bc442da0e03b809e82d611fdfde38018b3bbb8e7777ccee7e89d2b252495929355ca29a3234cd5d29e6f4855413d17a,0x324f91dddd3111a63cc69dddc000001c000083c7881c059cb280021539a0000020227cc197d25e6c09a366bf98000018700180c28083df88d7b3801c2279c00,0x5c625e646eeee999b4a6eeedda73c7f7ef1bbb9c676f85f0b4664ceeeed113426ec3b9670e1429249232e911d1ae654c9a49208000001247923da922c6923a2,0x18355dc926ea47ab726c54ef1b685d5a1017f21d905ac1d5057ca89472be51c2b0a021469249238dba23e6da9c91e4702a47f1c922d22fcd998d28a6899b9362,0x10eeeee0380b094d0754c3849247924f92122924777790f543cd219480d248906491ddddd3bc864a097997992292454e997d206294ed9d34be4cbec73cf4f91ee,0x68644b89cc14267bceae94f585d57f46929de548ab7bf6bcc7a4f590920a77e4ee9c009a8933ee6cc9392516a2cd069f135e6b4919cdf4267bced2d221f3ea,0xfcff8908e741268d2493fe08b68c7087cfa82aa0ec84a56bcaf162fafea3fe804839e0b39da38c70a92e2550dab6a77af4ed1c2769cf30cc3049952ea5cc2c1a,0x1fffff1f3fe398a7e4eac9173b660dffe86bfefd7f9ff24b2ffc6dd29e23a50dab4a5ddff7e8f9ffecba2de30cfb98f2aeb5817ffa16fffff7f9ff1397ffffb7a,0x7ffe4927fc789dbffffdbf7cff8e75a0b3af2]) (by decide +kernel))
  have e6:22 = n37d6.length:=by decide +kernel
  have f7:=S n37cfg (nx:=n37x6) q6 e6 rfl
  have q7:L n37T 7 n37d7:=(f7 n37d7 (U 128 73 [0x8b0ab519106acf8f129ce3266a4d950e94c931a84b]) (by decide +kernel))
  exact AE n37B q7 (by decide +kernel)
def n38T:=0x36c036c036c036c
def n38R:List Nat:=[0,1,2,3]
def n38E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n38B:Bp n38T n38R n38E:=by decide +kernel
def n38z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,6,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n38Z:List SliceD:=n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok:AA n38R n38T n38Z :=
  (show AA n38R n38T n38z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x2605) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x563) n1B n1L (by decide +kernel)) (zNil))))))
def n38C:=(BC (JC 64 8 0x462504923250220018))
def n38X:=cutIndex n38Z n38C
def n38t:Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[],[2,3,5,6,8,9],[0,1,4,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp:TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg:Cf n38R n38T n38E n38t 8 6 10 n38X:=AC n38B n38tp (AB _ _) (by decide +kernel)
def n38w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n38d6:=F Wd 370 (Y n38w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L:Lo n38R n38T 7:=by
  have f6:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 5) rfl rfl
  have q6:L n38T 6 n38d6:=(f6 n38d6 (U 8 170 [0x1c2532a044cb69b019859]) (by decide +kernel))
  exact AE n38B q6 (by decide +kernel)
def n39T:=0x2fe02fe02fe02fe
def n39R:List Nat:=[0,1,2,3]
def n39E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n39B:Bp n39T n39R n39E:=by decide +kernel
def n39z0:List SliceD:=[(0x3333,3,[0,2,3],false)]
def n39Z:List SliceD:=n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok:AA n39R n39T n39Z :=
  (show AA n39R n39T n39z0 from zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zNil))
def n39C:=(BC (JC 16 1 0x0))
def n39X:=cutIndex n39Z n39C
def n39t:Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp:TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg:Cf n39R n39T n39E n39t 1 8 8 n39X:=AC n39B n39tp (AB _ _) (by decide +kernel)
def n39w:Code:=K 9 0x1c4 512 455 [0xde57e0a770a]
def n39d3:=F Wd 370 (Y n39w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L:Lo n39R n39T 4:=by
  have f3:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 2) rfl rfl
  have q3:L n39T 3 n39d3:=(f3 n39d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n39B q3 (by decide +kernel)
def n40T:=0x2de02de02de02de
def n40R:List Nat:=[0,1,2,3]
def n40E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n40B:Bp n40T n40R n40E:=by decide +kernel
def n40z0:List SliceD:=[(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n40Z:List SliceD:=n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok:AA n40R n40T n40Z :=
  (show AA n40R n40T n40z0 from zCons (mkMap (m:=0x6341) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x463) n3B n3L (by decide +kernel)) (zNil)))))
def n40C:=(BC (JC 32 4 0xc2200))
def n40X:=cutIndex n40Z n40C
def n40t:Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[[]],[1,2,3,4,6,7,9],[0,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp:TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg:Cf n40R n40T n40E n40t 4 7 9 n40X:=AC n40B n40tp (AB _ _) (by decide +kernel)
def n40w:Code:=K 11 0x724 512 455 [0x1bcafc10d2770a]
def n40d4:=F Wd 370 (Y n40w 386 512 [0x31d9])
def n40x4:=(B n40d4)
def n40d5:=F Wd 370 (Y n40w 386 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L:Lo n40R n40T 6:=by
  have f4:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 3) rfl rfl
  have q4:L n40T 4 n40d4:=(f4 n40d4 (U 2 512 [0x0]) (by decide +kernel))
  have e4:1 = n40d4.length:=by decide +kernel
  have f5:=S n40cfg (nx:=n40x4) q4 e4 rfl
  have q5:L n40T 5 n40d5:=(f5 n40d5 (U 8 170 [0x6596db4524430c4042482]) (by decide +kernel))
  exact AE n40B q5 (by decide +kernel)
def n41T:=0x35e035e035e035e
def n41R:List Nat:=[0,1,2,3]
def n41E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n41B:Bp n41T n41R n41E:=by decide +kernel
def n41z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xff,4,[2,1,0],true),(0x9999,6,[0,2,3],false),(0xa5a5,4,[1,3,0],false),(0xaa55,4,[1,2,0],false),(0xc3c3,4,[0,3,1],false)]
def n41z1:List SliceD:=[(0xcc33,4,[0,2,1],false)]
def n41Z:List SliceD:=(n41z0 ++ n41z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok:AA n41R n41T n41Z :=
  (zAppend (show AA n41R n41T n41z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x247) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n1B n1L (by decide +kernel)) (zNil))))))))) (show AA n41R n41T n41z1 from zCons (mkMap (m:=0x6462) n3B n3L (by decide +kernel)) (zNil)))
def n41C:=(IC 16 (BC (JC 128 16 0x2212c18519111a12142e201089508080830440484080)) (BC (JC 64 4 0x6244888d12144859)))
def n41X:=cutIndex n41Z n41C
def n41t:Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[[],[0,2]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp:TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg:Cf n41R n41T n41E n41t 20 7 9 n41X:=AC n41B n41tp (AB _ _) (by decide +kernel)
def n41w:Code:=K 45 0x1e2f261f21a8 512 455 [0x5ca9b3b8557aaf233017c7376578944813c15ce655cbadd2bede]
def n41h:Code:=K 41 0x1fa8c3f1218 32 819 [0xf54dd088900699893c96309494]
def n41d3:=F Wd 370 (Y n41w 386 512 [0xe3afc743eeab3d0d887ef7a1e])
def n41x3:=(B n41d3)
def n41d4:=F Wd 370 (Y n41w 386 512 [0xbb57f1a6109724bb55b1e9e5d03ee8133eee8d3ed591d03f7ba05ef6ab35433aa6e])
def n41x4:=(B n41d4)
def n41d5:=F Wd 370 (Y n41w 386 512 [0xb55b1d1aa3b340fba2e])
def n41x5:=(B n41d5)
def n41d6:=F Wd 370 ((U 512 56 [0x9dc29bcaf]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L:Lo n41R n41T 7:=by
  have f3:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 2) rfl rfl
  have q3:L n41T 3 n41d3:=(f3 n41d3 (U 16 128 [0x11881188]) (by decide +kernel))
  have e3:6 = n41d3.length:=by decide +kernel
  have f4:=S n41cfg (nx:=n41x3) q3 e3 rfl
  have q4:L n41T 4 n41d4:=(f4 n41d4 (U 32 102 [0x10de1d8c6398450829484ac02184330c434a4eb85c042106008402b7216caa11a0941e288421085e17a04214de2]) (by decide +kernel))
  have e4:15 = n41d4.length:=by decide +kernel
  have f5:=S n41cfg (nx:=n41x4) q4 e4 rfl
  have q5:L n41T 5 n41d5:=(f5 n41d5 (Y n41h 20 64 [0x71389d972ed9b1562da1358543706ab80ae97582b175824f4f8afabe924952d1eb359289a47d71c15b7a8d5b3b83aceb6d6d5b57f5fed50fd6153f56db6db6db,0x2f64807eda136493d60c43c1a4269]) (by decide +kernel))
  have e5:5 = n41d5.length:=by decide +kernel
  have f6:=S n41cfg (nx:=n41x5) q5 e5 rfl
  have q6:L n41T 6 n41d6:=(f6 n41d6 (U 32 102 [0x196e5193442e498b107407760282a0200c0]) (by decide +kernel))
  exact AE n41B q6 (by decide +kernel)
def n42T:=0x1acfba001acfba
def n42R:List Nat:=[0,1,2,3,4]
def n42E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,5,21)]
theorem n42B:Bp n42T n42R n42E:=by decide +kernel
def n42z0:List SliceD:=[(0x33333333,8,[0,2,4,3],false),(0xf0f0f0f0,6,[1,0,3,4],false),(0x99999999,8,[0,2,3,4],false),(0xaaaa5555,7,[1,3,2,0],false)]
def n42Z:List SliceD:=n42z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok:AA n42R n42T n42Z :=
  (show AA n42R n42T n42z0 from zCons (mkMap (m:=0x68402) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x86134) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x86422) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x84638) n38B n38L (by decide +kernel)) (zNil)))))
def n42C:=(IC 16 (BC (JC 32 16 0x460a205982c8102085002c61620b085802461200c118)) (BC (JC 16 4 0x6a16b1691681)))
def n42X:=cutIndex n42Z n42C
def n42t:Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[],[1,3,4,5,7,8,9,10,11,14,15,17,19,20],[0,2,6,12,13,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp:TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg:Cf n42R n42T n42E n42t 20 14 18 n42X:=AC n42B n42tp (AB _ _) (by decide +kernel)
def n42w:Code:=K 11 0x724 512 455 [0x2770a6f2bf0560]
def n42h:Code:=K 41 0x1f079327264 32 819 [0x73082b052728c1ee6b14941483]
def n42d8:=F Wd 370 (Y n42w 386 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L:Lo n42R n42T 9:=by
  have f8:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 7) rfl rfl
  have q8:L n42T 8 n42d8:=(f8 n42d8 (Y n42h 20 32 [0x1b1b4a72627c6c555556d7dea131ffbde883607777]) (by decide +kernel))
  exact AE n42B q8 (by decide +kernel)
def n43T:=0xf727a000f727a
def n43R:List Nat:=[0,1,2,3,4]
def n43E:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,3,11),(4,0,16)]
theorem n43B:Bp n43T n43R n43E:=by decide +kernel
def n43z0:List SliceD:=[(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[2,0,4,3],false),(0xf0f0f0f,4,[0,4,1,3],false),(0xff00ff,6,[1,4,0,2],true),(0xff00ff00,4,[2,0,1,4],false),(0xffff,5,[3,0,1,2],true),(0xa5a5a5a5,5,[0,4,1,3],false),(0xaa55aa55,6,[2,1,4,0],false)]
def n43z1:List SliceD:=[(0xc3c3c3c3,6,[0,3,1,4],false),(0xcc00cc,4,[0,4,2],false)]
def n43Z:List SliceD:=(n43z0 ++ n43z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok:AA n43R n43T n43Z :=
  (zAppend (show AA n43R n43T n43z0 from zCons (mkMap (m:=0x86402) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x68214) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x48062) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x40936) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x81264) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x2875) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x48262) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x68248) n16B n16L (by decide +kernel)) (zNil))))))))) (show AA n43R n43T n43z1 from zCons (mkMap (m:=0x84662) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x40612) n1B n1L (by decide +kernel)) (zNil))))
def n43C:=(BC (JC 128 11 0x120c2080a1c30693240400))
def n43X:=cutIndex n43Z n43C
def n43t:Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[],[1,3,4,5,6,9,12,13,14,16,17,18,19],[0,2,7,8,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp:TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg:Cf n43R n43T n43E n43t 11 13 19 n43X:=AC n43B n43tp (AB _ _) (by decide +kernel)
def n43w:Code:=K 11 0x724 512 455 [0x2770a6f2bf0560]
def n43h:Code:=K 23 0x6729c4 16 1024 [0x60752b983a41]
def n43d6:=F Wd 370 (Y n43w 386 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L:Lo n43R n43T 7:=by
  have f6:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 5) rfl rfl
  have q6:L n43T 6 n43d6:=(f6 n43d6 (Y n43h 11 16 [0xffffa250b94a82aaf7777ffb33344329055]) (by decide +kernel))
  exact AE n43B q6 (by decide +kernel)
def n44T:=0xf33dc000f33dc
def n44R:List Nat:=[0,1,2,3,4]
def n44E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
theorem n44B:Bp n44T n44R n44E:=by decide +kernel
def n44z0:List SliceD:=[(0x55555555,7,[1,2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,6,[0,3,2,4],false),(0x5050505,4,[1,4,3],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[0,4,1,2],true),(0xffff,5,[0,2,3,1],true),(0x11111111,4,[2,3,4],false)]
def n44Z:List SliceD:=n44z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok:AA n44R n44T n44Z :=
  (show AA n44R n44T n44z0 from zCons (mkMap (m:=0x86420) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x84602) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x46020) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86143) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x40962) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x6493) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x64200) n1B n1L (by decide +kernel)) (zNil)))))))))
def n44C:=(BC (JC 64 12 0x69051814505841c38a20600408))
def n44X:=cutIndex n44Z n44C
def n44t:Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[],[2,3,4,6,7,8,9,12,13,16,17,18,19],[0,1,5,10,11,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp:TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg:Cf n44R n44T n44E n44t 12 13 19 n44X:=AC n44B n44tp (AB _ _) (by decide +kernel)
def n44w:Code:=K 11 0x724 512 455 [0x2770a6f2bf0560]
def n44h:Code:=K 25 0x1e72330 16 1024 [0x45ba987316c20]
def n44d7:=F Wd 370 (Y n44w 386 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L:Lo n44R n44T 8:=by
  have f7:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 6) rfl rfl
  have q7:L n44T 7 n44d7:=(f7 n44d7 (Y n44h 12 16 [0x4dfb7fdf3f6f6bf735c96a6f957dffd080400450]) (by decide +kernel))
  exact AE n44B q7 (by decide +kernel)
def n45T:=0xa33ba000a33ba
def n45R:List Nat:=[0,1,2,3,4]
def n45E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,4,20)]
theorem n45B:Bp n45T n45R n45E:=by decide +kernel
def n45z0:List SliceD:=[(0xaaaaaaaa,4,[3,1,2,4],false),(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f,4,[1,3,4,0],false),(0xff00ff,4,[4,2,1,0],false),(0xffff,4,[0,3,2,1],true)]
def n45Z:List SliceD:=n45z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok:AA n45R n45T n45Z :=
  (show AA n45R n45T n45z0 from zCons (mkMap (m:=0x83651) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x65039) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x30569) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x4693) n20B n20L (by decide +kernel)) (zNil))))))
def n45C:=(BC (JC 64 5 0x10220600))
def n45X:=cutIndex n45Z n45C
def n45t:Tabs:=((Index.flatten n45C).map (mkCut true n45Z),[],[],[1,3,4,5,7,8,9,12,13,17,19],[0,2,6,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp:TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg:Cf n45R n45T n45E n45t 5 11 21 n45X:=AC n45B n45tp (AB _ _) (by decide +kernel)
def n45w:Code:=K 11 0x724 512 455 [0x2770a6f2bf0560]
def n45d5:=F Wd 370 (Y n45w 386 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45L:Lo n45R n45T 6:=by
  have f5:=S n45cfg (nx:=B []) (nl:=0) (Z n45T 4) rfl rfl
  have q5:L n45T 5 n45d5:=(f5 n45d5 (U 8 170 [0x21688]) (by decide +kernel))
  exact AE n45B q5 (by decide +kernel)
def n46T:=0x2ef3ae002ef3ae
def n46R:List Nat:=[0,1,2,3,4]
def n46E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,7,23)]
theorem n46B:Bp n46T n46R n46E:=by decide +kernel
def n46z0:List SliceD:=[(0x55555555,5,[3,1,2,4],false),(0xaaaaaaaa,5,[4,2,1,3],true),(0xcccccccc,5,[0,2,4,3],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xffff,5,[3,1,2,0],true),(0xa5a5a5a5,8,[0,1,3,4],false),(0xcccc,4,[3,0,2],true),(0xf0f00f0f,6,[0,1,3,2],false)]
def n46z1:List SliceD:=[(0xf0f,4,[3,0,1],true)]
def n46Z:List SliceD:=(n46z0 ++ n46z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46Z_ok:AA n46R n46T n46Z :=
  (zAppend (show AA n46R n46T n46z0 from zCons (mkMap (m:=0x83650) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x29571) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x68512) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x2658) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x86242) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x2614) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86842) n19B n19L (by decide +kernel)) (zNil))))))))) (show AA n46R n46T n46z1 from zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zNil)))
def n46C:=(IC 16 (BC (JC 128 16 0x6953010d4b0465288a48d49029425282a50383040400)) (BC (JC 64 1 0x1aa9)))
def n46X:=cutIndex n46Z n46C
def n46t:Tabs:=((Index.flatten n46C).map (mkCut true n46Z),[],[],[1,2,3,5,7,8,9,12,13,14,15,17,18,19,21],[0,4,6,10,11,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46tp:TabsP true n46R n46T n46t :=
  mkTabsP (cutsGood n46Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46cfg:Cf n46R n46T n46E n46t 17 15 17 n46X:=AC n46B n46tp (AB _ _) (by decide +kernel)
def n46w:Code:=K 11 0x724 512 455 [0x2770a6f2bf0560]
def n46h:Code:=K 35 0x731e4c9c4 32 819 [0x201945183dcd62d483a4c4]
def n46d7:=F Wd 370 (Y n46w 386 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46L:Lo n46R n46T 8:=by
  have f7:=S n46cfg (nx:=B []) (nl:=0) (Z n46T 6) rfl rfl
  have q7:L n46T 7 n46d7:=(f7 n46d7 (Y n46h 17 32 [0xabaca006dd6c69515322228879bdf7d8e3befbefb]) (by decide +kernel))
  exact AE n46B q7 (by decide +kernel)
def n47T:=0xa717a000a717a
def n47R:List Nat:=[0,1,2,3,4]
def n47E:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,0,8),(4,4,20)]
theorem n47B:Bp n47T n47R n47E:=by decide +kernel
def n47z0:List SliceD:=[(0x33333333,6,[0,2,3,4],false),(0xffff,8,[3,0,1,2],true)]
def n47Z:List SliceD:=n47z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47Z_ok:AA n47R n47T n47Z :=
  (show AA n47R n47T n47z0 from zCons (mkMap (m:=0x86402) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x2875) n11B n11L (by decide +kernel)) (zNil)))
def n47C:=(IC 16 (BC (JC 16 16 0x6b969922923921920967964946945962961986696590)) (BC (JC 16 4 0x639609429419)))
def n47X:=cutIndex n47Z n47C
def n47t:Tabs:=((Index.flatten n47C).map (mkCut true n47Z),[],[],[1,3,4,5,6,8,12,13,14,17,19],[0,2,7,9,10,11,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47tp:TabsP true n47R n47T n47t :=
  mkTabsP (cutsGood n47Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47cfg:Cf n47R n47T n47E n47t 20 11 21 n47X:=AC n47B n47tp (AB _ _) (by decide +kernel)
def n47w:Code:=K 11 0x724 512 455 [0x2770a6f2bf0560]
def n47h:Code:=K 41 0x1ac9e4c9c98 32 819 [0x3012939460f7358b5250730825]
def n47d8:=F Wd 370 (Y n47w 386 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47L:Lo n47R n47T 9:=by
  have f8:=S n47cfg (nx:=B []) (nl:=0) (Z n47T 7) rfl rfl
  have q8:L n47T 8 n47d8:=(f8 n47d8 (Y n47h 20 32 [0x7fffc0239c87efdf575b535ffd2a42e610cb425]) (by decide +kernel))
  exact AE n47B q8 (by decide +kernel)
def n48T:=0x2f5a7a002f5a7a
def n48R:List Nat:=[0,1,2,3,4]
def n48E:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,5,13),(4,0,16)]
theorem n48B:Bp n48T n48R n48E:=by decide +kernel
def n48z0:List SliceD:=[(0x33333333,8,[0,2,4,3],false),(0xcccccccc,6,[0,3,2,4],false),(0xff00ff,6,[4,1,2,0],true)]
def n48Z:List SliceD:=n48z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48Z_ok:AA n48R n48T n48Z :=
  (show AA n48R n48T n48z0 from zCons (mkMap (m:=0x68402) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x84612) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x20758) n16B n16L (by decide +kernel)) (zNil))))
def n48C:=(IC 16 (BC (JC 32 16 0x650a185082801620b084882401460a2850430230908408)) (BC (JC 16 5 0x6a1691471441661)))
def n48X:=cutIndex n48Z n48C
def n48t:Tabs:=((Index.flatten n48C).map (mkCut true n48Z),[],[],[1,3,4,5,6,9,11,12,14,16,17,18,19,21],[0,2,7,8,10,13,15,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48tp:TabsP true n48R n48T n48t :=
  mkTabsP (cutsGood n48Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48cfg:Cf n48R n48T n48E n48t 21 14 18 n48X:=AC n48B n48tp (AB _ _) (by decide +kernel)
def n48w:Code:=K 11 0x724 512 455 [0x2770a6f2bf0560]
def n48h:Code:=K 43 0x77261b27264 32 819 [0x8398a315424a4e5183dcd62d49]
def n48d8:=F Wd 370 (Y n48w 386 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48L:Lo n48R n48T 9:=by
  have f8:=S n48cfg (nx:=B []) (nl:=0) (Z n48T 7) rfl rfl
  have q8:L n48T 8 n48d8:=(f8 n48d8 (Y n48h 21 32 [0xeb2b49bac5b8cddef57e7bd6842f1910d9813ed7f5]) (by decide +kernel))
  exact AE n48B q8 (by decide +kernel)
def n49T:=0x2e5f6e002e5f6e
def n49R:List Nat:=[0,1,2,3,4]
def n49E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8),(4,6,22)]
theorem n49B:Bp n49T n49R n49E:=by decide +kernel
def n49z0:List SliceD:=[(0x33333333,5,[2,3,4,0],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[4,1,2,0],true),(0xffff,5,[0,1,3,2],true),(0xa5a5a5a5,6,[1,4,0,3],false),(0xaa55aa55,6,[1,0,2,4],false),(0xaaaa5555,6,[2,3,1,0],true),(0xc3c3c3c3,6,[0,3,1,4],false)]
def n49z1:List SliceD:=[(0xcccc3333,8,[0,3,2,1],false),(0x3333,4,[0,2,3],true),(0xf000f0,4,[0,4,1],false),(0xf0f0,4,[1,3,0],false),(0xff,4,[0,2,1],true)]
def n49Z:List SliceD:=(n49z0 ++ n49z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49Z_ok:AA n49R n49T n49Z :=
  (zAppend (show AA n49R n49T n49z0 from zCons (mkMap (m:=0x65309) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x20758) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x6943) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x48626) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x84624) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x94369) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x84662) n22B n22L (by decide +kernel)) (zNil))))))))) (show AA n49R n49T n49z1 from zCons (mkMap (m:=0x84682) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x6503) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x40162) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4126) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x563) n0B n0L (by decide +kernel)) (zNil)))))))
def n49C:=(IC 16 (BC (JC 128 16 0xa1219e0b2c170c1410c14082c505860883041000)) (BC (JC 128 2 0x3058)))
def n49X:=cutIndex n49Z n49C
def n49t:Tabs:=((Index.flatten n49C).map (mkCut true n49Z),[],[],[1,2,3,5,6,8,9,10,11,12,14,17,18,19,21],[0,4,7,13,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49tp:TabsP true n49R n49T n49t :=
  mkTabsP (cutsGood n49Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49cfg:Cf n49R n49T n49E n49t 18 15 17 n49X:=AC n49B n49tp (AB _ _) (by decide +kernel)
def n49w:Code:=K 11 0x724 512 455 [0x2770a6f2bf0560]
def n49h:Code:=K 37 0x1d926c9c98 32 819 [0xa1944821c1ee6ad4941ccc]
def n49d7:=F Wd 370 (Y n49w 386 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49L:Lo n49R n49T 8:=by
  have f7:=S n49cfg (nx:=B []) (nl:=0) (Z n49T 6) rfl rfl
  have q7:L n49T 7 n49d7:=(f7 n49d7 (Y n49h 18 32 [0x7119babaaa9de5c8b807e7bf3378d0856bb8e8df]) (by decide +kernel))
  exact AE n49B q7 (by decide +kernel)
def n50T:=0x3fc808c83fea88ea
def n50R:List Nat:=[0,1,2,3,4,5]
def n50E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,8,24),(5,1,33)]
theorem n50B:Bp n50T n50R n50E:=by decide +kernel
def n50z0:List SliceD:=[(0x55555555,5,[3,1,2,4],false),(0xaaaaaaaaaaaaaaaa,9,[4,5,2,3,1],true),(0x303030303030303,4,[0,3,5,4],false),(0xcccccccccccccccc,7,[4,5,2,0,3],true),(0xf0f0f0f0f0f0f0f,5,[4,3,5,1,0],true),(0xf0f0f0f0f0f0f0f0,9,[4,0,5,1,3],true),(0xff000000ff,4,[0,5,2,1],true),(0xff00ff00ff00ff00,6,[2,5,1,0,4],false)]
def n50z1:List SliceD:=[(0xffff0000ffff,8,[0,2,5,3,1],false),(0xffff0000ffff0000,7,[5,0,1,2,3],true),(0xffffffff,9,[4,2,1,3,0],true),(0xffffffff00000000,7,[2,0,3,4,1],false),(0x202020202020202,3,[5,3,4],true),(0x44444444,4,[2,4,3],false),(0xa0a0a0a0a0a0a0a,4,[5,3,4,1],true),(0x50505050,4,[1,4,3],false)]
def n50z2:List SliceD:=[(0xaa55aa55aa55aa55,8,[5,2,4,0,1],false),(0xaa00aa00aa00aa00,5,[5,1,2,4],true),(0x55550000,4,[1,2,3],true),(0xaaaaaaaa,5,[1,2,4,3],true),(0x5555555500000000,5,[3,1,2,4],false),(0xaaaaaaaa00000000,5,[4,3,2,1],true),(0xc3c3c3c3c3c3c3c3,9,[4,0,5,1,3],true),(0xcc33cc33cc33cc33,6,[2,5,4,1,0],false)]
def n50z3:List SliceD:=[(0xcc00cc00cc00cc00,4,[0,4,5,2],false),(0xcccc0000cccc,4,[3,2,5,0],true),(0xcccc0000,4,[3,0,2],true),(0xcccccccc33333333,8,[4,1,2,3,0],true),(0x3030303,3,[0,3,4],true),(0xcccccccc,6,[2,4,3,0],true),(0xcccccccc00000000,5,[4,2,0,3],true),(0xf00ff00ff00ff00f,9,[1,5,2,4,0],false)]
def n50z4:List SliceD:=[(0xf000f000f000f000,5,[4,0,5,1],false),(0xf0f00f0ff0f00f0f,9,[3,5,1,0,2],false),(0xf0f00000f0f00000,5,[0,5,3,1],true),(0xf0f0f0f,4,[4,3,1,0],true),(0x5050505000000000,4,[1,4,3],false),(0xff0000ffff0000ff,7,[5,0,1,2,3],true),(0xff000000ff0000,4,[0,5,2,1],true),(0xff00ff0000ff00ff,8,[4,1,2,3,0],true)]
def n50z5:List SliceD:=[(0xff00ff00,5,[0,1,2,4],true),(0xffffffff0000,8,[3,2,0,1,4],false),(0xffff0000,5,[3,1,2,0],true),(0xffff00000000,4,[0,2,3,1],false),(0xffff000000000000,6,[0,1,2,3],true),(0xa000a000a000a000,4,[4,5,1],false),(0xa0a00000a0a00000,4,[3,5,1],true),(0xaa00aa00,4,[1,2,4],true)]
def n50z6:List SliceD:=[(0x5555000000000000,4,[1,2,3],true),(0xaaaa000000000000,4,[1,2,3],true),(0xcc00cc00,3,[0,4,2],false),(0xcccc00000000,3,[0,2,3],false),(0xcccc000000000000,4,[3,0,2],true),(0xf0f0,4,[0,1,3],false),(0x6600006666000066,6,[2,5,3,0],true),(0xc3c300000000c3c3,7,[4,0,1,3],true)]
def n50z7:List SliceD:=[(0xc0c030300c0c0303,6,[0,2,3,1],false)]
def n50Z:List SliceD:=(((n50z0 ++ n50z1) ++ (n50z2 ++ n50z3)) ++ ((n50z4 ++ n50z5) ++ (n50z6 ++ n50z7)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50Z_ok:AA n50R n50T n50Z :=
  (zAppend (zAppend (zAppend (show AA n50R n50T n50z0 from zCons (mkMap (m:=0x93750) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x5397a1) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x694002) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x53b618) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x73508a) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x73b184) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x400683) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x4b1379) n31B n31L (by decide +kernel)) (zNil))))))))) (show AA n50R n50T n50z1 from zCons (mkMap (m:=0x6084b2) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x31a974) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x3956a) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x1973b5) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x264001) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x56210) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x264081) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x56120) n0B n0L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n50R n50T n50z2 from zCons (mkMap (m:=0x2795b9) n44B n44L (by decide +kernel)) (zCons (mkMap (m:=0x281751) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x16530) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x69531) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x193750) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x135781) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x73b884) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x47939b) n45B n45L (by decide +kernel)) (zNil))))))))) (show AA n50R n50T n50z3 from zCons (mkMap (m:=0x641812) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x702518) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x12714) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x43974a) n46B n46L (by decide +kernel)) (zCons (mkMap (m:=0x64003) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x57218) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x139416) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x49773b) n47B n47L (by decide +kernel)) (zNil))))))))))) (zAppend (zAppend (show AA n50R n50T n50z4 from zCons (mkMap (m:=0x621185) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x4b3b79) n48B n48L (by decide +kernel)) (zCons (mkMap (m:=0x516192) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x35068) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x156120) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x3aa974) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x410683) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x93974a) n46B n46L (by decide +kernel)) (zNil))))))))) (show AA n50R n50T n50z5 from zCons (mkMap (m:=0x81753) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0xab3597) n49B n49L (by decide +kernel)) (zCons (mkMap (m:=0x12758) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x106492) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x118752) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x421161) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x512171) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x61531) n0B n0L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n50R n50T n50z6 from zCons (mkMap (m:=0x116530) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x116531) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x41612) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x106412) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x112714) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x566398) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x339664) n29B n29L (by decide +kernel)) (zNil))))))))) (show AA n50R n50T n50z7 from zCons (mkMap (m:=0x496492) n19B n19L (by decide +kernel)) (zNil)))))
def n50C:=(IC 272 (IC 128 (IC 64 (IC 32 (IC 16 (BC (JC 64 16 0xa18896126089832604980263898f263498c258c960262c988248)) (BC (JC 512 16 0x8d8c1520213ea311f1c2a8c8e1508230531d182a8e149c20010af8805203e6c1a01559100a))) (IC 16 (BC (JC 512 16 0xac842151460aa221341110a8420c6478aaa63c548680faae880520353ea218c14c1100a40437d47478aab110a4d701)) (BC (JC 512 16 0xac801547400a901a1f48d014480da1899f6501182a6044012222510d31019ad407d57203ea3984548851)))) (IC 32 (IC 16 (BC (JC 512 16 0xb0601559308aac9885560c62a69407d574210a3a045507182a80880d34203e98111b4d1005a60442947c00aabe005501110a)) (BC (JC 512 16 0xcc46468aa34535b100a44636d4035169118ca51f062a8c831547316c881235f062aac8315444142a3a0c555880fa))) (IC 16 (BC (JC 512 16 0x42407d200e686221566c42ab1611556c00aa0a2214d680fa6824c7468aab610848941437cc6c78aab510a44181)) (BC (JC 256 16 0x6a40fa838d2a8029c04368fa8d802a6884828d632ac863298e880a8d880a4342fa89198f880a8d8e2a))))) (IC 64 (IC 32 (IC 16 (BC (JC 512 16 0xc822585a0c7100aa3890d51c68aa822435411a2a8314a1b53ea360c5501062a830cc235a0a023454d129)) (BC (JC 512 16 0xd422005122ca4409944882952c586a950df4d0a94450d72214aaa3c5560c42a44a8d1478aa2c331e29))) (IC 16 (BC (JC 512 16 0x684429514442a8510a55b042a81888530224e98d1274c0f146609d3022289e0ca88da344016511aca54d161a)) (BC (JC 512 16 0x61442941c78a9a10df44179808f1535ee632005488865288800d2235149a910a4c6f1303823e305519100a)))) (IC 32 (IC 16 (BC (JC 512 16 0x808e15444042ac1845505100a818805208668a201517096114d0c4028831288c40244625135b16c9118e7564c02a)) (BC (JC 512 16 0x848c21442042a2e301511180aa3880559a086901adf566c22ab3631550c70aa1102893962880550c60aac10434d1144a))) (IC 16 (BC (JC 512 16 0x870cd4c70a911d2c688da80870d43c006a3e1085071c2a4774d1470ab4100198c842146422083088d052)) (IC 16 (BC (JC 512 16 0xb163154106602201541100a8388054245a098638555d002a8a6825424790a210e15171e0a888f05233036911b3551c2a)) (BC (JC 256 16 0x4069fa8b610a812961880a88610a4460528b600a88600a4062fa8b830a88830a434452a18f2ab2632ab3602aae822a))))))) (IC 128 (IC 64 (IC 32 (IC 16 (BC (JC 512 16 0x8f8c053144515a3028962a6682530c46ba0c55108b630531a214ab60c55021944612958b10aabe045511030a)) (BC (JC 256 16 0xa58f0a6a685268518c4130638c0a608c0aa166daad8b5aa16a52a18eb2a18f0a888849388d8c0a))) (IC 16 (BC (JC 256 16 0x828c0a818c0aa16852a28c0a48a18c0a408a498e8f0a8c8f0a6a51a18a4a6b6a52a98eb2686a528859)) (BC (JC 128 16 0x8e8d15191a2a85431d2b0631546d14a3a30546470aae83154718aac98c558300aa08c154718298a30530c60a)))) (IC 32 (IC 16 (BC (JC 512 16 0x8c631547c182a320c1486d0528b24b1c60aa02301564c20aaf8305593102ab20c1507180a696829343494a80b8)) (BC (JC 512 16 0x8e20c73082a3204551ec20a8c6105303414980a2d0c0528e600559b002a3d801518c00a9834219490ca31d060a))) (IC 16 (BC (JC 512 16 0x6928a4192c3112968632931946398c151ec60a8c630531b414acd8c155d040a61682940c60a9a184a4c251)) (BC (JC 512 16 0x8f20d1b494a8e341506b169632946b18298da4a5c060692931c682a0162d2c052608d0546b002a3482b0))))) (IC 64 (IC 32 (IC 16 (BC (JC 512 16 0xa68f0554c790ac98e94c6d452606a29513336aba2cb544d452b051c78298e3c14c11e0a828f0540c782b01451e0a)) (BC (JC 512 16 0x808f0541c782ac18815411e0ab26005353594a3638151f1c0a2c30365a980a558682cb622cb2ccd9))) (IC 16 (BC (JC 512 16 0x6200b5a05a98ca5288a94b0c7829a90ca51b060a8e631521b514a363c151249aa627d334e6b90ca4c71c2a)) (BC (JC 256 16 0x78a58e0aa68a5aa38c826719a68e0ab26b5200a68f2a8c816a5960630a80831a686afa6af9b1630a)))) (IC 32 (IC 16 (BC (JC 512 16 0xb8534592a2a0034d0394440753047029920318d082a28e2141b386910f3188d0280670d33c0069920034c001)) (BC (JC 512 16 0x60689d50c5929a98274d0805a6b6029238e6a6388446896b28c635a098942c71c0a6050a24860228344141))) (IC 16 (BC (JC 512 16 0xb1620557c082ab104a562c00aac810520945ad8ca4c0d652656cb2b03698272c6d652606a9d3421169a6c2d0c13a)) (IC 16 (BC (JC 512 16 0xad800556408aac1841538a18e055835a09410d294288d74006a18935a8652ad830557a094ac5841566c40a)) (BC (JC 128 4 0xa963a554c74aba0055430d2))))))))
def n50X:=cutIndex n50Z n50C
def n50t:Tabs:=((Index.flatten n50C).map (mkCut true n50Z),[],[[]],[1,3,5,6,7,11,15,17,19,21,22,23,24,25,26,27,28,29,35,38,39,43,51,54,55,56,57,58,59,60,61],[0,2,4,8,9,10,12,13,14,16,18,20,30,31,32,33,34,36,37,40,41,42,44,45,46,47,48,49,50,52,53,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50tp:TabsP true n50R n50T n50t :=
  mkTabsP (cutsGood n50Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50cfg:Cf n50R n50T n50E n50t 532 31 33 n50X:=AC n50B n50tp (AB _ _) (by decide +kernel)
def n50w:Code:=K 129 0x1f47ca24ed81dad187ce4c8f93264e4a8 512 455 [0x172c119ec1629c02e7a3dbb5d6e1739bc2af019053218ec9b62beef520023c3d6bb7239a93b6506acb5180bd1becf35946e84c140843a1409830056fb355e8b396db595a902e805a2de]
def n50h:Code:=K 1065 0x1ff59191e372646f264e4c9f264e27264fe4c9c93932724f264e2a7d8aa54b8b93277932724f24c9c7464fe494e3645f264e2714f88f931938df264e4c9e4c9c991ffe4c9c993c9939327c99393279327264fc99327264f264e4c9f9327264f264e4c9f264c9c993f264e4c7264f2631e4c9c98f539237684e593c99327f131993568a79c90 1024 409 [0x1dd735b76a98761981578045754e518e3350d31fc7b1d06a1a40e7a1914a9162e491809fd6c57b5c1501541021d14059e31d9c95f9312fc972387708a125e025145474e47d4902775d6f47ce84ace12d0a327871138480d42a08c2084e10811fa66d772417f72d7915cd62340f20d8f3a8b62cc8c0bd902585d4d88a1700b4880683e0c82e08801ff7f1f77cdf27c5f07bdee7b5ec799df761d6751d2745ca719c2705be6e9b86d5b4515b26bdac6a5a6691a06759a64d7c5d16e5b1635815b5654f5213f4c9304a1274951d4711a4491043d0e42507418fd3e8f93d4f43c8e9388df378dd364cc314c2300ba2aca929ca12809f2749b248892106d18850124320c42e00a0a805f6789e076dc5711bb6d9b36c1ae6ada26859f67992621855cd715b56b5895c569565514c525414f93c4d11845d03405003c0ec39ce536cda35cd1338cb320c3304bd2c8ae270791bc681344b0f03b0e8390a1e5785a8665895494a44d0b429083e0f1380dc354ca310bc298a41b06616c56115d569d9c5d565590d22688b22053148400f4186947c0b5ce70198454e631829815fe7ed944b4c72881c05401036067e56a59d4b3f98a17d210d8b50b011845ea83603480b00980a779443ac862047e1c8701ac5e11c377ad9762d844cca84dd292147a1617a4bc0010d0d43102050ee3fc13825f57e06e4e0590ac246fca524c3e7698239214,0x6c1a7a5cc70dbc065e7634d83353b2b4640c04a6e5ad6598c6017d5c9664641757d57555434791b444fc324b12b0aa26495208801e07313c410fc330781d03009791d373d835d968561404f5043ecf73d8ed2f8b72508f1d4631504c0d1d9639535452e3409811844109053ccaf181260143883969584cf2ec651842107dc800c12771954d5424e9bd534b816a077d12301dd071c6768d2c3bc08]
def n50j:Code:=K 1101 0x1fd93927b0e498f6872564ee4c9e4c64f1327c4e99389e4dd911f264e49c93f13c98c7de4c9c99131df264e4c9e4c9c993f264e4c9e4c9c993e4c9c993c9327e4c9c993c9939327c99393279327263fc9939327932713c99392726554f264cd1fb2668e4c9ec9c993c4c7263d8728e4b926f25391e7c99393279327264fc99327264f264e49f264c9c64 1024 409 [0x1f27c5f07bdee7b5ec799df761d69bd362285c02d22019d4749d1729c6709c16f9ba6e1b56d1b26bdac6a5a6691a06759a64d7c5d16e5b1635815b5654f5213f4c9304a1274951d4711a4491043d0e42507418fd3e8f93d4f43c8e9388df378dd364cc314c2300ba2aca929ca12809f2749b248892106d18850124320c42e00a0a805f6789e076dc5711bb6d9b36c1ae6ada26859f67992621855cd715b56b5895c569565514c525414f93c4d11845d03405003c0ec39ce536cda35cd1338cb320c3304bd2c8ae270791bc681344b0f03b0e8390a1e5785a8665895494a4bd1342d0a420f83c4e0370d5328c42f0a62906c1985b15845755a76717559564490d22688b22053148400f5a51f1ce70198454e6318290b4180b011846057f9fb6512d31ca2070150040d819f99b0365a96752cfe6285f2d5ea77a779ca719c20d80d202c02602945511193ac862047e1c8701ac5e11c3704deb65d8b611339d5374a4851e85810d7a000a87e10d0510c408ff6fd231b9381642b090e1294930f81a9d273851da6081b79c19634d8334ad1904a20c3005e097d5e9731c36f1b96b596631805f5725995f55d5550d1e46d113f0c92c4ac2a89925482200781cc4f1043f0cc1e0740c025e474dcf60d765a1585013d499043ecf73d8ee3b4be2dc9423c7518c54131d9639535452e340981184410a76414f32bc600e0050960e5a561,0x9a0cf2ec87194610841f049c800c040d20777135655424e8d66f4b89b54d9a407169f47767948678741c768cef4b1cd6ddaa61c08619815795d5394638cd434c7f1ec741a8697a1914a9162e49105a027f5b15ed7054114154104ec679ac767257e4c4bf25c8e1dc22849781466e51d391f42703a0f8320b821e375d6f4ad1f3a0b428c9e1c44e120350a82308213842047e99b5fd772417915e6a2340f72d8f3a8b62cc8c64096174e40be007fdfc7ddf3]
def n50g:Nat × PackedIx:=PX 512 18 262144 113 [0x9349a33191b0d9dcee43a1c4a2597cbdacd6020128b459249247233399e773b90c85c8e441a0dc2e1]
def n50m:=MX 532 822 1024 204 [0x390e43921420c83851244912449214390e4390e4390e4850e4390e4390e4851455154551545850e138614010040100401214390e439214384e1384e1850e4390e43921420c8320c838512f4bd2f4bd2f8508320c8385025094250942585124491244912485145515455154551614384e1386140100401004010048512f4bd2f4bd2f4be144912449124491248502509425094250961451545515455154551614010040100401004012144bd2f4bd2f4bd2f4be1449124491244912449214515455154551545515458500401004010040100401214094250942509425096144bd2f4bd2f4bd2f4bd2f851244912449124491244921409425094250942509425,0x19c67851906419064214358d635a143b8ee3b8ee851fe7f9fe7f9fe851364d9364d936851054150541505850f33ccf33ccf3850ee3b8ee3b8ee8500100401004018513b4ed3b850d6358d6358d6850d6358d635a14318c6318c631a14010040121464190641906421409c2709c2709e1409425096144ed3b85145515458512f4bd2f8512348d238512348d2348d2385190641906419064214491244921448d2348d238508320c8320c8320e1409c2709c2709c27850e1384e1384e18512148614390e4851455154551614485214852185004010040121409c2709c2709c2709e1420c8320c8320e14485214861409425094258512f4bd2f4be14390e4390e4,0x4a5294a61421c878500b02c0b8500701c078520d8360d8520380e03851ce739ce851c0701c0851775dd778514751d478510541505850f33ccf385059164598500d0340d8500a0280a850060180685005014058500100401851fe7f9fe8500802008851fb7edfb851364d93685119465198505c1705c85025096144bd2f850d635a144992649a1409c2709e14010048519064190850c6318c6851455161421c8721e144912485008020080221448d23851fe7f9fe7fa147edfb7edfb8510541505416143ccf33ccf38508721c8721e141705c1705c8500100401006143b8ee3ba144d9364d9368506719e144ed3b4ed3b850c6318c631a1409c2709c2785067,0x8506e1ba14769da85198662146358d8518a62a1440902850ff3fe143bcef8508a22a141d876851374de1448120850000021465194851795e6144a5298510c4321441505850f33ce142c0b0851c872214398e68501705e1484a128520d8361480e03851785e2140641985010042140340d8500b02e140280a8500601a1400401851fe7fa14739ce851c0702145dd77851364da1409024850150561401c078500300e147edfb8514751e141705c8500802214641908502709e14318c68500501614164598517a5ea144992685119466140d83685120481208510c4310c850b02c0b085010040108500000000850ee3ba1465194652145e97a5ea145e1785e214,0x8518260a144350d]
def n50a:Code:=K 513 0x1fe3c9939327c99393279264f529364e4c7c564f9327263931e4c9b27253e9c993c9329a7932713e4c79327264f23c4c97e52c9e4c64d6391f93271392c793270 1024 409 [0x1391f52bb86dfb72dbb6ad9b52d3b4ad1b42b7ac6989ea2587619859e375d795e16f4991f3a0b428c9e1c44e120350a82384e10811fa66d7f24059082d715f0bc188d1b80fbeaf972d8f3a8b62cc8c0bc192585d0053b48800a522e89a2287a1885dd562975464d622c8814c5210018c2af7721a53bc7c0b5150a69ca46054b4c72881c0db0d819f95a96752cfe2d45f05f19392ea09b18c32b2a41eb65d8b6113348ca800c851e85810c15c7f1a051380af13a49f86fca524c3e0680701686a041b79cd8334ad1904a0c322c7b1cc6f17a927e7658e54d514b8d026046110af18038094e110b2383969584cf2ec65186140841f04b20c7535b2ac59f276855dc655424e876a39bd2e087010835345ab62ae741c768d2c4867d891e86452a458b924416042027f5b15ed705411415408b8b217257e5e9312fc97238770902214467]
def n50d4:=F Wd 370 (Y n50w 386 512 [0x963a45efba021f96])
def n50x4:=(B n50d4)
def n50d5:=F Wd 370 (Y n50w 386 512 [0x34b1ff287c50e7cb75e3c77f2dc71e4b7cb185ed6fc8d4d4cb4f96e037a642f472669178fbbfa18cac4353534d0d531f34a6a66254c7dd8d3ee8b818e9531f96,0x96ea91664619d7b0b18536686158d7f7cd6af1f444f96ed9185e8e7cb76c8e917a65ba5])
def n50x5:=(B n50d5)
def n50d6_0:=F Wd 370 (Y n50w 386 512 [0x42f1230a5e4c7cca0ac282968726529bcc2978ffa4c85e3de4c85e3f5b77f230a6f00effa1819588614de9a185e3e6829bcc4178fbb1a7d0fa22413ee82f1f96,0x1f975d022be65defa2e9b4f918537969f282f1f34f94f3bc296ccb71056143e56502d37a6829bc4932865aca537934ca1f2b2d06c819b4138b5940b6b214de62,0xf1e61bfe50d4de996e9b286bc7fd3e7b8e97a65d2f1b6f1dfcb85e3de9fd41f474c8fa225d3e5d722f06eff974f6bd32df6230bc7bcf96e82f4cb7d88c2f1fad,0x36dbdd365f91b2d0c565ba6edf596fb1181ab4309c5616fb118537a6e82f2baf9a185e24996e9b286bc9a65ba1c6ebe65c2f1b2f3fe5ba5])
def n50d6_1:=F Wd 370 (Y n50w 386 512 [0x1adc9597b66430b3287c52d99743e30b74ddc6f230a6f7d0c29bc49f287c5e545ff230a6f286ff91f6b8227ca18cac286a6f26f96e8b8185d0f8c3f7b6674178f,0x3a83ed704cb7acde6145597])
def n50d6:=(n50d6_0 ++ n50d6_1)
def n50x6:=(I 64 (B n50d6_0) (B n50d6_1))
def n50d7_0:=F Wd 370 (Y n50w 386 512 [0x3595d641987697ac856501ab287c561414b587697414de995d112676974178f995d1c74994179e5dfcbd6417a65d05e3e65d2f3c56fcba0bc7816ffbae88904,0xb0bae8dc63bfe5d29bc3bf974179e9f2ba38e9f2fb174f7d0c2f59b3f7b667d88a26ca18acba197a65f62e82f1ef3e5d565d3df46d3e763b4bd6417a69f2bb9c,0xf2565d3dd66b21861430330ba1f16645b6954da7b8e9b28614def943e889f2e82f1aaff97b48b6d2a9b4d8ef7d8bd64d9431597d8ba032b0bec5d05378ff975d,0xe676caa3d66cd6a85ed979daacba])
def n50d7_1:=F Wd 370 (Y n50w 386 512 [0x1355bdbcc28abd4db321f44cbcedb3f7b6674d977be86175d641a67edb2dd05e])
def n50d7:=(n50d7_0 ++ n50d7_1)
def n50x7:=(I 64 (B n50d7_0) (B n50d7_1))
def n50d8:=F Wd 370 (Y n50w 386 512 [0x4bae81985d05e9975de8479f2ba381b7fcca2ed657738185743230ed2eba0661d8ba0bd32ba3a12676975d1cf2efe5d740cc2e82f4cbae8e78adf975d037022f,0x332f28bac22db4d9ef74d943e81a645b62a8ed97acab286185d019665d0537be5d7444f974178ff943e8e84f975d1c29bfe7ef6cdb4fdbec4513650fa185d76b,0x13f6dea6d99db2f3b559753abeb2e9eeb32887d132eba1b97ccbae864])
def n50x8:=(B n50d8)
def n50d9:=F Wd 370 (Y n50w 386 512 [0x122db1b4deed979455943e89975d034cba0bdf2eba3a13e5d7473cf9d8bae8ebbf975d1cad])
def n50x9:=(B n50d9)
def n50d10:=F Wd 370 (Y n50w 386 512 [0x4bae8e])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50L:Lo n50R n50T 11:=by
  have f4:=S n50cfg (nx:=B []) (nl:=0) (Z n50T 3) rfl rfl
  have q4:L n50T 4 n50d4:=(f4 n50d4 (U 2 512 []) (by decide +kernel))
  have e4:2 = n50d4.length:=by decide +kernel
  have f5:=S n50cfg (nx:=n50x4) q4 e4 rfl
  have q5:L n50T 5 n50d5:=(f5 n50d5 (U 1024 51 [0x8541508215282150d839090360dcbc0d8360e4250d8c42f2148509c]) (by decide +kernel))
  have e5:25 = n50d5.length:=by decide +kernel
  have f6:=S n50cfg (nx:=n50x5) q5 e5 rfl
  have q6:L n50T 6 n50d6:=(A (f6 n50d6_0 (U 1024 51 [0xc430e1b8701510e1a0f2190d835092180d8442f0360f2170d855096160d85a2f1d617dd5755d374dd374dd017dd0751d374dd0741d017dd0749d1742148549c,0x250d8360ece5158251b8250da171582515c560949309459094c10d893054260945931616160c430cc20951e47855154c41583546d1b888551811e096220d83a,0xb7771dd774d033c6a340a324c83054a82de1f258a417c608b0972622589c1587e2489a08815d58141587a2b190604751c46d1a1645a2105320e1d2082509826,0x22a0909e26030258438a6140a49b25c98860bb0dca60dc24088a188c3a274372986023df3785e17c9e8789e87c5ea7c1ea775dd781e2785e1755e0755df8a1dc,0x2542908860004438a89f0a4a8090ba2aa210a415]) (by decide +kernel)) (f6 n50d6_1 (U 1024 51 [0x22a080470543b1548c054360d8244ad2b4add9779d9775dc11c472dcb7755db4ad2b755d98687c0dc240921987837090380dc24880298549724c01190b42d4a4,0x5f3b045050eb3a8150d8363a83619c6617caa2a45f110442a0a817ca887e2a29c201103517c5f298a6190443b05f17ceb3c8151103617c363a8362391823222,0x12b7bd2b081ee081ed7a84711cb72ddec76d2b4ade87a060]) (by decide +kernel)))
  have e6:84 = n50d6.length:=by decide +kernel
  have f7:=S n50cfg (nx:=n50x6) q6 e6 rfl
  have q7:L n50T 7 n50d7:=(A (f7 n50d7_0 (Y n50h 532 1024 [0x223c0a0502814380a05028140a05028140a8e8e8e8e1c1c1c8e8e8e8e23d1d1c38393fc3838391d85a3b0b474ff476168ec2d1d85a38153fc0a050289070783,0x9c6773bd349dff7d3fbff7f8faa1a19c56fd37eac7405b96e5be7e79c4b7feffdc0f69fdeb057d7d7a32984a412b02f71a41a0d070a80d0d20d063423c4788f,0x101d294c90e8493b3b9649c820490b73f63b9021e25e6479468e772bb7613f4f6525ba1166bbea1fc7e97d32a287a4edb15df50fe3e150efa64b77efa16fa6871,0x12bf86ef5f8c5e95817bd7733f6caa8ff8ff506b36ed9cabeabe3857c57d10f66a3fd8828d1d1050d5ded13b1cf99105b788fc888881a206896508896e25b888,0x2834a5294f632241e450e844e0114380114480b8b90b044610f0444196410244c0cbcfd8ee28008f3120235c3c46781171ddbbc6a7d7c4a11487873bc377d784,0x6e3f6579eaef03e9e81fb1d8d3da7bb13bc0f03cee94a53f294a5294a529ec20fb1d841f63e7e7e7b083ec4efd8f9f20fcfcf6322d3d914c20c6a0f229df22,0x133aba674ce610a673085b4480c4c4c4c4f2f210b747611722409d9d0d3ac50b845810f84541965778eef1f9d6316845c1e1bbf873962c5e1ceb3bc4edefa600,0x3c7778eef1f1f1d6fd93d766b9840be610aebae5c0aeb15889422d02f2f0812c96e7ec76fd09e274f3c39ce776f39d673f6cf1f1f1f1dd8842200e3bb1805de3,0x29ba5de99129085ba3b08b899d92270627979473a8de7d7a7ba62b0bb8ebbc7e7b365365bba5ce091dc7613c4e9e7846dded91d62b114845c16d6d5b777ed9e3,0x529b295e35494a52a7f981454afb2831a350a52948d7c24771d84629d5c46788e4620897022626262623c3ccb2bb09f772cb24dd378bc3c293827b15609f2762,0x10b82eae99d9d5d9d5d75d723be477b13105c222223231045188044c4c4c42223965949265965e779d27f09c292b93f9c9525294a5291a95f3df1c3508528509,0x11b7dbe8d20c6cb2c1d1d91df23bc2e9ee173bc2e904589de572bbbe310621162111111c9fbc795977e5249965c61705dc7c7971e5c75d75d6e2b9672cf632ceb,0xa3a3a3a3a3a3a3cb4b4b4b6df0e8e8ecb23a3a3a3a3edf4e91e5a5a5a586a3a38da294528a0d47969d4ea5b4d961b2d2d1980d8771a043b1b3a9d5f46ceafb3a,0xbc7a35c5b08d9fa32a06be550853e977969696964747474796969696d36591d1d1d1e5a5a5a5a1d88f87636748f3a479d0ecea5a74f2ce86ce9e58773a795e5,0x146ae931f9f9f96596557abc9255e4918f5f5c472bfbfe457ed0d34646389c4d3d32c897a390464630918c278fd34d341974194fa7d3ec8a05de1d08e011b446,0x17e49239b2e508449a1b1b1b6526523f2477bf7136ca10891fba2380934fa7cb29327ef9232cccc91374c411bc999b884d94da725a6dada58c9c3885e9242dcb7,0x5294c9a3972e729329249344b4b4b4b93492a54cb24bc937ba49bd3280d4923f4af24896969726952a54ca4ca41374fa2108449a486c6d9648cafbbbe492650,0x17966f263487d3249a5856123184613c7a31846165958594924927ae1396b7184a102f2840bd5bab709ba72dd294a64d2472e72c93906f3be491fbf2c921b5936,0x36eddb5294ab76eddb421086ddf8fc6de1d0847388183060c842116eddbb77dbea10843e410508389c6fb7dd3443efbf1008298be8be469111f7ffe66d1f23a0,0xdaf5af47c017e9fcff2ca4cb2c9bf1b19bdc3890d79cb9f9e567a156fedba93f3d8db7527e287bbd7a3dca529419f8fc0ca52948421084210a4210842116eddb,0x10d6eddbb76ed84c2726d44aaecea1835ffff98f98f18fbfc63eff8fc2ff9002ff4646bff3fff61d877fd877fd8761dfe1833fa9cc6a77a63cfb0c33be4aebae4,0x15294a5066c3603060c183294a55bb76eddbb76eddbb6a52956eddbb6130984c26130984c261309d6b5a84c26130984c261309a94dbb61b0db8d1a346d6a18306,0x119e89c24e0d0d3e97a53ec2d5db0fec7631ee6465194fa7dbfcfbd2d8761d87a5ff618c7c980c719ef4c79b1204961d2f4a7d3ef1e5f063b6ed86c36ea5294a,0xe59999268127cc611bca219969c961b1f599c71eda1bee36ee0b3995c38994d3d0fba0ca32f4a7d19465389c4d3d343892f49e0c9ec9ec734d93c65f5c59ac7,0x63e09483de57a4fd97425efe14fd582ba1fabd7c621af3ef77e95f7c27998142d7ebcfbebe38093835fafa5e8d4297a4b0d7ebd4ea78602490d7ebe41091c32,0x6bb97d7ab962809442440940239093c313e360c4f9301595a1409282420920246095c113f4513c68ae571a97c24c056568b95a660c4ffee6f9bff4fb80caeb1,0xa111b8542371bbef1b6d369b51b1ba6c6f4dd36363746e778db6ac82da6d57afaeb92494f94f7ed9e3e3cb26fc6c66f14fd96b7b93d8db723fb34cca7e846742,0x30c84ba11904b60b158c8612c065938995c4cb0398703c6efbc6cc3d34c38da8f418d8d98661c6e778f020781e5a09de77d36771a84211308421084210842108,0xdcbc7c6b2dcf6bcf7cb1fbbe476d25df4ef91db4a40086c25e058ac56558c85212c56325826e9ba6eb158f9fcf989ba37cc0de4b038f338ced8f2c16031634e,0x30d04f7c74ca6ccd9a2590718e7132bf6bb693d765bf1b19bf93c4446bd0853e4ebdf14e179e33b2db19ac562baeb93cac13005b5b57b2bf6cd727e3e3f572fa,0x10ddb771b644de4f8e1661b8b3d3b4ed3b73732c9c42f38ca4f96593f1f93dcd9acb650ef448841b346626e8df303741c7d68d8f2c4927026fe7f3b6961b6d3,0xb7ab3d9515bce1c22bbd68ac2111d021081ee07afa0791ccee3efb5e9a4281e51b8f0c0c1abefe9e5bedcbeafbeae5471e646f1be626e5877c9e59cb393b8527,0xb7ab3aee6725ce1c19db2d7599dabdabcbdf3e3b0cf6676599bfaaf2af4a413202f7c5199b18fc7efdb35ac78f8fd5cbeae5e3e3aebaeb437b7df759eb3d677d,0x3e765965249949f2cb26fc6c66f56622225ad09c3892baeb92b35e1ee5bdccf378b45a852de51cde9349494cb2f47bbd1ee2d64fdacae57aebaeb339bf59eb3,0x5e5c6cbfb97f72924c92d2d2d2ffa9797f72feb6ed97426674cfc7cf4c80b1f23be477bbe4e2223274dd3770bc283f79de779d27c7489b8b3d78b3d3b4ed3bce,0x1c6c6c6c6e97492fa523f4af24c4035d2fddd2e925a5a5a5a5d44b4bc6fddfbbf70d6857d2540a926952a54c6c6c6c6]) (by decide +kernel)) (f7 n50d7_1 (Y n50h 532 1024 [0x198c06b1a2eedd17636345cd88b9b0acd88b9b1a3a38da234572b8d2b46e13304be0acacad8d8d8d8cf2e366ffdcdffb9bff737fee6ffd8ba2efeff737fee6ffd,0x193e591de9d8a52e2b4a5294a5294b94a5dff2fcaefaebaeb9541cc9a3972e727efcb906f3bebaebaf2924c9294a78d391c72d31b1b1b1b47b768e88d3f4ae57,0xff12d5fd52a06d90397f5bd96f65b1a3508420f7b4409211a3efa137f3eb0745f4d11a1c4e2346a11ba68943a49a249d1f7d0a5322fac022e71389c74aebaeb,0x6d96947bc245a2d3effbfb8618316956edfa7789429525294cb8bfb9fd2e94a50a52cfe72e432d55bb6b6dadb6a556f5ba5d6e96969697f75bfdfde3877877b4,0x49cc56293b97cb2735c19ab97cbe5f2d4a5283060c189dbfe27139e24e78aa221a8897fcf10c19e331006e5f2f97cbb7cb5294ab6a7d6eddbb76eddbb76de2f1,0x797cbe5f2da58f40d234a670695a5cff6946e0b048c160908421084210842108472f97cbe5df7e5c66691a519c679fe61e7fc6661c6661c6661a10841389cf1,0x22783060c183294a53b77f9d9da22d222d1e2ecf153c430678cca01addb13c27addbb76eddb5294ab76eddbb6f178dbc14df60b057df9737c4508a114076198d,0x2a5293cd2987509f09f7ca183060c194a529294a5294a5294a5494a5294a6ddbb76eddbb76eddb5294ab76eddb4a52976761ff3b3b3b3c5da226b94a62a8309e,0x5b76dfe5b3f2b6ea]) (by decide +kernel)))
  have e7:75 = n50d7.length:=by decide +kernel
  have f8:=S n50cfg (nx:=n50x7) q7 e7 rfl
  have q8:L n50T 8 n50d8:=(f8 n50d8 (GX 616 n50m (Y n50a 532 1024 [0x156265a55eb6fe1fd5fe8a35aa99295295299125bd5ceddb4551a13213251aaba9b0d8c33630cd9a6a54a55a7acb72bcfeda8d0dd46a56b5b6a24a1d6cd977c6c,0x16e66e63c3736a43ff57555e73ab55b8916deeeb6f2bb6aaf581caf571b69b6ae325231ad1a55596acead56c29bb6135f556babe26ba6b66b2aac3aaaacd5dad5,0x1aa2aa2aa23282482482482482465048cba164e85250850fd8044fc80ceacceac36e561f71f73d9f73d9f71f71f75513872a87356de6debbdb79157a57a2121,0x55a959ada892875b562b6abcab5adb619b155954aef954931313131313131300142a0262626262626394085bbe5298989898540560a5d683cf5ea835ddae6aa2,0x6d97c56c60612adb58e0e5b4758557e448562962887fedeaaace76edac122afddd57e57ad55d95d80b95d80b95db4d5c95cb4d3e9195e7f6edcb5096cd8ad437,0x5bbaa89ea888102041a55d2b888a220afeffbf76d999878cc12c1bcaa88e755ceab79556eedaf440efa05de126fb0e9bee3393395c6eaaaca556af9bd5fac2d5,0xfbfefddb66666666277304ccb0ccdad150208c4118810205deb3c1e0c9bc33df672672672672652138957d5f57d5f5d16adb2d96cb646d090d426666666655,0x2b7d87797cafa4fa4fa4fa4ed55df97d17d17d17d57a2e7927927927924561e95f45af4cccccccc40810204081020cccccccc1239668102040f7a0f7fdff7fdf,0xe6e6e6e6e6e6e6c8e472391898de6e6e6e6e99be5f2f97cbe5f2f97cbe5bb691c8e47234ec8f491d848d779158cb374cd8ccd77f373737376b45fbd6fd16f0c,0x6ef2f9500ab2aeba54086e3d88efad179dfa269a29a29a232b85c2e170b832b8432aef0576b808e88e95d458a497008b2ac8e477b23bd91c8e4791c8e4723cd,0x1bba97e5fd1efd01bbbcbf0e47af887e45e77e89a68a68970b85c2e380a95ae8a04410110c5591c8e4723cbf2fcbf2f80404285402a05de5f45aea2d7034afa57,0x1e8b0ffb6fd86c3b6e76ffedbf5bf4b777ede6f1128940c5de0c5ded35da5dad3502b694d6fcf1bf9f2b5adb0e5b362892875b5ad15ad7491b6c33630f7177db8,0x2944a250312818945da5da5da5da4a6247fe7f9fe7f9e0fd7d21bd2dffbf5af4ff7ec3b7b8dc6e371d1d1d1d16d7cad925b7f6f6f6f6fa5bd1fe967a5bd7b0e8,0x22b13b9cd79cd1dc3ee7a3816947dd1d1d1d16f6f6f6f6f6f6f6fd1d1d1d08b4548b6f6f6f6e0ddbd8747474747458742de8b6f6f196f196f6f6f37d9a512894,0xe8a2d8dbbd1c095f158aeebb399c158aebe95f407ebcd79caf35ddb0ac569d84a4ec255842557af37d7daf4ffaf75d1935c667186e747d36d36c194dc194dc2b,0x69f4fa7d853d166fd36bd3ff40b0b77c2c2e302d8c82f40ba7d3e9f4f8e437a05858585e817a2d7a5fb2beafabeaf862be18afabeafd3e9f4fa7fd730b0b0b0b,0x1adadadd2b4783c1e066d63c0cdac783c1e0f0783c1e3133133133134bd695f460eae20fd0fd0fd0fd47186986986986a9f4fa7d3c2c2c2c2c2c2c2c2ec29f4f,0x174ba793c9e4f24daa90c760301ca5d2e9b08ec763b1d8ed84763b1d8ec7749bf4adadadad8cad8cadadad8cad632d2b6b6b6b6b6b63b1d8ec7745be8b8445ad,0x22626268a6f6a752d54d54d542355355599635342b030303035135135135147522223c9e4f2792030180c07c9e4f27930ac6c880c0689153a5d2e974ba5d2e9,0x145b1ae781e78182740e2f8bdee2f7b8be2f8bfdbedf6fb7dbedf6fb6ccb04c4c4c4c4c4c4c4c4c4c4c4f53a9d4ea753a9d4ea753edf6fb51f6fb6529b41c1313,0x1bbe52e546d163b1d8ec73da3d6afac5b45940e338bea7a537ae2a9ea9ea9ea9e326486432190e5388718c4332432a56308e9802f2ac0465572a5c74a14b091b,0xe2ead5d752882cdc1536aa9b8a9b5c54dad3d32492658892269923f12dcb35bb3c5a452b1ba56d7ddf35ec763b1d8ec763b1d8e5defae5e2f8f698ec763b1d1,0x3abfd537a1414141416fbaa9aa9aa9aa98924924884924d99624142a5695a5695cdb178a9b4d7b5ed7b5f66606060608ea8ea8b9414141414151b0546e18185c,0xd2e5ba96252e8696c145d97a13d9c964aff257f92c964ab2566b2cb2c6d59636acb2cb2cb18181818181818185996028282828282828282828282981818183f,0x187c3e1f0f87c3c4f0f87db04e260e0e0e0e0e0e0e0e0e0e0e0c3e1f0f8789f8b3fa27fa27c1c1c1c18bec1652b8eb8eb8eb8e13dc75c75c75c750d0d2e974b,0x186c361bf6d966ca42375badd6eb75bb0d86fdd7eea27e2cdbadd8c239aab6a5ea5ea5e86c361b2eccc423314352484e92424ff375badd6e9259de552f43e1f0f,0xdcbb2b9d7a72ab2d236c459484ab544818d703a8e64eaac95ae9574d4445106baf5f5c5492e2cf175e9c3c75e275ec85559084f54473aa2551116a2ad8942d0d,0x351d2cd6734d49686686a4dcb84bb9665972553553571a0ae5c25ea4bd4406836ceaba318eea74a6aa6a99fae33f5c97667a2c4e9e0b0960dad2a9a962b39aa,0xe779797962a30048bff23c546ffa6dfea6eceaec9389c12d957465212c6aa3aa3baf4e69574d448e59d454650d739d34d34c9c4e277af1138c8427642121fab2,0xac2c39e3e23b79797979797979797979797958585858857fa8572bcbcbcbca2f35dd555555555555516161616162a2c72c476ac4eebe9cc0e9dc0342bcbce779,0x33c9e4f286873b9dcee765cb3bf73b439d5922ea894ff0dff566beb0b787ef85ffc2feffe1f0f87c2c145d91ae1fde19b787cbe1f0f87c35858585858585858,0xc815e33d84f3dd89596cb65b2d96cb651becb65792aefd0505050505050505050505050506cb65b2d944a1e1bff082828283f505daa793c9e4f27837cf2793c,0x1070707592ba90a5918e33ccf18e9028f28eef7f7f7a7aa32a32a3232641c1c1c1e5481e4481cc83955903d8048315596c47947767f71d6f71d21c67f717218e,0x3880e3232323222c9e10a5e1e1e1e0e0cb7065d9b32d9191919310e3579c0e0e0e0e0e0e0e0eb30e50dd21d1fcb20e0e0e0e38bac70b3ef16d164388fa8f607,0x63ca3ba6f1c5a8275e5e60b5cd5cd5cd5cd5cd5cd02360b02360b3ddcd3ddcd78787878787878786dff7b83848d6dec8c8c8c8c8c8c8c8c8c8c8c9e1e1e1e129,0xfe7e7e7e61e1fbeb92a91ec3fe7e7e7e0696a1a5a8696a1a487fcfcfcfcc38594930963ca3baf2f2f2f2f10e3733f9f9f9f9f867f0ae1d161648b9222a2509e,0x818b2ba8eb42c5e8da27047047047046fc6f55f58fa8f6bcbcbc439bb0df3a1c13af33a1db087c3ab9eb9eb9eb9eb9eb9e7bb9e7bb9e372372372372fcfcfcfc,0x12a54a954267f7fe0d3e9f4fa7d395d3e9f4fa7d3a1121121121178f8f8f8f8f8f8f8e2c1baf8b93238ef1f1f1f1f1f145ca8dca4cf8f8f8f8f899f12b8b035,0x640af2f2f2f2f3efefeef4ab6ab69eec99ec5cab6ab6ab6ab6935353535353534aa6a691ca954d4d4d4dfb17df64cbe952a57e9542a42a42a42a8fe0f693691e,0x314513c0172a5651a0404040404bbe2238bc9b40de0275e008080808e53d6395023ac3959fec74bef3fd8e546717fbbcbc01010101811b694a8118e09e90218e,0x1aea9a2d166555ccaab9c9c9c9c99119300644022d168b45a2e42833a52a4994d4d4cc6aa19eec19eec1aa1aa1aa1aa1804040404c808080808099012a5e2980,0x2f7744f788d74574574574574485c85c85c85c64e4e4e4e4e4c9c9c9c9c9c9c9ca2cdb916727272731bd5d1493eae8a1500e4e4e4e4cc8cab3a999729e75332a,0x1d0d0d0d0d02380470343434340034e14142a06868686822515d44a2b805001400505ca31689c89c89c89d22c05e097576f2ba8855d90e43e2f254875e9ba2ba2,0xad12d12d12d150ad170cbab35f5dbf247ea24fe71387f9c3fce27138596b34a6b82b82b82b8224b82b82b82b8236ac92c92c91b5649649648ce86868686819,0x6abfd66b18bac62eb359acd66b046231188c46231188c46482311ee091fd8d8d8d8d8d8d8d8d8d8d8d888c4623119768aa7f8909093ebfb1b1b1b1932b1a15a2,0x162a8101b2d701b2d769a7b27b69db3628322a048db7e8734a439a527f5b4fad6dea50fdf941a562d3d93d93d93d93cada795b73b6496f5282834a34a34a34a,0x374d74d74ca74a74a74a75a6b9cb9da7b8b7b8b6a0d6eddb110eb94875ca46da3a9459942e562da1719719a06fb6fedb9db5ba285b6f4adb2d908a04a04c5502,0xb2592c964a2e564b2592c9b32c45af45f1f1f1f1f1f1f1f1f1f1f1f117c7c7c7c7c54a54a54a54a7efdfbf8ea46399153e8517a17a17a17a482ba6ba6ba6ba6,0x145775f4d7495ad66bce579aea54158ada2a1293b095521280c915589dd7d398133b846afc5d406b4512d6ebb3cd79f38c3739b69b69b69ba6e9ba6e64b2592c9,0x1a84f0322861bbd63b0267788286b6120f8462eac2c39d873b0b0b0ab139c1b5bf6fdbf6fdbf6fdbf376fcddbe2b158ac56eec09d89dde73399cce0ac568aa9,0x2c0cc1cc1cc1cc1ce170b85c24f2793c9e4f2793c9ea98362476c2c2c2c2c2c2c2c2c2c2c2c24f2793c9e50a928765145451ab0b0b0b0d761a84f2793c9e4f,0x3f586ab885a5a5a5afe5afe5a5a5afe5ac2df4b4b4b4b4b4b4b4b48188188188183a1d0e877ef0e8384a122d2d2d2dfa5ae170b84dac14e136b05385c2e160e,0x220035f5449fda6d32748157ac3b8ee3b8ef36a3d15d1557ad36a3d377ac3b8ee3bd08743a1d0e876843a1d0e8743bf565beb0f30f30f30330f30f46d7d606,0xaa71f1bddd4a830303031064309d18a830074ed6b2ec173be58deed86e769b4da6d369b4da73a055a73a055a460606060baa3c5d77f635a34becaf3fc47d6ae,0x373737373737373737373739ee6e6e73dcdcdccc4c4c4c071fb838e559a478a8bf922c546e6e6e6e51b9aeaaeaaeaaea9bb329bb32aeaaea1818181818181818,0x34355a1287674396a10d2699423fe80e37cdf37e6cdf9b37cdf37cdf37e62626262626262626261538f923ba9313131313152600e9db0dcf58ef9648ed6b85b9,0x71f8fc7e3ea63f1f8fc7e3ea63c0e9dba5ce01a87cb11de3f1f8fc7b9e3e239ab13b349a4d269ce7fc69ce7fc69349a4d38fc7e3f1f4380ea1bbc450dad8401a,0x652e741cf3f3f3f347cdceb5fd7f5fd7f5fd7f5f69e69e69e69eb970977044e9e0496e4edc954d54d5c68ab970967825a749697c4b962aae94e3ba9d29aa9aa,0xa71d863bd0daeec6aa3aa3baf4e68ef477a249692cd5152ac35ce74d34d334f34f34f34f7cbef7cfca753a783c4b9277cfcfcfcfcfcfcfcfcfcfcfcfe7e51f9,0x37649c])) (by decide +kernel))
  have e8:47 = n50d8.length:=by decide +kernel
  have f9:=S n50cfg (nx:=n50x8) q8 e8 rfl
  have q9:L n50T 9 n50d9:=(f9 n50d9 (GX 616 n50m (Y n50a 532 1024 [0xf77bbddeef7484848485dca5cd1f62375f77bb77ab00badeadeadeadeadeadeadeaa1090909090d42102a858f654c7f2a7bb9d599d59dd02673c0e9b02e9bb7a,0x49f27ec111feef1fff775debaff793f0dd1961d36536536552ed91152c00d9ccdae6efe78ccf5fd1d4ed1768aa6c3a6c326ea0884848484848484871fff77dd,0x19be781e781cdd8b0d83f7c537c59bb76b04413e4fd82221a9ef886fac9f8728cb0e9b29b2b0441b7fffc9f87e77104ee8d9108844221db792a7fddffbb27c9f,0x113cde6f379bcde6f72e5cb88fb1113c474a61b07e6f377c40f8b6ed6ed6ed6ed6ed6ed6ed52a5cb972e4815c8aab952e7fffc5109dd89214ee2ba29bfc401a85,0x379d5ed5ed5ed5ed5ed52a7cfcfcfcc837ca3f353e7fc38ec38c585602f747df3fbe7cfefefefee0350b17d8847113788c56af6b972e5cb972e5c11ef7ac489e,0x264c9545c691546ef233a30802b3e7ad6a96a96a96a96f9f9f9f9f9f9f9f91be1aabd78b61bfdfdfdfdfdfdfdfdfdfdfdfdfe7e7e7e65311c8b97dfdfdfdd1f7,0xe9ff923b852771bdfe4988851be743e7438df8b0d83ec5a7e9fa7e9fa7e9fa7e6e9f9ba7cc993264c993264ac3943746b465153264c9946ef44aa2f846318c99,0x2fe6de5f2f97cbe5fff2f97cbe5f2f97a7a7a7a7a7a7a7a649f5fdf1c51b448371b8dc6e371be9e9e9e9a375a2490b0d83f1cd0a371bc6321ea69e9e9e9e9d4,0x1fbfbfb47ec0699f67d9f9b67e6d9f67d9f67d9fa1a1a1a1a1a1a1ffa1a10cffff7f7f7f7f7f7f7f7f7f7f7f7fa1a1a1a18b689e8f28daffffffff7f7f7f7f8ca,0x10783c1e0fa80f8506ddca7fffe141e0f0783c4886ae247930323c547efefefefefefefef3fde7fbfbfbcff6c048fdfdfdfdfdfd83c1e0f07b9710e58e685fb,0xffbb53535353cea79d4d4d4f3a9b0122a6a6a6a6a6a6a6a6a6a68f47a3d1e8819395da2e553535353454f9fe7e6f9f9b02ae7f9fe7f9fe7f9f0783c1e0fa80f,0xfa7d2d0d0d0d08aa51771dcef1faf671c5e9f4c6b21b0be2fcd8bf3606c2f8be2f8be2f8bf511e8f47a3d1f511e8f47a3d1e8817228f47a3d1f164e58fa471f,0x1a8d0d0d0d0d151a1a1a1a1a031d863b6868686876074e78fffbbf4fa73a1b7a73a1b7a7d3e9])) (by decide +kernel))
  have e9:11 = n50d9.length:=by decide +kernel
  have f10:=S n50cfg (nx:=n50x9) q9 e9 rfl
  have q10:L n50T 10 n50d10:=(f10 n50d10 (Y n50h 532 1024 [0xddddf6c2c10a843c10d876993264c993264c993264cddddddddf6c2810e876c3010b843810d0193264cc3206562c58b162c58b162c58b162c58b162c58b162c,0x1bbbbbbbbbbbb]) (by decide +kernel))
  exact AE n50B q10 (by decide +kernel)
def U0:=0x3ecefec03a8eea8
theorem B0:baseOK U0 n50R [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,8,24),(5,2,34)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0:LowN true n50R U0 11 :=
  Br (show Ag true n50R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],true) from mkMap (m:=0xca8753) n50B n50L (by decide +kernel))

def raw:Nat:=282864673570221736
def wit:Circuit:=⟨[⟨.and,[4,3]⟩,⟨.or,[6,5]⟩,⟨.not,[6]⟩,⟨.or,[0,5]⟩,⟨.or,[2,1]⟩,⟨.or,[1,0]⟩,⟨.and,[10,9]⟩,⟨.not,[10]⟩,⟨.and,[13,7]⟩,⟨.or,[12,3]⟩,⟨.and,[11,8]⟩,⟨.or,[16,14]⟩,⟨.and,[17,15]⟩],18⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,CJ legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):13 ≤ t:=by
  by_contra! hlt
  exact BG (T:=raw) (Tp:=U0) (V:=13) (p0:=40) (p1:=44) (p2:=45) (p3:=61)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_130461__k13

theorem PEqualNP.Outside.V_meta_130461__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (282864673570221736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (282864673570221736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130461__k13.upper, PEqualNP.Outside.V_meta_130461__k13.lower⟩
