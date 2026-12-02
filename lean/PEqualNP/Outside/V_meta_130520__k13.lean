import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130520__k13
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
theorem Bw {R} (a:Wire R) (xs) (k:Bool):mass xs ≤ mass (kept k a xs):=by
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
theorem Bb {R} {a b:Wire R} (op) (h:Constant a) (g:Constant b):Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem Bd {R u} (op) {a b:Wire R} {bank}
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
theorem CL {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
    (ha:AC u bank a) (hb:AC u bank b) :
    ∃ q next,Reach u roots q next ∧ AC u next (combine op a b) ∧
      (∀ v,AC u bank v → AC u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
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
theorem Bc {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:AC u bank a) (hb:AC u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ AC u bank x ∧ AC u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases AI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,AT hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,AT hu ha,hb,cost_inv a,rfl⟩
theorem CE {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:AC u bank a) (hb:AC u bank b) :
    ∃ q next,Reach u roots q next ∧ AC u next (comb d a b) ∧
      (∀ v,AC u bank v → AC u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=Bc hd ha hb
  rw [e,← cx,← cy]
  exact CL roots op hp hx hy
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
theorem Ac {u} {bank:List (Wire Row)} {a} (h:AC u bank a) :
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
    (h:Reach u (roots.map observe) p bank) (hit:AC u bank (observe T)) :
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
  ∀ p bank,Reach u (roots.map observe) p bank → AC u bank (observe T) → L ≤ p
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
theorem AF {u R T E K W'} (hB:baseOK T R E = true) (hI:LevelN u T K W')
    (h:W'.contains (R.map xN) = true):LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def AE {R S:Type} (rows:S → R) (a:Wire R):Wire S:=fun r=>a (rows r)
theorem Bj {R S:Type} (rows:S → R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (AE rows) = kept k (AE rows a) (ws.map (AE rows)):=by cases k <;> rfl
theorem Au {R S:Type} (rows:S → R) (d) (a b:Wire R) :
    AE rows (comb d a b) = comb d (AE rows a) (AE rows b):=by unfold comb; split_ifs <;> rfl
theorem Bs {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
    Run u (AE rows goal) s (ws.map (AE rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,Bj,Au] at ih ⊢; exact Run.two op hd ka kb ih
theorem BJ {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
    (nc:¬Constant (AE rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (AE rows)))
    (hl:∀ q bs,Reach u roots q bs → AC u bs (AE rows goal) → L ≤ q) :
    L + mass (ws.map (AE rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=BK nc (Bs rows h) roots hp hs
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
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=Bc (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>AM _ (hP v hv),?_,fun v hv=>AM _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f:Row → Row} {bank P} (hP:PS u f bank P) (i:Nat):AC u bank (RF f (P.getD i 0)):=by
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
theorem Bv {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (Wire Row)) :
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
theorem Br {R T d k vs fl} (h:Ag true R T (d,k,vs,fl)) :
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
def Wd:PackedIx:=WX 550 18446744073709551616 32 [0x2222aaaa222200002222aaaa20200000222200aa22aa0000222200aa20aa0000222200002222000000cc000000cc00000000ffffff0000000000fffff0f000000000ffffcccc00000000ffffcc0000000000ffffc0c000000000ffff330000000000ffff303000000000ffff000000000000ffccffcc00000000ff00ff0000000000fcfcf0f000000000fcfccccc00000000f3f3f0f000000000f0fff0f000000000f0fcf0fc00000000ccffcccc00000000cccccccc00000000aaaaaaaa00000000aaaa222200000000aaaa202000000000333300000000000022aa22aa0000000000ff00000000000000aa22aa000000000000cccc00000000000022aa,0xffff0000cc000000ffff000033000000ffff000000000000fffc0000fffc0000fff00000fff00000ffcc0000ffcc0000ffaa0000ffaa0000ff000000ff000000ff000000f0000000f3f00000f3f00000f0fc0000f0fc0000eeeeaaaaecec0000ddcc0000ddcc0000ccccffffcccc0000ccccffffc0c00000cccccc00cccc0000cccc0c0ccccc0000cccc00cccccc0000cccc0000cccc0000cccc0000c0c00000cc00ff00cc000000cc000000cc000000afaa0000afaa0000aaaaaaaaa0a00000aaaa00aaaaaa0000aaaa00aaa0aa0000aaaa0000aaaa00003333ffff303000003333000030300000330000003300000022aa00aa22aa000022aa000022aa,0xff000000ff000000fe00fe00fe00fe00fc00fc00fc00fc00fa00fa00fa00fa00f000f000f000f000ee00ee00ee00ee00ec00ec00ec00ec00cccccc00cccccc00cccccc00ccc0cc00cc0ccc00cc0ccc00cc00cc0ccc0ccc00cc00cc00ff00cc00cc00cc00cc00cc00ae00ae00ae00ae00aaaaaa00aaaaaa00aaaaaa00aaa0aa00aa22aa00aa22aa00aa22aa0000000000aa222200aa222200aa00ee00aa00ee00aa00aa00aa00aa00aa008800aa008800aa000000aa000000a200a200a200a200330000003300000032003200320032003000300030003000220022002200220000fffffffff0f00000ffff0000ff000000ffff0000f0f00000ffff0000cccc,0xccc0ccc0ccc0ccc0cae0cae0cae0cae0c8c0c8c0c8c0c8c0c4c0c4c0c4c0c4c0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0808080808080808030c030c030c030c0302030203020302030003000300030002a202a202a202a202220222022202220202030202020302020202020202020200ffffff00f0f0f000ffffff00cccccc00ffff0000ffff0000ffccff00f0c0f000ffcccc00ffcccc00ffcc0000ffcc0000ff33ff00f030f000ff00ff00ff00cc00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff0000000000ff00f000ff00f000ff00cc0fff0ccc00ff00cc00ff00cc00ff00cc00ff00c000ff0000ccffcccc,0x2f222f222f222f222e2e2e2e2e2e2e2e2a2a2a2a2a2a2a2a22f222f222f222f222ee22ee22ee22ee22aa22aa22aa22aa22aa22aa00aa22aa22aa22aa000022aa22aa22a222aa22a222aa222222aa222222aa222220aa202022aa000022aa000022222222aaaa2a2a22222222aaaa222222222222aaaa20202222222222aa22aa2222222222222222222222220000222211001100110011000f4c0f4c0f4c0f4c0f3c0f3c0f3c0f3c0f2e0f2e0f2e0f2e0f2a0f2a0f2a0f2a0f0f00000f0f00000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f080f080f080f080f020f020f020f020f000f000f000f000eee0eee0eee0eee0e0e0e0e0e0e0e0e,0x33ff000033ff000033cc33cc33cc33cc33a233a233a233a23333ffff3030f0f03333cccc3333cccc33333333ffff303033333333f0f03030333333333333303033333333333300003333333333003300333333333300300033333333303030303333333300003030333333003f3f3f0033333300333333003333303033333030333300003f3f0000333300003333000033303330333033303322332233223322332033203320332033003300ffff3300330033003300330032fa32fa32fa32fa323232323232323230fc30fc30fc30fc30f030f030f030f030c030c030c030c030ba30ba30ba30ba30b030b030b030b030323032303230323030303030303030,0x8f888f888f888f888a8a8a8a8a8a8a8a88f888f888f888f888cc88cc88cc88cc88aa88aa88aa88aa8888888888888888808080808080808077707770777077707744774477447744753075307530753074747474747474745f4c5f4c5f4c5f4c5d0c5d0c5d0c5d0c55665566556655665555dddd5050d0d05544554455445544550055005500550054fc54fc54fc54fc544454445444544450505050505050504f444f444f444f444c4c4c4c4c4c4c4c44f444f444f444f444cc44cc44cc44cc4444cccc4444cccc44444444444444443f2a3f2a3f2a3f2a3f0c3f0c3f0c3f0c3c3c3c3c3c3c3c3c33ff33ff30f030f033ff333330ff303033ff333330f03030,0xaaaaeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0a0aaaaaaaaaaaa2222aaaaaaaaaa008800aaaaaaaaa0a0a0a0aaaaaaaa88008800aaaaaaaa22002200aaaaaaaa000088aaaaaaaaaa000022aaaaaaaa22aaaaaa22aaaa8800aaaa8800aaaa22aaaaaa22aaaaaa2222aaaa2a2aaaaa2222aaaa2222aaaa2222aaaa2020aaaa2222a0a02020aaaa222200002222aaaa222200000000aaaa0022aaaa0022aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa22aa22aa22aa22aa00aa00aa00aa00a8fca8fca8fca8fca8a8a8a8a8a8a8a8a888a888a888a888a222a222a222a222a0eca0eca0eca0eca0a2a0a2a0a2a0a2a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0,0xccc0ccc0ccc0ccc0cc88cc88cc88cc88cc44cc44cc44cc44cc0ccc0ccc0ccc0ccc00cccccc00cccccc00cc0ccc00cc0ccc00cc00ffffcc00cc00cc00ff00cf00cc00cc00ff00cc00cc00cc00cc0ccc0ccc00cc00cc00cc00c8fac8fac8fac8fac8c8c8c8c8c8c8c8c0eac0eac0eac0eac0ccc0ccc0ccc0ccc0c8c0c8c0c8c0c8c0c4c0c4c0c4c0c4c0c0c0c0c0c0c0c0bcbcbcbcbcbcbcbcbbb0bbb0bbb0bbb0bbaabbaabbaabbaabb88bb88bb88bb88ba30ba30ba30ba30b3a0b3a0b3a0b3a0b0b0b0b0b0b0b0b0afaeafaeafaeafaeafaaafaaafaaafaaaeeeaeeeaeeeaeeeaeaeaeaeaeaeaeaeae0cae0cae0cae0caaeeaaeeaaeeaaeeaaaaffeeaaaaffee,0xccffccccc0f0c0c0ccffcc00ccffcc00ccff0000ccff0000ccfeccfeccfeccfeccfcccfcccfcccfccceecceecceecceeccccffffccccfcfcccccffffc0c0f0f0ccccffccccccffccccccffccccccfcccccccccccffffccccccccccccffffc0c0ccccccccffccffccccccccccf0f0c0c0ccccccccccffccccccccccccccccccccccccccccccccc0c0cccccccccccc0000cccccccccc00cc00ccccccccc0c0c0c0cccccccc00cc00cccccccccc0000cccccccccccc0000c0c0cccccc00cfcfcf00cccccc00cccccc00ccccc0c0ccccc0c0cccc3333cccc3c3ccccc00cccccc0ccccccc00cccccc00cccccc0000cfcf0000cccc0000cccc0c0ccccc0000cccc0000,0xf0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f080f080f080f080f050f050f050f050f030f030f030f030f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeececeee0eee0eee0eee0eecceecceecceecceeaaeeaaeeaaeeaaee22ee22ee22ee22ee0eee0eee0eee0eee00ee00ee00ee00ecececececececececa0eca0eca0eca0eaeaeaeaeaeaeaeaeac0eac0eac0eac0e0eee0eee0eee0eeddd0ddd0ddd0ddd0ddccddccddccddccd5c0d5c0d5c0d5c0d0d0d0d0d0d0d0d0cfcecfcecfcecfcecfcccfcccfcccfcccfc0cfc0cfc0cfc0cf8acf8acf8acf8accffccffccfcccfcccffccffc0f0c0f0ccffccfcccffccfcccffccccccffccccccffccccc0ffc0c0,0xfc54fc54fc54fc54fc30fc30fc30fc30fc0cfc0cfc0cfc0cfafafafafafafafafaf8faf8faf8faf8faf0faf0faf0faf0fac8fac8fac8fac8fa32fa32fa32fa32f8f8f8f8f8f8f8f8f888f888f888f888f4f4f4f4f4f4f4f4f444f444f444f444f3f3f0f0f3f3f0f0f3f0f3f0f3f0f3f0f3c0f3c0f3c0f3c0f3a2f3a2f3a2f3a2f2faf0f0f2faf0f0f222f222f222f222f0fff0fff0fcf0fcf0fff0fcf0fff0fcf0fff0f0f0fff0f0f0fcf0fcf0fcf0fcf0faf2faf0f0f0f0f0faf0faf0faf0faf0faf0f8f0faf0f8f0faf0f0f0faf0f0f0f0fffff0f0f0f0f0f0f0fcf0f0f0fcf0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0d0f0d0f0d0f0d0f0c4f0c4f0c4f0c4,0xff00ff22ff00ff22ff00ff00ffffff00ff00ff00fffff000ff00ff00ffccffccff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00f000f000ff00ff00cc00cc00ff00f000ff00f000ff00dd00ff00dd00ff00ccccff00ccccff00cc00ffffcc00ff00cc00ff00cf00ff00cc00ff00cc00ff00cc00ff00c000ff003300ff003300ff000000ff000f00ff000000ff000000fefefefefefefefefef0fef0fef0fef0feeefeeefeeefeeefeaefeaefeaefeaefcfefcfefcfefcfefcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcf4fcf4fcf4fcf4fcf0fcf0fcf0fcf0fcecfcecfcecfcecfcdcfcdcfcdcfcdcfcccfcccfcccfcccfca8fca8fca8fca8,0xffccccccffccccccffcc0000ffcc0000ffc8ffc8ffc8ffc8ffc4ffc4ffc4ffc4ffc0ffc0ffc0ffc0ffaeffaeffaeffaeffaaffaaffaaffaaffaaff22ff00ff00ffaaeeaaff00cc00ffaacc00ffaacc00ffa2ffa2ffa2ffa2ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff55cc44ffffccccff4cff4cff4cff4cff44ff44ff44ff44ff33ff33f030f030ff33ff00ff33ff00ff33f030ff33f030ff33cc00ff33cc00ff330000ff330000ff32ff32ff32ff32ff30ff30ff30ff30ff22ff22ff22ff22ff0fff00ff0fff00ff0cff0cff0cff0cff0aff0aff0aff0aff02ff02ff02ff02ff00fffff000f0f0ff00ffffcc00ccccff00ffccff00ffccff00ffaaff00ffaa,0xffff3333ffff3030ffff3333ff003300ffff3333f0f03030ffff333300000000ffff3300ffff3300ffff2222ffff22aaffff00ccffff0cccffff00ccffff00ccffff0000ffffff00ffff0000ffffccccffff0000ffff22aaffff0000ffff0000ffff0000ff550000ffff0000ff000f00ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff000033330000ffff000000ff0000ffff000000000000fffcfffcfffcfffcfffafffafffafffafff0fff0fff0fff0fff0f0f0fff0f0f0ffeeffeeffeeffeeffecffecffecffecffccffccffccffccffccffccfcccfcccffccffccf0c0f0c0ffccff00ffccff00ffccfcccffccfcccffccccccffcccfcc,0xffffffccffffffccffffff33ff00ff00ffffff00ffffff00ffffff00fffff000ffffff00ffffcc00ffffff00ff00ff00ffffff00ff00f000ffffff00f0f0f000ffffff00cccccc00ffffff0033333300fffffcfcfffffcfcfffffcfcf0f0f0f0fffff0f0fffff0f0fffff0f0fcfcf0f0fffff0f0f0f0f0f0ffffccfff0f0c0f0ffffccccffffccccffffccccffffcc00ffffccccffffc0c0ffffccccffccccccffffccccff00cf00ffffccccff00cc00ffffccccfcfcccccffffccccf0f0c0c0ffffccccccffccccffffcccc0000ccccffffcccc00000000ffffcc00ffffcc00ffffcc00ff00cc00ffffaaaaffffa0a0ffff33fff0f030f0ffff3333ffff3300,0xfffffffffff0f0f0ffffffffffccffccffffffffffccccccffffffffff00ff00ffffffffff00f000ffffffffff00cc00ffffffffff003300ffffffffff000000fffffffff0f0f0f0ffffffffccccccccffffffffccccc0c0ffffffffcccc0000ffffffffcc00ccccffffffffcc00cc00ffffffff33333300ffffffff33333030ffffffff33330000ffffffff33003300ffffffff0c0cccccffffffff00ff0000ffffffff00ccccccffffffff00cc00ccffffffff0000ff00ffffffff0000f0fcffffffff0000f0f0ffffffff0000ccccffffffff0000cc00ffffffff00003300ffffffff000022aaffffffff00002222ffffffff000000ccffffffff00000000,0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffcc00ffffffffffff3300ffffffffffff0000]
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
theorem n0cfg:Cf n0R n0T n0E n0t 0 3 5 n0X:=AD n0B n0tp (AB _ _) (by decide +kernel)
def n0w:Code:=K 23 0x7c9868 1024 409 [0x53d3043907318a08d96289a27564fe]
def n0d1:=F Wd 550 ((U 1024 51 [0x16253e2641cfe]).take 5)
def n0x1:=(B n0d1)
def n0d2:=F Wd 550 (Y n0w 566 1024 [0xa54dcc9bc8b])
def n0x2:=(B n0d2)
def n0d3:=F Wd 550 ((U 512 56 [0x58a60fe]).take 3)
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
  exact AF n0B q3 (by decide +kernel)
def n1T:=0x8e8e8e8e8e8e8e8e
def n1R:List Nat:=[0,1,2]
def n1E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n1B:Bp n1T n1R n1E:=by decide +kernel
def n1Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok:AA n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp:TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg:Cf n1R n1T n1E n1t 0 4 4 n1X:=AD n1B n1tp (AB _ _) (by decide +kernel)
def n1d3:=F Wd 550 ((U 512 56 [0x58a60fe]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L:Lo n1R n1T 4:=by
  have f3:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 2) rfl rfl
  have q3:L n1T 3 n1d3:=(f3 n1d3 (U 2 512 []) (by decide +kernel))
  exact AF n1B q3 (by decide +kernel)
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
theorem n2cfg:Cf n2R n2T n2E n2t 0 4 4 n2X:=AD n2B n2tp (AB _ _) (by decide +kernel)
def n2d2:=F Wd 550 ((U 512 56 [0x58a60fe]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L:Lo n2R n2T 3:=by
  have f2:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 1) rfl rfl
  have q2:L n2T 2 n2d2:=(f2 n2d2 (U 2 512 []) (by decide +kernel))
  exact AF n2B q2 (by decide +kernel)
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
theorem n3cfg:Cf n3R n3T n3E n3t 0 2 6 n3X:=AD n3B n3tp (AB _ _) (by decide +kernel)
def n3d1:=F Wd 550 ((U 1024 51 [0x1875f2261ec79]).take 5)
def n3x1:=(B n3d1)
def n3d2:=F Wd 550 ((U 1024 51 [0x187588fe899624c079]).take 7)
def n3x2:=(B n3d2)
def n3d3:=F Wd 550 ((U 512 56 [0x58a60fe]).take 3)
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
  exact AF n3B q3 (by decide +kernel)
def n4T:=0x1616161616161616
def n4R:List Nat:=[0,1,2]
def n4E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n4B:Bp n4T n4R n4E:=by decide +kernel
def n4Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok:AA n4R n4T n4Z :=
  zNil
def n4C:=(BC [])
def n4X:=cutIndex n4Z n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp:TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg:Cf n4R n4T n4E n4t 0 3 5 n4X:=AD n4B n4tp (AB _ _) (by decide +kernel)
def n4w:Code:=K 63 0x7694ad19b9327898 1024 409 [0x5895953d0e61cda2753089c798d98c5f2263fa285250d40ce0378d93308f200718a551398c31e177]
def n4d1:=F Wd 550 ((U 1024 51 [0x61d4f8990d3fa2630c9d]).take 8)
def n4x1:=(B n4d1)
def n4d2:=F Wd 550 (Y n4w 566 1024 [0x19877a75e0d133ae419eac1a46067dc7a7970b586f666587bd13d2e3bed0])
def n4x2:=(B n4d2)
def n4d3:=F Wd 550 (Y n4w 566 1024 [0x330e0308fcfbcf5d9f6a2dea237ab26fb9fbc031ea8f7a926f67d2e7d41ef578df7642c7aa7d2935449f4263bd486f538])
def n4x3:=(B n4d3)
def n4d4:=F Wd 550 (Y n4w 566 1024 [0x7eeadea8f7ab1])
def n4x4:=(B n4d4)
def n4d5:=F Wd 550 ((U 512 56 [0x58a60fe]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L:Lo n4R n4T 6:=by
  have f1:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 0) rfl rfl
  have q1:L n4T 1 n4d1:=(f1 n4d1 (U 2 512 []) (by decide +kernel))
  have e1:3 = n4d1.length:=by decide +kernel
  have f2:=S n4cfg (nx:=n4x1) q1 e1 rfl
  have q2:L n4T 2 n4d2:=(f2 n4d2 (U 16 128 [0xe82e8e00287ed]) (by decide +kernel))
  have e2:17 = n4d2.length:=by decide +kernel
  have f3:=S n4cfg (nx:=n4x2) q2 e2 rfl
  have q3:L n4T 3 n4d3:=(f3 n4d3 (U 128 73 [0x62c1441a93a704f881a28d8c3b16447014e8899724fdb1321a9311206484c101bf002cc82322d401241000c]) (by decide +kernel))
  have e3:25 = n4d3.length:=by decide +kernel
  have f4:=S n4cfg (nx:=n4x3) q3 e3 rfl
  have q4:L n4T 4 n4d4:=(f4 n4d4 (U 128 73 [0xc820b7672c4f9e0f8e8d0a27c8411f3ce90823f7eddc04bf81c3284f3c773830c101075c1ae008a05304]) (by decide +kernel))
  have e4:3 = n4d4.length:=by decide +kernel
  have f5:=S n4cfg (nx:=n4x4) q4 e4 rfl
  have q5:L n4T 5 n4d5:=(f5 n4d5 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact AF n4B q5 (by decide +kernel)
def n5T:=0x1e1e1e1e1e1e1e1e
def n5R:List Nat:=[0,1,2]
def n5E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n5B:Bp n5T n5R n5E:=by decide +kernel
def n5Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok:AA n5R n5T n5Z :=
  zNil
def n5C:=(BC [])
def n5X:=cutIndex n5Z n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg:Cf n5R n5T n5E n5t 0 4 4 n5X:=AD n5B n5tp (AB _ _) (by decide +kernel)
def n5w:Code:=K 13 0x1b18 1024 409 [0x1628d88f899303f959]
def n5d1:=F Wd 550 ((U 512 56 [0x2c559]).take 2)
def n5x1:=(B n5d1)
def n5d2:=F Wd 550 (Y n5w 566 1024 [0x70e23e5])
def n5x2:=(B n5d2)
def n5d3:=F Wd 550 ((U 512 56 [0x58a60fe]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 4:=by
  have f1:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 0) rfl rfl
  have q1:L n5T 1 n5d1:=(f1 n5d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n5d1.length:=by decide +kernel
  have f2:=S n5cfg (nx:=n5x1) q1 e1 rfl
  have q2:L n5T 2 n5d2:=(f2 n5d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = n5d2.length:=by decide +kernel
  have f3:=S n5cfg (nx:=n5x2) q2 e2 rfl
  have q3:L n5T 3 n5d3:=(f3 n5d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact AF n5B q3 (by decide +kernel)
def n6T:=0x36e036e036e036e
def n6R:List Nat:=[0,1,2,3]
def n6E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem n6B:Bp n6T n6R n6E:=by decide +kernel
def n6z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true),(0x9999,4,[0,3,2],false),(0xa5a5,6,[0,1,3],false)]
def n6z1:List SliceD:=[(0xc3c3,4,[0,3,1],false)]
def n6Z:List SliceD:=(n6z0 ++ n6z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok:AA n6R n6T n6Z :=
  (zAppend (show AA n6R n6T n6z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4271) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x563) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4622) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n4B n4L (by decide +kernel)) (zNil))))))))) (show AA n6R n6T n6z1 from zCons (mkMap (m:=0x4662) n5B n5L (by decide +kernel)) (zNil)))
def n6C:=(IC 32 (IC 16 (BC (JC 64 16 0x470510145651a145870608d9428506121668800408)) (BC (JC 128 16 0x4772c68ae915ca1398088a48c09081463244e5a489d23a92172c28809c20b1))) (IC 16 (BC (JC 128 16 0x6923348a82e9950dd21b96a2254c48ea8860a33941227444a51505132a13a205282e5098b0a3ba)) (BC (JC 128 8 0x654074c28c698115d2239407245051909120a2a2))))
def n6X:=cutIndex n6Z n6C
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[[]],[1,2,3,5,6,8,9],[0,4,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg:Cf n6R n6T n6E n6t 56 7 9 n6X:=AD n6B n6tp (AB _ _) (by decide +kernel)
def n6w:Code:=K 129 0x1df9310f6907794e4c7191ad939325e48 1024 409 [0x19b6d15a478ad214534755f565b989d873697c33d81579c58d9623f9a9380a94ed1f42ce836cbe2084b318ac23dc9219bb2807b4c2268a62b699855d57057151470d03287e1745a8a1b36a11516d3a43a2a]
def n6h:Code:=K 113 0x1e3fd44cd0f64943f69902bb27114 64 682 [0x408081593665844f3b1caf7056e87964e588c366289490c2eae78578da2c7188777d74cedaaca5f5380c1]
def n6j:Code:=K 159 0x6e9d5a6458e31fec9c44c5ea1931fd0d921e3154 512 455 [0x1c0101591cc6842410180b856271085c0c07d208c340b0400b2792008746e351a0cc5a2a160a43f9ecc853379acae3c4015120d833a20c0441e0e04e400031190bc399f0d8a03c16098944405c768f3b94066732e03cb6801a26]
def n6g:Nat × PackedIx:=PX 16 23 256 256 [0x9121663041197703011431131039029399221120443300]
def n6d2:=F Wd 550 ((U 1024 51 [0x1b957d1d8999b2b08c8995e2b059]).take 11)
def n6x2:=(B n6d2)
def n6d3_0:=F Wd 550 (Y n6w 566 1024 [0x133bb6c6bb18d3b658098b30b1d42cae712135db47c7798f9421afd305de37a90fd8c7b740daa530bb70545547ec63db3b35ac63ea4827b83cd0b1a16ed7696,0xa289717d118b9d7116b9d7114b8be8895c6b6aa8d715b1b1bc5a232d6ef1bca1339a03eae731c77987c5c5c561dd73afaa8745c58ea32bad04cfdd3c0a33c7b,0x49afac0ab1ab236c6ac9de2ca44973db4832e37f7e9b84ec357e527edd0370b68fdb3becf62aad9ca34972dae2b6728bd5c6f8ec1a8e9f384e6c5c5629173d0,0xad7f5])
def n6d3_1:=F Wd 550 ((U 1024 51 [0x1c566d7058a266edb961e2766d895f530]).take 13)
def n6d3:=(n6d3_0 ++ n6d3_1)
def n6x3:=(I 64 (B n6d3_0) (B n6d3_1))
def n6d4_0:=F Wd 550 (Y n6w 566 1024 [0x4fadd9f29087ca1f54dbcc2cd3f11031f2a087fda2ca303e5010ffa639a10980d02ca8e4ee39065da5b349ca1217395c232e75d8c22ae7b6b8f94443ebb18445,0x795443e5226a7ca4494f948829f3423fb4eb42d1654727640fd8d3db5c7ca3d9f2b98f9453a9f28a353ea3a3b2894f9450a9f342137a2ca8e4ee18da0ea3aec6,0x1f6a2301b0507b0349e8bf69d825a75fd4c341edc26fc48e66c8f94363e55ecdbcc75223b3])
def n6d4_1:=F Wd 550 (Y n6w 566 1024 [0x1a75f94c72c48e66d1cd08683db5c7fde763e78f66be639ee633d6ccc6d075d8c6bea3aedd9af90635951fde305de728525c6ff49b79a07d491e490980d59496,0x41b3ce9e1cd71745f28da0595c657174caeb68262ffa8dbfd8702b8d7d6ecc31301a571f29d8f95ba6575b195d9602672b8595c5ff49b56617c751af9bd9b7d,0x3cae205739371ca08bc7cf1c8a7cf330feb9ca3e5721317cc2f8ea1f171abe4d7c751f2bac6df6e3955963952d78f9556])
def n6d4_2:=F Wd 550 (Y n6w 566 1024 [0x817e9edd39b50d561c7d71d4a6de8e253ebb74fae221f5c2c7d73363635745b4abe17d48546be90f535f440dbd71afa86dde7875c422e7815c7cda763ebb0996,0x147caeb1f342393b869b0e3e555a1b395c4fae72b89e5ce57138b9cae26d73fa51f2a189a5cf3a63b08b4f6d71f5c52ab3637ae21d71a05f46de9065371d40d,0x4df1f3c2c7bc6af93f4e4751f2af66de78f94ec7cadde6ce57156b9ca40d4fc929fb07b01c0ae3e4deedb672b8a85ce5714cb9cdae2957395c51ae265f8e5555,0x79])
def n6d4_3:=F Wd 550 (Y n6w 566 1024 [0xe72b8d35cf6d7113118ae2ee72b8ce5cf3a78cd5ce57196b8be51b79ec2672b8c95cfe9e32173ce98f6d70b62f947cae3157395c622e3405715b17ca36f3c7b,0xe79d3c72ae72b8e35c5ff51b7fb1d4755ced9cae37d7395c6eae7f4f1b8b9fd28f9442ad9fd26cfce98f6d76ee72b8d85ce571aeb9cae3597395c6aae72b8d45,0xf37b36f2766de6886d26e1b6d581f291453e5224a6dfec7f4dc73423a8ea881f290c53e5214a7ca4254f948429f29025ec71d7947edae3a973d8ae6b672b8e75,0x7953163952963a8cb1ca8ab1ca78a8dbcc726c6c6d])
def n6d4_4:=F Wd 550 (Y n6w 566 1024 [0x3d7e5a75e569d785a75d969d745a75c569c494eb72986f58561cb5038ea06817edc78757561c0bee3b08b4f6cdc72abac72aa2c72a9ac72a82c72a72c72a6aae,0x126dfec37cedb3f3a4d9ff4aaca6de5887fd2a5a9b799b1b79a068c0fdff63afab0df248465d1bfba26f0a37da8d70a38ca06f540d8a81aa5f4ec02d3afeb4,0xaf95214d7ca8aa6be66c6be639e25058be50db1abe6f78be639a08ef17caa262f9487ae2ffa8867f4a3e510eb63794832e379481ae76296761bd715])
def n6d4_5:=F Wd 550 (Y n6w 566 1024 [0xb57fd3899b4465c232e8bf0a2fda8b70a374a05e93c2fb06b0bec02c2c1c484da05fb66d5f85ff617d8351d3fd83c39367fd2aaa9af9622])
def n6d4:=((n6d4_0 ++ (n6d4_1 ++ n6d4_2)) ++ (n6d4_3 ++ (n6d4_4 ++ n6d4_5)))
def n6x4:=(I 192 (I 64 (B n6d4_0) (I 64 (B n6d4_1) (B n6d4_2))) (I 64 (B n6d4_3) (I 64 (B n6d4_4) (B n6d4_5))))
def n6d5_0:=F Wd 550 (Y n6w 566 1024 [0x40d02c1e9fda7aed3ad0a639e24726e39a08f94767ca2069b23783fa54728871f2858f951cae863e5472b818f951cae303e5472b97696c6f2b8455c6f2b8445,0x9f2b858f95ccc619cae0262f947fd30d026c8dc8bc9c1fd07ae83ad4a69cab6b4e4da8e5202bc7cae3a54f95cec6575b1f2ba18f95ccc7cf031f2b8c1778ba26,0xf2b9ac7cae2e9f2bad8f95ccc0d9ca1e97395d04ce570b8b8be51ff68dc8be69c9b5c7caedd])
def n6d5_1:=F Wd 550 (Y n6w 566 1024 [0x2a395611ca21c7caeb63e5743336341e8de576362fc2f947d76ef3936a3a21c7d73b1f2bb74f95c2c7cae66cb6731cae1fd717ca36f30dc8be69df74e4dae06,0xf28871f2b9d8f95dba7cae16b6ce5714eb9d714ab8be51a6f46e45f34e4da8e55871f2b9ac7caedd3e57174f95c2c7caeb686ce5134b8be51a6c8de0fe9a72fb,0x1fe9a72fb5dbb8de571133fa5472887177395d84ce57190b89b23783fa69cbed70b672b8f78be51f2bb9b3fa0f5d34e4da8])
def n6d5_2:=F Wd 550 (Y n6w 566 1024 [0x41fd07ae9a726d581f291353e5222a7fda3722f9a726d10ec6f2b8ea5cfe951ca21cd6c5f31c9b47fda37951cab0e76ce571b8b9caab62f98e4da34d91bcaedd,0xb560fd83c00d8283d80e00d27a3722ffb4f3b46fae98683d1bcdb84d91bc1fd34e5f66e3955963962472a5ac72a3ac73368e6823e50d8f957b3e51d9f2a886d,0x1e520ab9ca40d71bfd8f3a4fb08b1e490e5ae44d91c75c8d02301364])
def n6d5_3:=F Wd 550 (Y n6w 566 1024 [0xa60340bf0bfe935f85f23a7caaaab17cabde2f9443395d6])
def n6d5:=((n6d5_0 ++ n6d5_1) ++ (n6d5_2 ++ n6d5_3))
def n6x5:=(I 128 (I 64 (B n6d5_0) (B n6d5_1)) (I 64 (B n6d5_2) (B n6d5_3)))
def n6d6:=F Wd 550 (Y n6w 566 1024 [0x2be56260340bf4fed3d74c72fb8e4da3e5581f2887672b9ad9cae76ce576ee72b8bb9cae16ce575b672ba1b395ccd9caecb672b81b395c619cae5de728f95c96])
def n6x6:=(B n6d6)
def n6d7:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 8:=by
  have f2:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 1) rfl rfl
  have q2:L n6T 2 n6d2:=(f2 n6d2 (U 64 85 [0x25]) (by decide +kernel))
  have e2:3 = n6d2.length:=by decide +kernel
  have f3:=S n6cfg (nx:=n6x2) q2 e2 rfl
  have q3:L n6T 3 n6d3:=(A (f3 n6d3_0 (U 64 85 [0xae5ea54a348beb9e391b6965bd2186e06a944b0eb14ba]) (by decide +kernel)) (f3 n6d3_1 (U 64 85 [0x95a]) (by decide +kernel)))
  have e3:67 = n6d3.length:=by decide +kernel
  have f4:=S n6cfg (nx:=n6x3) q3 e3 rfl
  have q4:L n6T 4 n6d4:=(A (A (f4 n6d4_0 (U 128 73 [0x420f103990468240001dfb910e4a067a1c3bd70983870000387b21c45a30083140e00031621013b6221c8400e1d020011e0062104470e38006120f0ed23bb560,0x31620003f88202800e1c07704083f70e2040582fa18f0a1c10a14fa2f4322038ae6bc132320b9870400041d9b9d8874082421000c881014c99c61f188]) (by decide +kernel)) (A (f4 n6d4_1 (U 128 73 [0x1406083d001380cda53e88a153c04d013024692002482a00000de077821325dba90e81b970e0a4a0b183462800008090c00279143870c6000004002827b04074,0x21e3da0e1c000021ec06015d0000a97d254001000040010a242f809161aa060404183041a9848c50484]) (by decide +kernel)) (f4 n6d4_2 (U 128 73 [0xa07bc26b1e000810248270002459ada241940a75e8722883060dca71112f4703162daf29c52ede6a2c19e4dd83070e156a6b81935b360c30f1c2414d003c19e,0x2803079c004919ebe61c543200002c060c00001ca0d000002800a002416b153c50102040823414c83]) (by decide +kernel)))) (A (f4 n6d4_3 (U 128 73 [0x6c17d04e915cc1093404103020c4800000381d420592068c923e200f03000480b24280830604005122c083ca80009420448b126c2820a00000060805dd35b201,0x68d00801400a062fa80]) (by decide +kernel)) (A (f4 n6d4_4 (U 128 73 [0x2347c4c1428244942957c03360410113c41010207683000c4830f080000c07b8703bc48e160008b0e24000020400313870031e3a0831c147701c080810204083,0x5a02005001920a00283afb26ba850c002740800286c60016800143055c00d79534c203e40c68b1234589346858a162468a122820003b808a34680f9]) (by decide +kernel)) (f4 n6d4_5 (U 128 73 [0x1a0a083051008a870e183800d303000a0830600190000e1832a0c8257a521a486350445f0a142c9341428e01882e7461aa230c025a3cc1400da40468aa2040cc,0x2844a142f54a0811a0b6c2854a97c85]) (by decide +kernel)))))
  have e4:342 = n6d4.length:=by decide +kernel
  have f5:=S n6cfg (nx:=n6x4) q4 e4 rfl
  have q5:L n6T 5 n6d5:=(A (A (f5 n6d5_0 (Y n6h 56 512 [0x530c267a13650ba46a11eb48f5c8d3b6eb1c6fe42bffc8378fa225e41a14a61fff2043f8873722cfe409db708d81ac0ee5956a8757e1c43a8731aeab51ae0d7a,0xc30c294ba539fafd29455a172cce539fafdf2f4edbc7eb7e704aee48d4811f44b934f529f49ce4a530a624a893252e97594926c9254eda560758c3d2986123c9,0x25f8c742e659da5b9e671bac27c5d9bb73c4cd625f57a394d2dd37da7d23cbe9826edd6093c1e550f67598f616cf525b76d9a6b784a9269ea61ff8613bc74a1,0x65aedc0f22cfe14a6121c7c8ab18e77ba4f739edf3dbe77771fc698a517ef675bcb14257927b9268a177b84eef6f9edf3b98614a4c57c276a18614a5d3050986,0x298529498a89ca38494ba6fac7afda4b536669b6e94a47ae11ea5292b49499249868ba5d294bc26d92c7b0bb92686126471a175d2e974a5ee7322cfda5c2ddb,0x18526e8df43ffe41bfc971f63acedfcf11a63e44e9a5b1eb87c8d1e6f2dcd9aaf20478bdd8c5ee13dd274c2987fffe14a616dba52eeeee92449f23c94a4891f6,0xa1a01b356811f481bc015a0064568000500ff20208e962881b6db6db29c4a8e51826eddddddddd30a5294fa4b92526b885795248f52de2798db2483794228c9,0x4852881621245dfe083252f415bb50f0204e1876dfc002b7ffc2880070c246029d014c8302b42800568127900e000d15047cb1db88dc10d01ffe03eaf15a039a,0x2db69a9a666d64506b861b76458817a0e49c80bd1124aff4a5e8192b61e6dfd293b18bbff5be7fab4022495ab5153291ab521568ad085919780919f801130ad,0xfbaa08dadbc62ebb6e9dbacecf3fc9fa291e505256e8a142df6fb17d3f45825d57e8a46a36eedbcee6d5bac0b1682c0b0287a7a6e6ab6a352f2724c49b9916,0x44565512b2105db3f20edb72552bfffea94abbbb74ba52eeeef2286524a289129a52ca3a48240aa1db7918f5b6e372480794ce0db6ec7a46a14ecefc62ea02,0x42aa4bb71218054d176c42a]) (by decide +kernel)) (f5 n6d5_1 (Y n6h 56 512 [0x1575190631c0d82a2db8c7e385a318bb10196555732c8125caeacd33ecb2cb2cc50cd26e0da28a4aa91061db8c8040aafb57da040aac035b962c182bd9203ebb,0x77b22f648c51b737b3d754debb122f058ec482c37ab1d9b1b94ad5ad5ffffff5adad5f1e145685a416b0f1e14568ff0b396d083c2880070c12a4c55b440a06,0x18b4b6d41718a7688b579462be9c5d89b62ddb68dde88b5052f616b274db6db72492491b6da5ef8ab9a71371dab991cb9deef564935359649bd79deae6debcae2,0x47133a644519a32d0e65ccb2c799f01424cd80812844f9a133202c498732a63524924924920ee8cb996559678369993a6db62d41cc285ad4162d8b068afe8b02,0x1f7c3ceec62edb79bd21ac39a93359acdfaaccdbeef9719ab16735a5ebbfa04b14da3c6b4e6acee79007d4346bf74ccd66bf4d6b1c66a164240408142c0593316,0xb314a727cbb349b576de2cb6366bb6f4b1af38aa74b21f8f4eb238d00fab1d6b0d9ac864b1bb386f755162fffff8f0d783620eeeddddddc3b86edced61f2037,0x26b875216a6dc6df8f2a8de248d86df8f1fffffe1a73960aaaa1542aaa94e85793aeb8e8c83176ed36efbb889d75d8c62811fa549c74d68beb2456f5162fd5a,0xa227acde57be1ef763175b43cf18b736f09b6ef81afeb22b61df36db50deb22ac66295ae95cdfbb4c5ee89db35dc5a4d13ad57bae8aedfe451a1d13b92420bb2,0x86c08001200c0f02033fb863c2880070c3da125840b1893fe06b925c1ad437c9f560804ed628a541133e290b93e67b4f782af89248ed9acb736f49bce6dbca,0x18950c801119dc5ea8a5c18b4261ccdd457c7671ac8ad60a3f08839b41d5c4a2072801e0938703c54a]) (by decide +kernel))) (A (f5 n6d5_2 (Y n6h 56 512 [0x158ec3cea1e0456f61b8f0a2001863fffffffdbb2a28a5139dddbbbbbb9a6bbb76ddf36fef899dd8c5db4ccdd101129817aa5a0d60087c20fabcb18d44235c3a,0x290f39842de38dbcbaf09bb1a9bfb9b5db824f789d734b535371b968ed6ef7b9b6e047945519a3f6fb1a9c8efa3b6fb5ca5f40922c66770b8daa4ff58a07586,0x5b3076278a9c20800334c30d8f0228f104007f876239129a015dbdb00062ad909457d1144a67e4cc57ec18facc609bb7944db806451f8d904e0f48eb20358a,0x580c301b0c097cdf8786154090001ee107003870c01512e9401e20550200019eb741c3b0c326965e1bd07d4fb8000096c039a595ad8af339e0c2c772d9cb4fe,0x64d49ff231335bfc814454755f95554d95d666b7f6c2c8a8dabd38293c69af74a7f5cd06b77734d7778e44ca020f0a20120001aeb9426307604c2f0e144001aa,0x5c6f1651371db12a2b5bcd56d58e96bb63dac8bfeaaac51a6bf835b9afe96aa97b11a3eb0caa69af788470d7347bac8bfea9ac137edb61bf8a3d64920935ff24,0xa32732c95759284c3aa8947e37d8095555ca2ea1ce5555555c9ba2ed7fa853955557fcd4a7d44265cb45a2aeb2ccfb8e7b272f7bd319bb2a9f4cd6e9bbe5b37,0xbbc34dce76168b15497c548ccca68dd4251df14e538b78c6a83e2ffb42c555ffff555f6b3ed65557fd9adf60ac026b563a2331e4e9b454648ba33665ce5cb9,0x1022c5f1e006e759b6d9d66d9ad5608aab040eaaad56d6b76e778e917ac451e8d362c54f5409861d35566e1e1e6eeef879efeb9ae049240324807c7803db1b8f6,0x3ee2dcf3035bb32a14bdb82f1a617b76e789dde638d5bcaaaabba15483aeac4b5c9c6336b8eee6d78c5ef701177458b41957555ef1e006e6bc4cddddf133bdea,0x5b0d85524cda5167c4a22c57c53299c646a6e695c1675449e339040466d162d0e5fff1e19659adffc073162aab9555f1e005659aecddbc223b58bb1556671bc5,0x3ecb2cffb2cb365994fccb2c9f6c6ccc6667ffd955f657dacab2abffffff0694f59e8e4bb0596556493fc7f8820ffffff9240d5a7f09247642b5082067a9b6db,0x6493fffe491bb6db6db6db7248ed85a21040cfd36db6d86c246ad6595]) (by decide +kernel)) (f5 n6d5_3 (G 398 n6g (Y n6j 56 512 [0x6fbb18b0f09b14a35111376e7161bcea14283568f2d1125dc72797d4e27eb13310c1b2bed8158c4d6cdfda314c662fc56c6318994a529c3ab3b5f6acd4444444,0xaac55888a531330e5caaa60f554da974ca4d7dd41aa992be37558aa6b664f88bf122b0718f4c9111527dfb4562bfbe6c2657e2549115838c24c91c623cf262b7,0x24a90e2ac3cf2aa987132957ce9ae5f719b8f54a0c4e94fa78fad0da3aac56ffe03630bbf7dc66a7af71fa94faa5778dca0444])) (by decide +kernel))))
  have e5:202 = n6d5.length:=by decide +kernel
  have f6:=S n6cfg (nx:=n6x5) q5 e5 rfl
  have q6:L n6T 6 n6d6:=(f6 n6d6 (Y n6h 56 512 [0x1ff1dc51bc830fe274479ff14e2844b9c993922724cfe3c88d7f8ea22de4087d11221ded94e284dbb8f5bb9366ee429bb92a6eedb578f1ddda33bbb52777777,0xc91555a12aab56555756ad5d7ca9192ff2c5e658c7782bc55819a3043c770ea33c62bf76eed2fc59815a2e41dd19631ca5da085e947f872d4c32dce3c7b14a,0xc924879a1d62ac0f91ee13db2480ed0fe1f47d8f51de9240748f10f9039690491603ebc8c3da7241f248abe548dd7aac37d17c7b0f23846dbd645354698d91ae,0x52523e4647492323a6ee949bced6eddcd6db77f7735cd3b9aaf0d8ee6b6dddfe4924ffff9244253fffffe49107440c8090b20a59248caa48d6a487d791c7bce4,0x7d7e7cf5f775febc9ffdfbe27feff1553f454b45793d26e9ed922aa6220c409412764d4b3b64554bc8c939266f55573caaaaab24756ad5d5011a649c9091b15a,0xb6dff36d031aa584ad947057c12f0574190a6db6db35b6d8f6c3a26c1f55b61e546d8761b7ffffe58bffffd2d1d654ca6bfffffc411055129651c8d94f292ff,0x16daca7776c4eef244146b9732da52417104cc16f06eebb9bb76ec3baea6fddc3a6770af04770d8777ffffffff4c4769692cef6db6db6db6ddb56dc6daf66db5e,0x108e98d061d5ab8ffffffff4d47798930e6ddfdb6eddbb76dabc78eeeb19dddb33bb93e77741d162aa962ccbf97d2ac60515bbb0a6edc91b6eec19bfbbbbaa777,0xb3ef4dc19d0fff50cbff03ce9fea0c378ffffff9833059b2fa08f9990612b7bfbeef7ee109458aaa683220ab0464d3d543b6550aab2059c478873e663cc39645,0xab8a555ffffff518322ab539caea7d56aeaad92136a5b4858d93766d4d9a26dfb6e36d5a9e2e4dc9992723c4db98d376c9536db6db066db6db5d4dfffffff8f,0x93a224fe9c731272471e4923028ae92336e5bcd9c66dfb92471aa22fce199b28a6db6cb9c92326cdb6db6db8db6dc8abf2491557fffd4f348aaaa7f94fd2bd2,0x50d38db6cfad5f9b6765eaa9b6db4a7e629d77a763d4e398f36db29c509bf6db36b6d8536d2936d77390e5493e437d2492454c668c13d6724cea2c9248c9a2d2,0xae632c618c722a45d11328e68f19bf38256f5e6e9e17fffff99631decfbd3d1f23dcf59c93226b59c71377cec5bca3116804ebbf83c170cbf95f24a6e4b89bb,0x4a713e2848890f36fd9f979c280deab9b7d5e67a017a823ecfe9f345924924f9159492469d3cc93c2f4fd2491c91c79e5288d406765f248b0927376]) (by decide +kernel))
  have e6:24 = n6d6.length:=by decide +kernel
  have f7:=S n6cfg (nx:=n6x6) q6 e6 rfl
  have q7:L n6T 7 n6d7:=(f7 n6d7 (U 128 73 [0x1ebb9d2603a9b1dfbc971a139713e645224654482fa443]) (by decide +kernel))
  exact AF n6B q7 (by decide +kernel)
def n7T:=0xaee0aee0aee0aee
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
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp:TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg:Cf n7R n7T n7E n7t 0 8 8 n7X:=AD n7B n7tp (AB _ _) (by decide +kernel)
def n7d3:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L:Lo n7R n7T 4:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3:L n7T 3 n7d3:=(f3 n7d3 (U 2 512 []) (by decide +kernel))
  exact AF n7B q3 (by decide +kernel)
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
theorem n8cfg:Cf n8R n8T n8E n8t 4 8 8 n8X:=AD n8B n8tp (AB _ _) (by decide +kernel)
def n8d4:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 5:=by
  have f4:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 3) rfl rfl
  have q4:L n8T 4 n8d4:=(f4 n8d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact AF n8B q4 (by decide +kernel)
def n9T:=0x8ee08ee08ee08ee
def n9R:List Nat:=[0,1,2,3]
def n9E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n9B:Bp n9T n9R n9E:=by decide +kernel
def n9z0:List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n9Z:List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:AA n9R n9T n9Z :=
  (show AA n9R n9T n9z0 from zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zNil))
def n9C:=(BC (JC 16 1 0x0))
def n9X:=cutIndex n9Z n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg:Cf n9R n9T n9E n9t 1 7 9 n9X:=AD n9B n9tp (AB _ _) (by decide +kernel)
def n9d4:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 5:=by
  have f4:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 3) rfl rfl
  have q4:L n9T 4 n9d4:=(f4 n9d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n9B q4 (by decide +kernel)
def n10T:=0x2de02de02de02de
def n10R:List Nat:=[0,1,2,3]
def n10E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n10B:Bp n10T n10R n10E:=by decide +kernel
def n10z0:List SliceD:=[(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n10Z:List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok:AA n10R n10T n10Z :=
  (show AA n10R n10T n10z0 from zCons (mkMap (m:=0x6341) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x463) n3B n3L (by decide +kernel)) (zNil)))))
def n10C:=(BC (JC 32 4 0xc2200))
def n10X:=cutIndex n10Z n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[[]],[1,2,3,4,6,7,9],[0,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp:TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg:Cf n10R n10T n10E n10t 4 7 9 n10X:=AD n10B n10tp (AB _ _) (by decide +kernel)
def n10d4:=F Wd 550 ((U 512 56 [0x19bb14c1fc79]).take 5)
def n10x4:=(B n10d4)
def n10d5:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L:Lo n10R n10T 6:=by
  have f4:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 3) rfl rfl
  have q4:L n10T 4 n10d4:=(f4 n10d4 (U 2 512 [0x0]) (by decide +kernel))
  have e4:1 = n10d4.length:=by decide +kernel
  have f5:=S n10cfg (nx:=n10x4) q4 e4 rfl
  have q5:L n10T 5 n10d5:=(f5 n10d5 (U 8 170 [0x6596db4524430c4042482]) (by decide +kernel))
  exact AF n10B q5 (by decide +kernel)
def n11T:=0x1aa01aa01aa01aa
def n11R:List Nat:=[0,1,2,3]
def n11E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n11B:Bp n11T n11R n11E:=by decide +kernel
def n11z0:List SliceD:=[(0x3333,4,[0,2,3],false)]
def n11Z:List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:AA n11R n11T n11Z :=
  (show AA n11R n11T n11z0 from zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zNil))
def n11C:=(BC (JC 16 5 0x4714412312110))
def n11X:=cutIndex n11Z n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 5 5 11 n11X:=AD n11B n11tp (AB _ _) (by decide +kernel)
def n11d4:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 5:=by
  have f4:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 3) rfl rfl
  have q4:L n11T 4 n11d4:=(f4 n11d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact AF n11B q4 (by decide +kernel)
def n12T:=0x1e001e001e001e
def n12R:List Nat:=[0,1,2,3]
def n12E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n12B:Bp n12T n12R n12E:=by decide +kernel
def n12z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n12Z:List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok:AA n12R n12T n12Z :=
  (show AA n12R n12T n12z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zNil))
def n12C:=(BC (JC 16 5 0x4614514214110))
def n12X:=cutIndex n12Z n12C
def n12t:Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp:TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg:Cf n12R n12T n12E n12t 5 4 12 n12X:=AD n12B n12tp (AB _ _) (by decide +kernel)
def n12d4:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L:Lo n12R n12T 5:=by
  have f4:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 3) rfl rfl
  have q4:L n12T 4 n12d4:=(f4 n12d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact AF n12B q4 (by decide +kernel)
def n13T:=0x256025602560256
def n13R:List Nat:=[0,1,2,3]
def n13E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n13B:Bp n13T n13R n13E:=by decide +kernel
def n13z0:List SliceD:=[(0x3333,4,[0,3,2],false)]
def n13Z:List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok:AA n13R n13T n13Z :=
  (show AA n13R n13T n13z0 from zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zNil))
def n13C:=(BC (JC 16 3 0x231211))
def n13X:=cutIndex n13Z n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 3 5 11 n13X:=AD n13B n13tp (AB _ _) (by decide +kernel)
def n13d4:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 5:=by
  have f4:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 3) rfl rfl
  have q4:L n13T 4 n13d4:=(f4 n13d4 (U 4 256 [0x2aa4]) (by decide +kernel))
  exact AF n13B q4 (by decide +kernel)
def n14T:=0x25e025e025e025e
def n14R:List Nat:=[0,1,2,3]
def n14E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n14B:Bp n14T n14R n14E:=by decide +kernel
def n14z0:List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true),(0x9999,4,[0,2,3],false),(0xcc33,4,[0,2,1],false)]
def n14Z:List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok:AA n14R n14T n14Z :=
  (show AA n14R n14T n14z0 from zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x247) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n3B n3L (by decide +kernel)) (zNil))))))
def n14C:=(BC (JC 64 6 0x80851418008))
def n14X:=cutIndex n14Z n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp:TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg:Cf n14R n14T n14E n14t 6 6 10 n14X:=AD n14B n14tp (AB _ _) (by decide +kernel)
def n14w:Code:=K 21 0x1ce498 1024 409 [0x1623fa3689d7c176261e5874c19b]
def n14d3:=F Wd 550 ((U 1024 51 [0x19b61cfe1e62661d623f85d]).take 9)
def n14x3:=(B n14d3)
def n14d4:=F Wd 550 (Y n14w 566 1024 [0x137695e9c9d31])
def n14x4:=(B n14d4)
def n14d5:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L:Lo n14R n14T 6:=by
  have f3:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 2) rfl rfl
  have q3:L n14T 3 n14d3:=(f3 n14d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n14d3.length:=by decide +kernel
  have f4:=S n14cfg (nx:=n14x3) q3 e3 rfl
  have q4:L n14T 4 n14d4:=(f4 n14d4 (U 8 170 [0x68211c7]) (by decide +kernel))
  have e4:3 = n14d4.length:=by decide +kernel
  have f5:=S n14cfg (nx:=n14x4) q4 e4 rfl
  have q5:L n14T 5 n14d5:=(f5 n14d5 (U 16 128 [0x30305511011810333306702211]) (by decide +kernel))
  exact AF n14B q5 (by decide +kernel)
def n15T:=0x35e035e035e035e
def n15R:List Nat:=[0,1,2,3]
def n15E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n15B:Bp n15T n15R n15E:=by decide +kernel
def n15z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xff,4,[2,1,0],true),(0x9999,6,[0,2,3],false),(0xa5a5,4,[1,3,0],false),(0xcc33,4,[0,2,1],false)]
def n15Z:List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok:AA n15R n15T n15Z :=
  (show AA n15R n15T n15z0 from zCons (mkMap (m:=0x6420) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x247) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n3B n3L (by decide +kernel)) (zNil))))))))
def n15C:=(IC 16 (BC (JC 64 16 0x22251506a2105851a2238486141c488306280102344851)) (BC (JC 64 9 0x189122220517141a5051724541c884945a4859)))
def n15X:=cutIndex n15Z n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[],[0,2]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp:TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg:Cf n15R n15T n15E n15t 25 7 9 n15X:=AD n15B n15tp (AB _ _) (by decide +kernel)
def n15w:Code:=K 45 0x1e2f261f21a8 1024 409 [0x2266e59b589ca7157c2b4ac1ee2a3f85d1704b8da2761dc98a62872d30]
def n15d3:=F Wd 550 (Y n15w 566 1024 [0xe3afc743eeab3d0d887ef7a1e])
def n15x3:=(B n15d3)
def n15d4:=F Wd 550 (Y n15w 566 1024 [0xbb57f1a6109724bb55b1e9e5d03ee8133eee8d3ed591d03f7ba05ef6ab35433aa6e])
def n15x4:=(B n15d4)
def n15d5:=F Wd 550 (Y n15w 566 1024 [0xb55b1d1aa3b340fba2e])
def n15x5:=(B n15d5)
def n15d6:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L:Lo n15R n15T 7:=by
  have f3:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 2) rfl rfl
  have q3:L n15T 3 n15d3:=(f3 n15d3 (U 32 102 [0x7027013a89]) (by decide +kernel))
  have e3:6 = n15d3.length:=by decide +kernel
  have f4:=S n15cfg (nx:=n15x3) q3 e3 rfl
  have q4:L n15T 4 n15d4:=(f4 n15d4 (U 64 85 [0xd05c42200001e40048008259069054d4107907507c619f84274d34009d45214369c5826c26463010503c100d34d3413c13c05d75d83d7]) (by decide +kernel))
  have e4:15 = n15d4.length:=by decide +kernel
  have f5:=S n15cfg (nx:=n15x4) q4 e4 rfl
  have q5:L n15T 5 n15d5:=(f5 n15d5 (U 64 85 [0x3145d45886770142c4809022440208220220209ac8b10a0cd08834a34572114410b20a202083cc410410208504504514514164f6da0450c50430c10c30c30c3,0x107a540208298208808241b3678d0b8d28d08d082082082142142082806c08082982c6f121]) (by decide +kernel))
  have e5:5 = n15d5.length:=by decide +kernel
  have f6:=S n15cfg (nx:=n15x5) q5 e5 rfl
  have q6:L n15T 6 n15d6:=(f6 n15d6 (U 64 85 [0x1427021487c509e21d6c21590e28050836822031c3]) (by decide +kernel))
  exact AF n15B q6 (by decide +kernel)
def n16T:=0x23e023e023e023e
def n16R:List Nat:=[0,1,2,3]
def n16E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n16B:Bp n16T n16R n16E:=by decide +kernel
def n16z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,0,1],true),(0xaa55,6,[0,1,2],false)]
def n16Z:List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok:AA n16R n16T n16Z :=
  (show AA n16R n16T n16z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4271) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x274) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n4B n4L (by decide +kernel)) (zNil)))))))
def n16C:=(BC (JC 64 6 0x81169008610))
def n16X:=cutIndex n16Z n16C
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[1,2,3,4,5,9],[0,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp:TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg:Cf n16R n16T n16E n16t 6 6 10 n16X:=AD n16B n16tp (AB _ _) (by decide +kernel)
def n16d5:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L:Lo n16R n16T 6:=by
  have f5:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 4) rfl rfl
  have q5:L n16T 5 n16d5:=(f5 n16d5 (U 8 170 [0xa69a282204922d2443490]) (by decide +kernel))
  exact AF n16B q5 (by decide +kernel)
def n17T:=0x13e013e013e013e
def n17R:List Nat:=[0,1,2,3]
def n17E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n17B:Bp n17T n17R n17E:=by decide +kernel
def n17z0:List SliceD:=[(0x5555,6,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff,4,[2,0,1],true)]
def n17Z:List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:AA n17R n17T n17Z :=
  (show AA n17R n17T n17z0 from zCons (mkMap (m:=0x6420) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x274) n0B n0L (by decide +kernel)) (zNil)))))
def n17C:=(BC (JC 32 7 0x228504242106208))
def n17X:=cutIndex n17Z n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[1,2,3,4,5,8],[0,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 7 6 10 n17X:=AD n17B n17tp (AB _ _) (by decide +kernel)
def n17d6:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 7:=by
  have f6:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 5) rfl rfl
  have q6:L n17T 6 n17d6:=(f6 n17d6 (U 8 170 [0x47242a2204da2db6436d8]) (by decide +kernel))
  exact AF n17B q6 (by decide +kernel)
def n18T:=0x1ee01ee01ee01ee
def n18R:List Nat:=[0,1,2,3]
def n18E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n18B:Bp n18T n18R n18E:=by decide +kernel
def n18z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n18Z:List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok:AA n18R n18T n18Z :=
  (show AA n18R n18T n18z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n18C:=(BC (JC 16 5 0x4714412312110))
def n18X:=cutIndex n18Z n18C
def n18t:Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp:TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg:Cf n18R n18T n18E n18t 5 7 9 n18X:=AD n18B n18tp (AB _ _) (by decide +kernel)
def n18d4:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L:Lo n18R n18T 5:=by
  have f4:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 3) rfl rfl
  have q4:L n18T 4 n18d4:=(f4 n18d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact AF n18B q4 (by decide +kernel)
def n19T:=0x3e003e003e003e
def n19R:List Nat:=[0,1,2,3]
def n19E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n19B:Bp n19T n19R n19E:=by decide +kernel
def n19z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n19Z:List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok:AA n19R n19T n19Z :=
  (show AA n19R n19T n19z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zNil))
def n19C:=(BC (JC 16 5 0x4614514214110))
def n19X:=cutIndex n19Z n19C
def n19t:Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp:TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg:Cf n19R n19T n19E n19t 5 5 11 n19X:=AD n19B n19tp (AB _ _) (by decide +kernel)
def n19d4:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L:Lo n19R n19T 5:=by
  have f4:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 3) rfl rfl
  have q4:L n19T 4 n19d4:=(f4 n19d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact AF n19B q4 (by decide +kernel)
def n20T:=0xf36fe000f36fe
def n20R:List Nat:=[0,1,2,3,4]
def n20E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,3,11),(4,0,16)]
theorem n20B:Bp n20T n20R n20E:=by decide +kernel
def n20z0:List SliceD:=[(0x55555555,8,[1,2,3,4],false),(0xf0f0f0f,6,[0,4,1,3],true),(0xaa55aa55,7,[1,2,0,4],false),(0xcc33cc33,7,[0,2,4,1],false)]
def n20Z:List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok:AA n20R n20T n20Z :=
  (show AA n20R n20T n20z0 from zCons (mkMap (m:=0x86420) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x49063) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x86426) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x68482) n17B n17L (by decide +kernel)) (zNil)))))
def n20C:=(IC 16 (BC (JC 32 16 0x670b2851c28a1630b007082140091048430620b08408)) (BC (JC 16 4 0x6b16a1691681)))
def n20X:=cutIndex n20Z n20C
def n20t:Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[1,2,3,4,5,6,7,9,10,12,13,16,17,18,19],[0,8,11,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp:TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg:Cf n20R n20T n20E n20t 20 15 17 n20X:=AD n20B n20tp (AB _ _) (by decide +kernel)
def n20d8:=F Wd 550 ((U 512 56 [0x1d4cdd8a60fe]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L:Lo n20R n20T 9:=by
  have f8:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 7) rfl rfl
  have q8:L n20T 8 n20d8:=(f8 n20d8 (U 32 102 [0x2728c1e0701a0601631884a4a507018a00842108484084010842008421]) (by decide +kernel))
  exact AF n20B q8 (by decide +kernel)
def n21T:=0x1a001a001a001a
def n21R:List Nat:=[0,1,2,3]
def n21E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n21B:Bp n21T n21R n21E:=by decide +kernel
def n21z0:List SliceD:=[(0x3333,4,[0,2,3],false)]
def n21Z:List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok:AA n21R n21T n21Z :=
  (show AA n21R n21T n21z0 from zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zNil))
def n21C:=(BC (JC 16 5 0x4614514214110))
def n21X:=cutIndex n21Z n21C
def n21t:Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp:TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg:Cf n21R n21T n21E n21t 5 3 13 n21X:=AD n21B n21tp (AB _ _) (by decide +kernel)
def n21d4:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L:Lo n21R n21T 5:=by
  have f4:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 3) rfl rfl
  have q4:L n21T 4 n21d4:=(f4 n21d4 (U 8 170 [0x23000440]) (by decide +kernel))
  exact AF n21B q4 (by decide +kernel)
def n22T:=0x2e002e002e002e
def n22R:List Nat:=[0,1,2,3]
def n22E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n22B:Bp n22T n22R n22E:=by decide +kernel
def n22Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok:AA n22R n22T n22Z :=
  zNil
def n22C:=(BC [])
def n22X:=cutIndex n22Z n22C
def n22t:Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp:TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg:Cf n22R n22T n22E n22t 0 4 12 n22X:=AD n22B n22tp (AB _ _) (by decide +kernel)
def n22d3:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L:Lo n22R n22T 4:=by
  have f3:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 2) rfl rfl
  have q3:L n22T 3 n22d3:=(f3 n22d3 (U 2 512 []) (by decide +kernel))
  exact AF n22B q3 (by decide +kernel)
def n23T:=0x3ee000003ee
def n23R:List Nat:=[0,1,2,3,4]
def n23E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8),(4,1,17)]
theorem n23B:Bp n23T n23R n23E:=by decide +kernel
def n23z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,3,2,4],false),(0x3333,3,[0,3,2],false)]
def n23Z:List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok:AA n23R n23T n23Z :=
  (show AA n23R n23T n23z0 from zCons (mkMap (m:=0x86420) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x84602) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n2B n2L (by decide +kernel)) (zNil))))
def n23C:=(BC (JC 32 5 0x8e1440c008))
def n23X:=cutIndex n23Z n23C
def n23t:Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp:TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg:Cf n23R n23T n23E n23t 5 8 24 n23X:=AD n23B n23tp (AB _ _) (by decide +kernel)
def n23d5:=F Wd 550 ((U 512 56 [0x1d4cdd8a60fe]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L:Lo n23R n23T 6:=by
  have f5:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 4) rfl rfl
  have q5:L n23T 5 n23d5:=(f5 n23d5 (U 8 170 [0x4928c2012240]) (by decide +kernel))
  exact AF n23B q5 (by decide +kernel)
def n24T:=0x2ae02ae02ae02ae
def n24R:List Nat:=[0,1,2,3]
def n24E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n24B:Bp n24T n24R n24E:=by decide +kernel
def n24z0:List SliceD:=[(0xf0f,3,[0,1,3],false)]
def n24Z:List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok:AA n24R n24T n24Z :=
  (show AA n24R n24T n24z0 from zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zNil))
def n24C:=(BC (JC 16 1 0x0))
def n24X:=cutIndex n24Z n24C
def n24t:Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[1,2,3,5,7,9],[0,4,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp:TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg:Cf n24R n24T n24E n24t 1 6 10 n24X:=AD n24B n24tp (AB _ _) (by decide +kernel)
def n24d4:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L:Lo n24R n24T 5:=by
  have f4:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 3) rfl rfl
  have q4:L n24T 4 n24d4:=(f4 n24d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n24B q4 (by decide +kernel)
def n25T:=0x2ce02ce02ce02ce
def n25R:List Nat:=[0,1,2,3]
def n25E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n25B:Bp n25T n25R n25E:=by decide +kernel
def n25z0:List SliceD:=[(0xaaaa,3,[2,1,3],false)]
def n25Z:List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok:AA n25R n25T n25Z :=
  (show AA n25R n25T n25z0 from zCons (mkMap (m:=0x6341) n2B n2L (by decide +kernel)) (zNil))
def n25C:=(BC (JC 16 1 0x0))
def n25X:=cutIndex n25Z n25C
def n25t:Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp:TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg:Cf n25R n25T n25E n25t 1 6 10 n25X:=AD n25B n25tp (AB _ _) (by decide +kernel)
def n25d3:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L:Lo n25R n25T 4:=by
  have f3:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 2) rfl rfl
  have q3:L n25T 3 n25d3:=(f3 n25d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n25B q3 (by decide +kernel)
def n26T:=0x3ae03ae03ae03ae
def n26R:List Nat:=[0,1,2,3]
def n26E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n26B:Bp n26T n26R n26E:=by decide +kernel
def n26z0:List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,3,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xaa55,4,[0,1,2],false)]
def n26Z:List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok:AA n26R n26T n26Z :=
  (show AA n26R n26T n26z0 from zCons (mkMap (m:=0x4620) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n3B n3L (by decide +kernel)) (zNil)))))
def n26C:=(BC (JC 32 5 0x18810c500))
def n26X:=cutIndex n26Z n26C
def n26t:Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp:TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg:Cf n26R n26T n26E n26t 5 7 9 n26X:=AD n26B n26tp (AB _ _) (by decide +kernel)
def n26w:Code:=K 19 0x7c8a4 1024 409 [0x715b92a486588fe89a3666d30]
def n26d3:=F Wd 550 ((U 512 56 [0xcdcc1fc86]).take 4)
def n26x3:=(B n26d3)
def n26d4:=F Wd 550 (Y n26w 566 1024 [0x5f327f32cccb7])
def n26x4:=(B n26d4)
def n26d5:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L:Lo n26R n26T 6:=by
  have f3:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 2) rfl rfl
  have q3:L n26T 3 n26d3:=(f3 n26d3 (U 2 512 []) (by decide +kernel))
  have e3:1 = n26d3.length:=by decide +kernel
  have f4:=S n26cfg (nx:=n26x3) q3 e3 rfl
  have q4:L n26T 4 n26d4:=(f4 n26d4 (U 8 170 [0x12ac4]) (by decide +kernel))
  have e4:3 = n26d4.length:=by decide +kernel
  have f5:=S n26cfg (nx:=n26x4) q4 e4 rfl
  have q5:L n26T 5 n26d5:=(f5 n26d5 (U 8 170 [0x6dba716cb6401c0000201]) (by decide +kernel))
  exact AF n26B q5 (by decide +kernel)
def n27T:=0x11a011a011a011a
def n27R:List Nat:=[0,1,2,3]
def n27E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
theorem n27B:Bp n27T n27R n27E:=by decide +kernel
def n27z0:List SliceD:=[(0x5555,4,[2,3,1],false),(0x3333,6,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff,4,[0,1,2],false)]
def n27Z:List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok:AA n27R n27T n27Z :=
  (show AA n27R n27T n27z0 from zCons (mkMap (m:=0x4260) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x642) n0B n0L (by decide +kernel)) (zNil)))))
def n27C:=(BC (JC 32 7 0x22a505242946200))
def n27X:=cutIndex n27Z n27C
def n27t:Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[1,3,4,8],[0,2,5,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp:TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg:Cf n27R n27T n27E n27t 7 4 12 n27X:=AD n27B n27tp (AB _ _) (by decide +kernel)
def n27d6:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L:Lo n27R n27T 7:=by
  have f6:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 5) rfl rfl
  have q6:L n27T 6 n27d6:=(f6 n27d6 (U 8 170 [0x11c5368b650a0881b0d8]) (by decide +kernel))
  exact AF n27B q6 (by decide +kernel)
def n28T:=0x22e022e022e022e
def n28R:List Nat:=[0,1,2,3]
def n28E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n28B:Bp n28T n28R n28E:=by decide +kernel
def n28z0:List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false),(0xaa55,4,[0,1,2],false)]
def n28Z:List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok:AA n28R n28T n28Z :=
  (show AA n28R n28T n28z0 from zCons (mkMap (m:=0x4271) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x642) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n3B n3L (by decide +kernel)) (zNil)))))
def n28C:=(BC (JC 32 4 0xc4100))
def n28X:=cutIndex n28Z n28C
def n28t:Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp:TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg:Cf n28R n28T n28E n28t 4 5 11 n28X:=AD n28B n28tp (AB _ _) (by decide +kernel)
def n28w:Code:=K 23 0x7391c4 1024 409 [0x5899b14e368a5c94c187176263f88f]
def n28d2:=F Wd 550 ((U 512 56 [0x5891e5d]).take 3)
def n28x2:=(B n28d2)
def n28d3:=F Wd 550 (Y n28w 566 1024 [0x5f70b98c9f1d])
def n28x3:=(B n28d3)
def n28d4:=F Wd 550 (Y n28w 566 1024 [0x12babee627c84f99d])
def n28x4:=(B n28d4)
def n28d5:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L:Lo n28R n28T 6:=by
  have f2:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 1) rfl rfl
  have q2:L n28T 2 n28d2:=(f2 n28d2 (U 2 512 []) (by decide +kernel))
  have e2:1 = n28d2.length:=by decide +kernel
  have f3:=S n28cfg (nx:=n28x2) q2 e2 rfl
  have q3:L n28T 3 n28d3:=(f3 n28d3 (U 8 170 [0x24]) (by decide +kernel))
  have e3:3 = n28d3.length:=by decide +kernel
  have f4:=S n28cfg (nx:=n28x3) q3 e3 rfl
  have q4:L n28T 4 n28d4:=(f4 n28d4 (U 16 128 [0x1526497600430]) (by decide +kernel))
  have e4:4 = n28d4.length:=by decide +kernel
  have f5:=S n28cfg (nx:=n28x4) q4 e4 rfl
  have q5:L n28T 5 n28d5:=(f5 n28d5 (U 16 128 [0x217124a2186120021001050000]) (by decide +kernel))
  exact AF n28B q5 (by decide +kernel)
def n29T:=0x12e012e012e012e
def n29R:List Nat:=[0,1,2,3]
def n29E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n29B:Bp n29T n29R n29E:=by decide +kernel
def n29z0:List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff,3,[0,1,2],false),(0x9999,4,[0,3,2],false),(0xa5a5,6,[0,1,3],false),(0xc3c3,4,[0,3,1],false)]
def n29Z:List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok:AA n29R n29T n29Z :=
  (show AA n29R n29T n29z0 from zCons (mkMap (m:=0x4620) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x642) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4622) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n3B n3L (by decide +kernel)) (zNil))))))))
def n29C:=(IC 16 (BC (JC 64 16 0x22450b141051c942058d16a23a50712144869810c18200)) (BC (JC 64 5 0x118145050e941a68)))
def n29X:=cutIndex n29Z n29C
def n29t:Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[[]],[1,2,3,5,8],[0,4,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp:TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg:Cf n29R n29T n29E n29t 21 5 11 n29X:=AD n29B n29tp (AB _ _) (by decide +kernel)
def n29w:Code:=K 73 0x1ed42ec8f1327e4c158 1024 409 [0x15961c828d9cb89d9b58a285c90b3408772480175c76e58b57d5252d472b4ac2a48d2185a8a5c5899303f88f33e2a]
def n29d2:=F Wd 550 ((U 512 56 [0x7171759]).take 3)
def n29x2:=(B n29d2)
def n29d3:=F Wd 550 (Y n29w 566 1024 [0x14b53b3c3e9afa14efc14ef814c8fc496de13bff93bef925ef827f06533fdc9afd74d7cf6207b0f2e])
def n29x3:=(B n29d3)
def n29d4:=F Wd 550 (Y n29w 566 1024 [0x16385c0c59cf66f2cf0f2ec1e5d030eec5984ec8994efc413b23f27643e49b22f27bd3a5d98277e1e4c0673b237277e1dac83bb30ae9df9e29d90e29df877642e,0x2cefa4818828bbe777d0c4cf7a7677ce97bf29])
def n29x4:=(B n29d4)
def n29d5:=F Wd 550 (Y n29w 566 1024 [0x177e248181459cf7bcbbf213b2104ec8bc9d98276457])
def n29x5:=(B n29d5)
def n29d6:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L:Lo n29R n29T 7:=by
  have f2:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 1) rfl rfl
  have q2:L n29T 2 n29d2:=(f2 n29d2 (U 2 512 []) (by decide +kernel))
  have e2:1 = n29d2.length:=by decide +kernel
  have f3:=S n29cfg (nx:=n29x2) q2 e2 rfl
  have q3:L n29T 3 n29d3:=(f3 n29d3 (U 32 102 [0x3545507]) (by decide +kernel))
  have e3:16 = n29d3.length:=by decide +kernel
  have f4:=S n29cfg (nx:=n29x3) q3 e3 rfl
  have q4:L n29T 4 n29d4:=(f4 n29d4 (U 64 85 [0x231d890001789d0641da1dc09c1df88100278708200279b05e90c28332328302132058516175c00f6ce2cd34d35b56164330c60c06010c60c1cb040557001585,0x1059207]) (by decide +kernel))
  have e4:34 = n29d4.length:=by decide +kernel
  have f5:=S n29cfg (nx:=n29x4) q4 e4 rfl
  have q5:L n29T 5 n29d5:=(f5 n29d5 (U 64 85 [0x9420840910810a90800828820420810420840ab0810800a70993e03c104104104184104000000000000000100008408209a30c50265b082102042a02002442,0x41d81c0001211112316c042082002000440cc25ed084bc30c1c430c30c104900602104d04d095b020c91840701c1000940cc01c0180140140000000080082,0x6c7d477d6d321d81870410760411c10410410000041020821021240ed062b84bd20110134c4460d4105d79c0ed12a11ab82082042041c6602c]) (by decide +kernel))
  have e5:10 = n29d5.length:=by decide +kernel
  have f6:=S n29cfg (nx:=n29x5) q5 e5 rfl
  have q6:L n29T 6 n29d6:=(f6 n29d6 (U 32 102 [0x2a4e92e1e0481d0700d80808003607b20]) (by decide +kernel))
  exact AF n29B q6 (by decide +kernel)
def n30T:=0xa22ee000a22ee
def n30R:List Nat:=[0,1,2,3,4]
def n30E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,17,21),(3,2,10),(4,2,18)]
theorem n30B:Bp n30T n30R n30E:=by decide +kernel
def n30z0:List SliceD:=[(0xaaaaaaaa,4,[3,1,2,4],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xf0f,3,[0,1,3],false),(0xc3c3c3c3,6,[0,1,3,4],false),(0xf0f0,3,[0,1,3],false)]
def n30Z:List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok:AA n30R n30T n30Z :=
  (show AA n30R n30T n30z0 from zCons (mkMap (m:=0x83651) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86442) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n2B n2L (by decide +kernel)) (zNil))))))))
def n30C:=(BC (JC 64 7 0x30208a9610800))
def n30X:=cutIndex n30Z n30C
def n30t:Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[]],[1,2,3,5,6,7,9,13,17,19],[0,4,8,10,11,12,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp:TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg:Cf n30R n30T n30E n30t 7 10 22 n30X:=AD n30B n30tp (AB _ _) (by decide +kernel)
def n30w:Code:=K 67 0x7b427a9c991f264c8 1024 409 [0x89a280963689dd466d627bc2d8ae2a8a5c569da56453a474ff3f8eb384da23c881e46212dfd724f114d30]
def n30d4:=F Wd 550 (Y n30w 566 1024 [0x3a7aefe7989dd298eeb7665a83ba632f74893dd0be7ba13cff33bb214cf6a0427ba431fd4a3ba64bbe95757])
def n30x4:=(B n30d4)
def n30d5:=F Wd 550 (Y n30w 566 1024 [0x7ce93b52efa4ef31cdb5217ba42b9ee908e7ba16cf74259ee9084f748433dd3bba42bbdd2157])
def n30x5:=(B n30d5)
def n30d6:=F Wd 550 ((U 512 56 [0x1d4cdd8a60fe]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L:Lo n30R n30T 7:=by
  have f4:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 3) rfl rfl
  have q4:L n30T 4 n30d4:=(f4 n30d4 (U 8 170 [0x36]) (by decide +kernel))
  have e4:16 = n30d4.length:=by decide +kernel
  have f5:=S n30cfg (nx:=n30x4) q4 e4 rfl
  have q5:L n30T 5 n30d5:=(f5 n30d5 (U 32 102 [0x1216d43630421098c11046610cc658c4f104d660c414902108853109c2318c0200221480258831a042131c26085213214908a0039822]) (by decide +kernel))
  have e5:14 = n30d5.length:=by decide +kernel
  have f6:=S n30cfg (nx:=n30x5) q5 e5 rfl
  have q6:L n30T 6 n30d6:=(f6 n30d6 (U 32 102 [0x8e4368822284450cc430a5148846b80c22104070040a00c0c100a10380f]) (by decide +kernel))
  exact AF n30B q6 (by decide +kernel)
def n31T:=0x2ee02ee02ee02ee
def n31R:List Nat:=[0,1,2,3]
def n31E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n31B:Bp n31T n31R n31E:=by decide +kernel
def n31Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok:AA n31R n31T n31Z :=
  zNil
def n31C:=(BC [])
def n31X:=cutIndex n31Z n31C
def n31t:Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp:TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg:Cf n31R n31T n31E n31t 0 7 9 n31X:=AD n31B n31tp (AB _ _) (by decide +kernel)
def n31d3:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L:Lo n31R n31T 4:=by
  have f3:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 2) rfl rfl
  have q3:L n31T 3 n31d3:=(f3 n31d3 (U 2 512 []) (by decide +kernel))
  exact AF n31B q3 (by decide +kernel)
def n32T:=0x3ce03ce03ce03ce
def n32R:List Nat:=[0,1,2,3]
def n32E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n32B:Bp n32T n32R n32E:=by decide +kernel
def n32z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n32Z:List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok:AA n32R n32T n32Z :=
  (show AA n32R n32T n32z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n2B n2L (by decide +kernel)) (zNil)))
def n32C:=(BC (JC 16 4 0x23121108))
def n32X:=cutIndex n32Z n32C
def n32t:Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp:TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg:Cf n32R n32T n32E n32t 4 7 9 n32X:=AD n32B n32tp (AB _ _) (by decide +kernel)
def n32d4:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L:Lo n32R n32T 5:=by
  have f4:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 3) rfl rfl
  have q4:L n32T 4 n32d4:=(f4 n32d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact AF n32B q4 (by decide +kernel)
def n33T:=0x25600000256
def n33R:List Nat:=[0,1,2,3,4]
def n33E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,1,17)]
theorem n33B:Bp n33T n33R n33E:=by decide +kernel
def n33z0:List SliceD:=[(0x33333333,5,[0,3,2,4],false)]
def n33Z:List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok:AA n33R n33T n33Z :=
  (show AA n33R n33T n33z0 from zCons (mkMap (m:=0x84602) n21B n21L (by decide +kernel)) (zNil))
def n33C:=(BC (JC 16 9 0x6616516a16916216112312110))
def n33X:=cutIndex n33Z n33C
def n33t:Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp:TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg:Cf n33R n33T n33E n33t 9 5 27 n33X:=AD n33B n33tp (AB _ _) (by decide +kernel)
def n33d5:=F Wd 550 ((U 512 56 [0x1d4cdd8a60fe]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L:Lo n33R n33T 6:=by
  have f5:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 4) rfl rfl
  have q5:L n33T 5 n33d5:=(f5 n33d5 (U 16 128 [0x876500000004321]) (by decide +kernel))
  exact AF n33B q5 (by decide +kernel)
def n34T:=0x3feaea003feaea
def n34R:List Nat:=[0,1,2,3,4]
def n34E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,16,24),(4,0,16)]
theorem n34B:Bp n34T n34R n34E:=by decide +kernel
def n34z0:List SliceD:=[(0x55555555,5,[4,1,2,3],false),(0x3030303,3,[0,4,3],false)]
def n34Z:List SliceD:=n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok:AA n34R n34T n34Z :=
  (show AA n34R n34T n34z0 from zCons (mkMap (m:=0x38750) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n2B n2L (by decide +kernel)) (zNil)))
def n34C:=(BC (JC 16 5 0x62160144108))
def n34X:=cutIndex n34Z n34C
def n34t:Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[],[1,3,5,6,7,9,11,13,14,15,16,17,18,19,20,21],[0,2,4,8,10,12,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp:TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg:Cf n34R n34T n34E n34t 5 16 16 n34X:=AD n34B n34tp (AB _ _) (by decide +kernel)
def n34d5:=F Wd 550 ((U 512 56 [0x1d4cdd8a60fe]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L:Lo n34R n34T 6:=by
  have f5:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 4) rfl rfl
  have q5:L n34T 5 n34d5:=(f5 n34d5 (U 8 170 [0x4602009]) (by decide +kernel))
  exact AF n34B q5 (by decide +kernel)
def n35T:=0xea3ae000ea3ae
def n35R:List Nat:=[0,1,2,3,4]
def n35E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,5,21)]
theorem n35B:Bp n35T n35R n35E:=by decide +kernel
def n35z0:List SliceD:=[(0x55555555,5,[1,4,3,2],false),(0xaaaaaaaa,4,[3,2,1,4],true),(0x33333333,5,[0,3,2,4],false),(0xcccccccc,4,[0,2,4,3],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xff00ff,4,[0,1,4,2],false),(0xff00ff00,4,[1,2,0,4],false),(0xffff,6,[3,2,1,0],true)]
def n35z1:List SliceD:=[(0x99999999,7,[3,2,4,0],false),(0x88888888,3,[3,2,4],false),(0x5050505,4,[1,4,3],false),(0x5555,4,[1,3,2],false),(0x3030303,3,[0,3,4],false),(0xcccc,3,[3,2,0],true),(0xf00ff00f,4,[0,1,4,2],false),(0xf0f,4,[3,0,1],true)]
def n35z2:List SliceD:=[(0xff00,3,[1,2,0],true)]
def n35Z:List SliceD:=(n35z0 ++ (n35z1 ++ n35z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok:AA n35R n35T n35Z :=
  (zAppend (show AA n35R n35T n35z0 from zCons (mkMap (m:=0x46820) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x92471) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x84602) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x68512) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x60842) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x81437) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x2478) n10B n10L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n35R n35T n35z1 from zCons (mkMap (m:=0x63499) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x63411) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x46020) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4620) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x64002) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2416) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x68842) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zNil))))))))) (show AA n35R n35T n35z2 from zCons (mkMap (m:=0x1426) n2B n2L (by decide +kernel)) (zNil))))
def n35C:=(IC 16 (BC (JC 256 16 0x610147515880501040206800084828306018)) (BC (JC 128 12 0x21f28d678350161428b65ad0b481708565880f8)))
def n35X:=cutIndex n35Z n35C
def n35t:Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[[]],[1,2,3,5,7,8,9,13,15,17,18,19],[0,4,6,10,11,12,14,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp:TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg:Cf n35R n35T n35E n35t 28 12 20 n35X:=AD n35B n35tp (AB _ _) (by decide +kernel)
def n35w:Code:=K 53 0x1eb22f264c9b24 1024 409 [0x226726366e57251dd4588cf2b4861ec3b0e4360a627715872a5308aa294148266cfe]
def n35d4:=F Wd 550 ((U 1024 51 [0x19b589303f836899624c10520829]).take 11)
def n35x4:=(B n35d4)
def n35d5:=F Wd 550 (Y n35w 566 1024 [0x5cba5ee47b87bbdc1cfbbdc01f72e167ddd2c5dd4d1aa743e02fbea5c34fcb829])
def n35x5:=(B n35d5)
def n35d6:=F Wd 550 (Y n35w 566 1024 [0x5c86e2eea77d3474d3c5390dc3dcb879f72e00fbd397017b9419])
def n35x6:=(B n35d6)
def n35d7:=F Wd 550 ((U 512 56 [0x1d4cdd8a60fe]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L:Lo n35R n35T 8:=by
  have f4:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 3) rfl rfl
  have q4:L n35T 4 n35d4:=(f4 n35d4 (U 2 512 []) (by decide +kernel))
  have e4:2 = n35d4.length:=by decide +kernel
  have f5:=S n35cfg (nx:=n35x4) q4 e4 rfl
  have q5:L n35T 5 n35d5:=(f5 n35d5 (U 32 102 [0x77b90a5297a710c2010061316f7e6ee3c0c421b04318c55ad44c632a2ad582709c4]) (by decide +kernel))
  have e5:12 = n35d5.length:=by decide +kernel
  have f6:=S n35cfg (nx:=n35x5) q5 e5 rfl
  have q6:L n35T 6 n35d6:=(f6 n35d6 (U 64 85 [0x1a0d00c36610c80c30600c820360b0c70d00c30c20c10000c61831671430d241048804804820120805245244b44b44144805048129004a04a0482812d104a2c1,0x714d14314114b14414014514390300000a00400700700300102600000414500804805a05004120120105a61a60160804160b05a0d00c88480437c32d80e22c3,0xc028014014415c30514d1c51422c51412c20051442c43051451450c514600100100200304100100100100100100000a0400401401441000040cb2c40c5145,0x2508204120120104c51630b08250150804150b04274c08234708230230208c3030e10c808304008006408204820508518b0825001c01c00a3000060087000000,0x1d04070010010010011c12012080482012880443c41c43c43c40001043c404278c09030c201408061208301401]) (by decide +kernel))
  have e6:11 = n35d6.length:=by decide +kernel
  have f7:=S n35cfg (nx:=n35x6) q6 e6 rfl
  have q7:L n35T 7 n35d7:=(f7 n35d7 (U 64 85 [0x3534cd34840879d22590834a4cd7ca8ca21c2a68483463468068862062c6286246]) (by decide +kernel))
  exact AF n35B q7 (by decide +kernel)
def n36T:=0x8ee000008ee
def n36R:List Nat:=[0,1,2,3,4]
def n36E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9),(4,1,17)]
theorem n36B:Bp n36T n36R n36E:=by decide +kernel
def n36z0:List SliceD:=[(0xffff,5,[0,1,2,3],false)]
def n36Z:List SliceD:=n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok:AA n36R n36T n36Z :=
  (show AA n36R n36T n36z0 from zCons (mkMap (m:=0x8642) n9B n9L (by decide +kernel)) (zNil))
def n36C:=(BC (JC 16 7 0x6b16814614410421401))
def n36X:=cutIndex n36Z n36C
def n36t:Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp:TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg:Cf n36R n36T n36E n36t 7 7 25 n36X:=AD n36B n36tp (AB _ _) (by decide +kernel)
def n36d5:=F Wd 550 ((U 512 56 [0x1d4cdd8a60fe]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L:Lo n36R n36T 6:=by
  have f5:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 4) rfl rfl
  have q5:L n36T 5 n36d5:=(f5 n36d5 (U 8 170 [0x124b54a3488]) (by decide +kernel))
  exact AF n36B q5 (by decide +kernel)
def n37T:=0x7f8000007f8
def n37R:List Nat:=[0,1,2,3,4]
def n37E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,3,19)]
theorem n37B:Bp n37T n37R n37E:=by decide +kernel
def n37z0:List SliceD:=[(0xaaaaaaaa,5,[1,2,3,4],false)]
def n37Z:List SliceD:=n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok:AA n37R n37T n37Z :=
  (show AA n37R n37T n37z0 from zCons (mkMap (m:=0x86421) n12B n12L (by decide +kernel)) (zNil))
def n37C:=(BC (JC 16 9 0x6a16916616516216112212110))
def n37X:=cutIndex n37Z n37C
def n37t:Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp:TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg:Cf n37R n37T n37E n37t 9 8 24 n37X:=AD n37B n37tp (AB _ _) (by decide +kernel)
def n37d5:=F Wd 550 ((U 512 56 [0x1d4cdd8a60fe]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L:Lo n37R n37T 6:=by
  have f5:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 4) rfl rfl
  have q5:L n37T 5 n37d5:=(f5 n37d5 (U 16 128 [0x87654321000000000]) (by decide +kernel))
  exact AF n37B q5 (by decide +kernel)
def n38T:=0x20afa00020afa
def n38R:List Nat:=[0,1,2,3,4]
def n38E:List (Nat × Nat × Nat):=[(0,0,1),(1,17,19),(2,0,4),(3,4,12),(4,3,19)]
theorem n38B:Bp n38T n38R n38E:=by decide +kernel
def n38z0:List SliceD:=[(0xaaaaaaaa,5,[2,3,1,4],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xff00ff,4,[0,2,1,4],false),(0x3333,3,[0,2,3],false),(0x22222222,4,[3,4,2],true)]
def n38Z:List SliceD:=n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok:AA n38R n38T n38Z :=
  (show AA n38R n38T n38z0 from zCons (mkMap (m:=0x85361) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x80462) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x42701) n1B n1L (by decide +kernel)) (zNil)))))))
def n38C:=(BC (JC 64 12 0x692598965251894526820889600420))
def n38X:=cutIndex n38Z n38C
def n38t:Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[],[1,3,4,5,6,7,9,11,17],[0,2,8,10,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp:TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg:Cf n38R n38T n38E n38t 12 9 23 n38X:=AD n38B n38tp (AB _ _) (by decide +kernel)
def n38d6:=F Wd 550 ((U 512 56 [0x1d4cdd8a60fe]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L:Lo n38R n38T 7:=by
  have f6:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 5) rfl rfl
  have q6:L n38T 6 n38d6:=(f6 n38d6 (U 16 128 [0x3b30a90387351016016051316051002203223242222021120]) (by decide +kernel))
  exact AF n38B q6 (by decide +kernel)
def n39T:=0x205ce000205ce
def n39R:List Nat:=[0,1,2,3,4]
def n39E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,2,18)]
theorem n39B:Bp n39T n39R n39E:=by decide +kernel
def n39z0:List SliceD:=[(0x55555555,4,[1,3,2,4],false),(0xaaaaaaaa,4,[2,1,4,3],false),(0x33333333,5,[0,4,3,2],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff,6,[1,0,2,3],false),(0xaa00aa,3,[2,1,4],false),(0xaaaa5555,7,[1,3,2,0],false)]
def n39z1:List SliceD:=[(0x5555,3,[1,3,2],false),(0xc3c3c3c3,7,[0,1,4,3],false),(0x3030303,4,[0,4,3],false),(0x3333,4,[0,3,2],false),(0xf000f,3,[0,1,4],false),(0xf0f,4,[3,1,0],true)]
def n39Z:List SliceD:=(n39z0 ++ n39z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok:AA n39R n39T n39Z :=
  (zAppend (show AA n39R n39T n39z0 from zCons (mkMap (m:=0x84620) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x68341) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x46802) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x8624) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x60341) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x84628) n29B n29L (by decide +kernel)) (zNil))))))))) (show AA n39R n39T n39z1 from zCons (mkMap (m:=0x4620) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x68442) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x60042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2047) n0B n0L (by decide +kernel)) (zNil))))))))
def n39C:=(IC 16 (BC (JC 128 16 0x65528264c10b9710ec329858808a64860a080008)) (BC (JC 128 12 0xd043a63d14d23d161528e45433a98167551e42ea2d9552121)))
def n39X:=cutIndex n39Z n39C
def n39t:Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[[]],[1,2,3,6,7,8,10,17],[0,4,5,9,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp:TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg:Cf n39R n39T n39E n39t 28 8 24 n39X:=AD n39B n39tp (AB _ _) (by decide +kernel)
def n39w:Code:=K 61 0x1d527686e4c9e264 1024 409 [0x19b89a2752c8f589d44c03a8ae2a8a0fe715b95e9593a0ac2a48514c4b0cda85ed563a8cf11236]
def n39d3:=F Wd 550 ((U 512 56 [0xcddedfc3a]).take 4)
def n39x3:=(B n39d3)
def n39d4:=F Wd 550 (Y n39w 566 1024 [0x9cf44ce3155fab09fa839faa0dafd8d38])
def n39x4:=(B n39d4)
def n39d5:=F Wd 550 (Y n39w 566 1024 [0x4fa44cfb1ccf6862c7a63e9063ec7cace7ab0b3ef2c9673d533ef201d9fca259cf54179e9b2b7bcb6])
def n39x5:=(B n39d5)
def n39d6:=F Wd 550 (Y n39w 566 1024 [0x139ecce163d3d31f6a72b3ef22967de4859f7924b3ef20ecfa8259f7978])
def n39x6:=(B n39d6)
def n39d7:=F Wd 550 ((U 512 56 [0x1d4cdd8a60fe]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L:Lo n39R n39T 8:=by
  have f3:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 2) rfl rfl
  have q3:L n39T 3 n39d3:=(f3 n39d3 (U 2 512 []) (by decide +kernel))
  have e3:1 = n39d3.length:=by decide +kernel
  have f4:=S n39cfg (nx:=n39x3) q3 e3 rfl
  have q4:L n39T 4 n39d4:=(f4 n39d4 (U 32 102 [0x39c]) (by decide +kernel))
  have e4:6 = n39d4.length:=by decide +kernel
  have f5:=S n39cfg (nx:=n39x4) q4 e4 rfl
  have q5:L n39T 5 n39d5:=(f5 n39d5 (U 64 85 [0x870820497130821000870820420490492840a00521df12178830080524944001000e74832059665975f659208597587599598618796597]) (by decide +kernel))
  have e5:15 = n39d5.length:=by decide +kernel
  have f6:=S n39cfg (nx:=n39x5) q5 e5 rfl
  have q6:L n39T 6 n39d6:=(f6 n39d6 (U 64 85 [0x270440430400410480880881081030840c40892092022490890c30c9105145146145144145144145245245247249049081041049241241001241241241241041,0x2a9810410420820400440210070140010440040051400299400000022021420842470880820840840861420400011c71620478410431410412070412c7041081,0x3800030048c00052493c00000010813800080070090020030042490412000090c00000011410870820410810490492070412c70410010c4041a04041145041,0x175c214514811a1061061021040895c92097c99022490891861891077087482072082051431031081481420821451421441431000400430c98891403c01c1060,0x87975d72085c2]) (by decide +kernel))
  have e6:10 = n39d6.length:=by decide +kernel
  have f7:=S n39cfg (nx:=n39x6) q6 e6 rfl
  have q7:L n39T 7 n39d7:=(f7 n39d7 (U 64 85 [0x2155482036c83433432052057dd1659050c50c521554881c8e10cd34d34315e885]) (by decide +kernel))
  exact AF n39B q7 (by decide +kernel)
def n40T:=0x16001600160016
def n40R:List Nat:=[0,1,2,3]
def n40E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n40B:Bp n40T n40R n40E:=by decide +kernel
def n40z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff,6,[0,1,2],false)]
def n40Z:List SliceD:=n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok:AA n40R n40T n40Z :=
  (show AA n40R n40T n40z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x642) n4B n4L (by decide +kernel)) (zNil)))))
def n40C:=(BC (JC 32 7 0x22e507243982300))
def n40X:=cutIndex n40Z n40C
def n40t:Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[],[1,2,4],[0,3,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp:TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg:Cf n40R n40T n40E n40t 7 3 13 n40X:=AD n40B n40tp (AB _ _) (by decide +kernel)
def n40d6:=F Wd 550 ((U 512 56 [0xcdd8a60fe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L:Lo n40R n40T 7:=by
  have f6:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 5) rfl rfl
  have q6:L n40T 6 n40d6:=(f6 n40d6 (U 8 170 [0x964b25129ac89048628420]) (by decide +kernel))
  exact AF n40B q6 (by decide +kernel)
def n41T:=0x2055600020556
def n41R:List Nat:=[0,1,2,3,4]
def n41E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
theorem n41B:Bp n41T n41R n41E:=by decide +kernel
def n41z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0xffff,7,[1,2,3,0],false),(0x11111111,4,[2,3,4],false),(0xcccc3333,7,[0,2,3,1],false)]
def n41Z:List SliceD:=n41z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok:AA n41R n41T n41Z :=
  (show AA n41R n41T n41z0 from zCons (mkMap (m:=0x86420) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x6428) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x64200) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86482) n40B n40L (by decide +kernel)) (zNil)))))))
def n41C:=(BC (JC 64 13 0x1159a10994164899216586965959810200))
def n41X:=cutIndex n41Z n41C
def n41t:Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[],[1,2,4,6,8,10,17],[0,3,5,7,9,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp:TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg:Cf n41R n41T n41E n41t 13 7 25 n41X:=AD n41B n41tp (AB _ _) (by decide +kernel)
def n41d7:=F Wd 550 ((U 512 56 [0x1d4cdd8a60fe]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L:Lo n41R n41T 8:=by
  have f7:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 6) rfl rfl
  have q7:L n41T 7 n41d7:=(f7 n41d7 (U 16 128 [0x6262616121c1b3b32a3992183771660660205010403030]) (by decide +kernel))
  exact AF n41B q7 (by decide +kernel)
def n42T:=0x203ce000203ce
def n42R:List Nat:=[0,1,2,3,4]
def n42E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,2,18)]
theorem n42B:Bp n42T n42R n42E:=by decide +kernel
def n42z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,6,[2,1,3,4],false),(0x33333333,4,[0,3,4,2],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff,5,[0,1,2,3],false),(0x5050505,4,[1,3,4],false),(0xa0a0a0a,4,[3,4,1],true)]
def n42z1:List SliceD:=[(0xaa00aa,3,[2,1,4],false),(0xaaaa5555,7,[1,2,0,3],false),(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false),(0xc3c3c3c3,6,[0,1,3,4],false),(0x3030303,3,[0,3,4],false),(0xf000f,3,[0,1,4],false),(0xf0f,4,[3,0,1],true)]
def n42Z:List SliceD:=(n42z0 ++ n42z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok:AA n42R n42T n42Z :=
  (zAppend (show AA n42R n42T n42z0 from zCons (mkMap (m:=0x86420) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x86341) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x64802) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x42071) n1B n1L (by decide +kernel)) (zNil))))))))) (show AA n42R n42T n42z1 from zCons (mkMap (m:=0x60341) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x68426) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86442) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x64002) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x60042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zNil))))))))))
def n42C:=(IC 16 (BC (JC 128 16 0x47a342348953011c14228921136003841a2010)) (IC 16 (BC (JC 128 16 0xf08a648598510b28a652114428c2a3d14d10a28a45528a42290b0b1293044a48689081)) (BC (JC 128 16 0x6912cc262d945328965c28c262d86547a28a6a02d205a9881310145c2d2c209840e0))))
def n42X:=cutIndex n42Z n42C
def n42t:Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[[]],[1,2,3,6,7,8,9,17],[0,4,5,10,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp:TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg:Cf n42R n42T n42E n42t 48 8 24 n42X:=AD n42B n42tp (AB _ _) (by decide +kernel)
def n42w:Code:=K 109 0x1ed64f264e4c49de4c9c4f11b854 1024 409 [0x1878a8388d9f576dcb71d8c62159455003b0b120c721785a1303c7fe26589d466d30791d86f9b9691a14e9371d8752a46214c440ea2b7f5ef89dc51c42d6a2293fa2823c4b]
def n42j:Code:=K 99 0x7e62f93272639270cea7116e0 128 585 [0x80c325c55b5cb55aa529d2a34474e1a30557ac486c7a64244f8e06002893c8068b0e4c41608c009424a0302]
def n42g:Nat × PackedIx:=PX 2 1 2 2048 [0x0]
def n42d2:=F Wd 550 ((U 1024 51 [0x1d41d8628999b1da2766c7289d8717a2761c5a89d871303a]).take 19)
def n42x2:=(B n42d2)
def n42d3:=F Wd 550 (Y n42w 566 1024 [0x37142b9adf74dbe35f9c86c605cfe47cce47d4e47e4e47e023fd08f8047fd3a])
def n42x3:=(B n42d3)
def n42d4:=F Wd 550 (Y n42w 566 1024 [0x27caa2b0ca9f168baa1f26bb87e0ba4aa1ee3ddc3e54f3374ba7e235dc3e54f8602ee1ff567fa10f777cdcfc0ff4113e8089f0044fbd3abb9f15ecf930e2bb4,0x1aa12eb185367f2b8a1953f2dd755c8545101f776a4cb62556])
def n42x4:=(B n42d4)
def n42d5:=F Wd 550 (Y n42w 566 1024 [0x89ee9f2554fa135d3f0b84f8a93e4d05d3fd0cd74ff74ba4fa235d3f02a9380d74fc2e13e2a4f83017709f7abad6344fa1d5d3e4b87d15ee9f85c27044fa2bb4,0x1aa132a4e5bacaa4b87c8ab84caa692ed1577a17dee1f855709515bfb6e0ed7b351769daef96dbd56270a4c5ba2e93e8])
def n42x5:=(B n42d5)
def n42d6:=F Wd 550 (Y n42w 566 1024 [0xd3f0a9a2aef709f1527da78ba4fa135d27d05d27d01ae93e02e93e8af749f434])
def n42x6:=(B n42d6)
def n42d7:=F Wd 550 ((U 512 56 [0x1d4cdd8a60fe]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L:Lo n42R n42T 8:=by
  have f2:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 1) rfl rfl
  have q2:L n42T 2 n42d2:=(f2 n42d2 (U 2 512 []) (by decide +kernel))
  have e2:6 = n42d2.length:=by decide +kernel
  have f3:=S n42cfg (nx:=n42x2) q2 e2 rfl
  have q3:L n42T 3 n42d3:=(f3 n42d3 (U 64 85 [0xd71d34cb1c33]) (by decide +kernel))
  have e3:13 = n42d3.length:=by decide +kernel
  have f4:=S n42cfg (nx:=n42x3) q3 e3 rfl
  have q4:L n42T 4 n42d4:=(f4 n42d4 (U 64 85 [0x13c104ecc37c459659899cfc3cf104c82084ec213ac70f30e71e32df4d73db3c70191665]) (by decide +kernel))
  have e4:34 = n42d4.length:=by decide +kernel
  have f5:=S n42cfg (nx:=n42x4) q4 e4 rfl
  have q5:L n42T 5 n42d5:=(f5 n42d5 (U 128 73 [0x3d0a040837828a810a0598e760670172140b866a031932dccb668a0ca86aa14a862c88808a4020660c93b12e081113a081170002382000000660911b06238728,0x21441020041a9286140ce011028404fcf1008088bf04088828008110a0088040441f2d0409e1a04080492c0010000015a1224489178f450a084084f2135a14,0x21012a5cc227c1110044dba2e2811008d8b802012196011a626011a58e1c0c100000c000000c182020002895254481c194470a054450a0401620113002202182,0x68d0a16141183060c1838704031270ca204701023008102326810a0003e945e58204081113644e3772e2548653000004081027659e9680601c6]) (by decide +kernel))
  have e5:43 = n42d5.length:=by decide +kernel
  have f6:=S n42cfg (nx:=n42x5) q5 e5 rfl
  have q6:L n42T 6 n42d6:=(f6 n42d6 (G 91 n42g (Y n42j 48 128 [0x5f773e7e2e28ae62abf87e2ad9b14866667b0b93671ed259e199f8bce4ccc19e7a71ed5c331c336172012f7635d94357f380bd63df9d3d91688bcc8bdd56e397,0x10f87c3e1a2f56bd836c2b5f1b0e1aaaaaaab6a550aafa8155035e47b7bbd86b98e702e4d956c9d1179917baadc72fd166b59f43df3ccf3cfa2d7d0dccea37cf,0x1ad199e9ed9b35eb346c57128c9c57549b3261524c5cf6fc92f3a995cf445e645ee66336ebb83b9a7123d3d3e2c667e41b0872e3b833ce49ae198e19b45ada34,0x11cb6db71ad9b6f33e89509bab62e2ad70e27875b6b13ddf47363e67cd86c1084d26bcab4db7626e9d8b8abe3adb5ac1f8e0e46b379b536e49266750af64590c6,0xaf695597af15210214a0bd95b62a76c59edb5ea368881fc7f1777ed23f87f7ed22361dfb48e999084321b61b])) (by decide +kernel))
  have e6:11 = n42d6.length:=by decide +kernel
  have f7:=S n42cfg (nx:=n42x6) q6 e6 rfl
  have q7:L n42T 7 n42d7:=(f7 n42d7 (U 64 85 [0x271e492447c44c44c4270e09d73df64c44fa4c410510513214b10511314b10513414b105]) (by decide +kernel))
  exact AF n42B q7 (by decide +kernel)
def n43T:=0x30cfe00030cfe
def n43R:List Nat:=[0,1,2,3,4]
def n43E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
theorem n43B:Bp n43T n43R n43E:=by decide +kernel
def n43z0:List SliceD:=[(0x55555555,7,[1,2,3,4],false),(0xaaaaaaaa,5,[3,1,2,4],false),(0x33333333,5,[0,2,4,3],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xff00ff,5,[1,2,0,4],true),(0x11111111,4,[2,4,3],false),(0x5050505,4,[1,3,4],false),(0x330033,4,[4,0,2],true)]
def n43z1:List SliceD:=[(0xf000f,4,[4,0,1],true)]
def n43Z:List SliceD:=(n43z0 ++ n43z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok:AA n43R n43T n43Z :=
  (zAppend (show AA n43R n43T n43z0 from zCons (mkMap (m:=0x86420) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x83641) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x68402) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x90426) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x46200) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x20704) n0B n0L (by decide +kernel)) (zNil))))))))) (show AA n43R n43T n43z1 from zCons (mkMap (m:=0x20074) n0B n0L (by decide +kernel)) (zNil)))
def n43C:=(IC 16 (BC (JC 128 16 0x6902ce05940c06302c205c11012102c00281080c10)) (BC (JC 16 1 0x6b1)))
def n43X:=cutIndex n43Z n43C
def n43t:Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[],[1,2,3,4,5,6,7,10,11,16,17],[0,8,9,12,13,14,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp:TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg:Cf n43R n43T n43E n43t 17 11 21 n43X:=AD n43B n43tp (AB _ _) (by decide +kernel)
def n43d7:=F Wd 550 ((U 512 56 [0x1d4cdd8a60fe]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L:Lo n43R n43T 8:=by
  have f7:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 6) rfl rfl
  have q7:L n43T 7 n43d7:=(f7 n43d7 (U 32 102 [0x202789c16844160960500404802801ce0194851904521462094853040521480]) (by decide +kernel))
  exact AF n43B q7 (by decide +kernel)
def n44T:=0x22ee00aa2cec
def n44R:List Nat:=[0,1,2,3,4,5]
def n44E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14),(4,1,17),(5,1,33)]
theorem n44B:Bp n44T n44R n44E:=by decide +kernel
def n44z0:List SliceD:=[(0xaaaaaaaaaaaaaaaa,9,[2,1,5,3,4],false),(0x3333333333333333,6,[2,5,3,4,0],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,5,3,4],false),(0xff00ff00ff00ff00,6,[1,2,5,0,4],false),(0xffff0000ffff,6,[0,2,5,3,1],true),(0xffffffff,8,[3,2,4,1,0],false),(0xf0f0f0f00000000,4,[0,1,3,4],false),(0x9999999999999999,6,[4,5,2,3,0],false)]
def n44z1:List SliceD:=[(0x2222222222222222,5,[2,5,3,4],false),(0x8888888888888888,5,[4,5,2,3],false),(0xa0a0a0a0a0a0a0a,8,[1,5,3,4],false),(0xa0a0a0a0a0a0a0a0,4,[3,1,5,4],false),(0xaa55aa55aa55aa55,6,[2,5,0,1,4],false),(0xaa00aa00aa00aa,5,[5,1,2,4],true),(0xaa00aa00aa00aa00,5,[2,5,1,4],false),(0xaaaa5555aaaa5555,7,[1,2,0,5,3],false)]
def n44z2:List SliceD:=[(0xaaaa0000aaaa,5,[1,2,5,3],true),(0xaaaaaaaa,6,[1,4,2,3],true),(0xc3c3c3c3c3c3c3c3,8,[5,1,0,4,3],false),(0x303030303030303,5,[5,3,4,0],false),(0xc0c0c0c0c0c0c0c,5,[3,5,0,4],false),(0xcc33cc33cc33cc33,8,[1,2,4,5,0],false),(0x33003300330033,5,[2,4,5,0],false),(0xcccc3333cccc3333,6,[2,5,3,1,0],false)]
def n44z3:List SliceD:=[(0xcccccccc33333333,8,[2,1,0,4,3],false),(0x33333333,4,[2,4,3,0],false),(0xcccccccc,4,[4,2,0,3],true),(0xf000f000f000f,6,[1,5,0,4],false),(0xf000f000f000f0,4,[0,1,5,4],false),(0xf000f000f000f00,5,[1,0,5,4],false),(0xf0f00000f0f,5,[0,5,3,1],true),(0xf0f0,3,[0,1,3],false)]
def n44z4:List SliceD:=[(0xf0f0f0f,4,[0,4,3,1],false),(0xf0f0f0f0,5,[0,1,4,3],false),(0xf0f0f0f000000000,4,[0,1,3,4],false),(0xff000000ff00,5,[1,2,5,0],false),(0xff00ff0000ff00ff,8,[2,1,4,0,3],false),(0xff00ff,4,[1,4,2,0],true),(0xff00ff00,5,[1,0,2,4],false),(0xffff00000000ffff,6,[3,2,0,1,4],false)]
def n44z5:List SliceD:=[(0xffff,5,[0,2,3,1],true),(0xf0f00000000,3,[0,1,3],false),(0x202020202020202,4,[5,3,4],false),(0x808080808080808,4,[4,5,3],true),(0x22002200220022,4,[5,2,4],true),(0x22222222,3,[2,4,3],false),(0xa000a000a000a,4,[5,1,4],true),(0xa000a000a000a00,4,[1,5,4],false)]
def n44z6:List SliceD:=[(0xa0a00000a0a,4,[1,3,5],true),(0xa0a0a0a,3,[1,4,3],false),(0xaa000000aa00,4,[2,5,1],false),(0xaa00aa00,4,[1,2,4],false),(0xaaaa,4,[1,3,2],true),(0x3000300030003,4,[4,5,0],false),(0xf0000000f00,4,[1,0,5],false),(0xf000f,3,[1,4,0],false)]
def n44z7:List SliceD:=[(0xf0f000000000,3,[0,1,3],false),(0xff00,4,[1,0,2],false)]
def n44Z:List SliceD:=(((n44z0 ++ n44z1) ++ (n44z2 ++ n44z3)) ++ ((n44z4 ++ n44z5) ++ (n44z6 ++ n44z7)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok:AA n44R n44T n44Z :=
  (zAppend (zAppend (zAppend (show AA n44R n44T n44z0 from zCons (mkMap (m:=0x6a8241) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x48620b) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x6a8142) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x6a1429) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x7095a3) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x6359b) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x186042) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x5386bb) n36B n36L (by decide +kernel)) (zNil))))))))) (show AA n44R n44T n44z1 from zCons (mkMap (m:=0x486201) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x538611) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x486021) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x683151) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x5a7397) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x290641) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x481261) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x86a426) n38B n38L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n44R n44T n44z2 from zCons (mkMap (m:=0x609431) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x49631) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x28a447) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x264009) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x583017) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x86242b) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x640209) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x48628b) n23B n23L (by decide +kernel)) (zNil))))))))) (show AA n44R n44T n44z3 from zCons (mkMap (m:=0x48a247) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x46209) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x29416) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x480027) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x680142) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x681025) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x507083) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n2B n2L (by decide +kernel)) (zNil))))))))))) (zAppend (zAppend (show AA n44R n44T n44z4 from zCons (mkMap (m:=0x56092) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x68142) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x186142) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x601429) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0xa6a249) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x40638) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x81625) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0xaa3597) n23B n23L (by decide +kernel)) (zNil))))))))) (show AA n44R n44T n44z5 from zCons (mkMap (m:=0x7583) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x106042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x264001) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x427011) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x270401) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x46201) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x270041) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x461021) n3B n3L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n44R n44T n44z6 from zCons (mkMap (m:=0x605031) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x46021) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x401261) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x61421) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x5631) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x420007) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x601025) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x40027) n2B n2L (by decide +kernel)) (zNil))))))))) (show AA n44R n44T n44z7 from zCons (mkMap (m:=0x106142) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x1625) n0B n0L (by decide +kernel)) (zNil))))))
def n44C:=(IC 224 (IC 112 (IC 48 (IC 16 (BC (JC 512 16 0xcc200e158202626008103e030e01816190d0)) (IC 16 (BC (JC 512 16 0x4500c38061002a8650080280888436020f05843006140248)) (BC (JC 512 16 0x85640131c64d15064009422c0312016900c7806340284014100c100604028c01)))) (IC 32 (IC 16 (BC (JC 512 16 0x6b58a2b1c69158c3564c02a2398b02063d9004d6418210c08848f9368630c91ec58483b8)) (BC (JC 512 16 0xe41e32162c8028c31a2c6a5042b1d420ac5881286a1616ca3a65ac12c209))) (IC 16 (BC (JC 512 16 0x8d40294421433030a1a214ca2c608a311445041968a0b40260433486878c6086160435b0)) (BC (JC 512 16 0xa9640132b6626043503121aa0691522c086a01028a1a450cb29e51a32ced961697522c648722d2c2ea))))) (IC 48 (IC 16 (BC (JC 512 16 0x64810134cc5d0c2805240612968140c90a024524c788595528aa94124a288580530a8052)) (IC 16 (BC (JC 512 16 0x458e0d22b020acd1434c429454029109c71082c802644101203394b008c81654029203294ac5143502c802)) (BC (JC 512 16 0x6138a16658a63606a38ae2059db512c802648901470662432d2c802bc20aa50198a48a81)))) (IC 32 (IC 16 (BC (JC 512 16 0x6238c4912caa618350ac47285622152b102a1832c4416938f01ac92cc01a58f0157c280904a28b99)) (BC (JC 512 16 0x6240a2265a082ccd2126966093304508a3206228a0e658662c2514258a306488e244b1))) (IC 16 (BC (JC 512 16 0x85432910d86a59c051a8652b16701338048d32d74145bcc0a226a15a0854ad00a6b78b34c639113564d00a)) (BC (JC 512 16 0x626129434280980c05189670133c48090d98a482ce0267410121b3949950ca486ca5281670133c080916c28649)))))) (IC 112 (IC 48 (IC 16 (BC (JC 512 16 0x85860942c300995830a116850b0b1149160844c4f162a0c3046190404c651868101358a6191404d6d22a)) (IC 16 (BC (JC 512 16 0x69619930b49ca160405030a0261222942a30091a1404d2296824c0a288989d28b041a6a627534b58aa150c950d0a12)) (BC (JC 512 16 0x604541209a63d14444244c28568253090149a5905440c25285410120c28088b02418188612910685a4d3590a12)))) (IC 32 (IC 16 (BC (JC 256 16 0xab8502b3450265698b6152ac85024183aa61e96571876152666152a9662a21c18d8512216972458f22af8512)) (BC (JC 512 16 0x41bca14280a91a45508c252858d09227258510a488c25269213941428088b42c2d3324541cd34b09cac518054b1602))) (IC 16 (BC (JC 512 16 0x6a213920c30088588a5030c02453cb2b51e9a8f242b9a2860959358aa15ac051a616458b31a59d628b71)) (BC (JC 512 16 0x1c23d4508f242d472666b1511b1149ad9854c44652a9641530b069a2c050ac45245860154c30099988a5048a22))))) (IC 48 (IC 16 (BC (JC 512 16 0x4724a14300a311635048a1aa66b1541430090af30cc45265423d21ea59dad6484d47a451ca2a11e90472d699)) (IC 16 (BC (JC 256 16 0x816b028d2172691165116b5181460222518d22528f21528d11468102452945810221512890)) (BC (JC 256 16 0x672352a741022067526521c22165c264298d2052672052a44102b14202ab8102b34102a189028b1146296551)))) (IC 32 (IC 16 (BC (JC 512 16 0x4280c622a0a2606448a885263450d20b4809a504050cd652418e0111b3949148ca4468a526614b5329e90994f51a4652)) (BC (JC 256 16 0x666752418b02a98202675147a18267528167528b4102ad8b128d44522029ac410245518e451a8f21726651))) (IC 16 (BC (JC 512 16 0x6b00c3b06863c054d1e02826b293086605aca446e98e00c3b4949a4a31801b8453314a0998a502cc52)) (BC (JC 512 6 0x2862c04d0b9b2685d4e1aa6289a1)))))))
def n44X:=cutIndex n44Z n44C
def n44t:Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[[]],[2,3,5,6,7,10,11,13,17,19,21,23,33,34,35,37,38,39,41,45],[0,1,4,8,9,12,14,15,16,18,20,22,24,25,26,27,28,29,30,31,32,36,40,42,43,44,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp:TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg:Cf n44R n44T n44E n44t 438 20 44 n44X:=AD n44B n44tp (AB _ _) (by decide +kernel)
def n44w:Code:=K 129 0x1eae6465731931bec3c382cd1b8e46ac8 1024 409 [0x19b8a22b7b52a862123c8557916289cfe7cc9a13d1b189fc799e85ad4185e36801d485a0e64a1a8809278ddd7f56c06e2d58e268a4f10b59876cf0891ef4d606644b477d154b21c8aa2c105177a85f0c930]
def n44h:Code:=K 877 0x1fea38bca98b64e4c973f264e4c9e2638a86ed285f0d23b7e4c98837e390d1fbc993932077e4c9c993c9939327c993932793264fc99393279327264f931939327e4c9c993932793191df1e744e25684b7b932793260fb50b0b591dab5925579327264abf9319393279318f542c68 512 455 [0x9125a21024ae58069e9e2c0169c74b93813ae6eec10e02ff7dbc5d6e762afd6e95479f8d14c1896c56210f87425e6e470b3594ba54a8cc04c1489e390664ad91b71b6b0cd6454a8a2a014030412085422d47c51b90c01407733a1ce50268ccc20f2e8649616a6c49eac5512307a237a3a8ca9a320dc9e01098e858e9a040e00c42210c8ef8091213bb0d76b34da4d1683378ec6e2f1588c3e17089f6705c8256c1606f776b7da2cf60af56aad55a9d4aa34ea4d22773a9cce2692e95ca24d0c7db69aed66ab51a6d263af170b057ab12e874320d047f3e1ecf06d3618c4822daed35baad0e7f3192be5b2d55cacd5ea94f9ecce652f94c9e4b248d45a2711854220afc7bb6db2c257261289145a0365afd5ea73599cb6571386b1d76832c91485fefa7cb719eb3502791e883a9c03d90a651a79318a41e02fd76b418cc1595d237184992b6c541a8545cbe0e09437a7b85127d1f77aa8dc2a4e26d03a8ce1f8d26205800f2e2c1dfaef6bb35623d0d7b32156994713878207f258d431295846c1fcf67632383b0c818b7399c94a11772fcb85b3e8148055453747797c8e32f3362c99cee535eda6cb4ba2cd6612a91c8208e06fb6198bb5c820bc4652284e86f1f8e74794c7deadd4385bc1bccb58ab5509234198be2b1350a2ef2b23443a2fd9ec434a75a395c71d020389203]
def n44j:Code:=K 1069 0x1eea4fef264e4c8495fc99393279327264f9327264f264c9f264e4c9e4c9c991dbf9319393279327264f264e4c7c924c78f3d131c35a1563fdc993c99306c94afa89267cb2493fab20e1f816f9327264f26327c993931c3b75428e1f718f1f115519e23f1158fe12ec9c993c993932397c4c63c47fd121aa7193a58a9f79326322b89e173914 2048 372 [0x2985189e13122841c808fd1da340630c11645d08d9181261285f01c8cd1fc1a8150d212400c3205c02e3c45a04a06cd39702884f88f8ef1541b81547087c2704d8813506703f0520970a033c7c8db13c711832fc5dcb59662b0478868f61902ac4c88e09c0f0100fe12c1a81887901b1f8b0c778bc1781c0760060381b01f33c6748c8320191a63dc4114a0000846416e044770bf0b816c454470fa154204278fa3741d997322630bcc4e0ef09a2c45386f0ac9b05917a14e1ac2908d108b49652965149a93025448c901041c037c6c0cc1762e4520a10e81bc1f839346650c797a2dc50c858f01bc32c588ad150248340660be0ac1314222e3c8b247a0691586881d05e6ccd881a8f3128538b400d0c61800284108631c5c8671523588989a168390e51c6474788c08c010a3a82d0e2694c981309e02633c408790f42b8078d51742c4361200661107a8a512e1a1021d64de2b8ec8ab124109802fe5f4bc1752e6588af95b29451c9f92d22a4408790e2123cc720e119a3285d0a9146180260058762980c02904e470830c916c234b896d1871cc358458e514042c2d12a0a0a846e1082d63083e85e0c21743f8b2144b94718df0e07345f1d00cc280e709a1ce3106101e05216445874174a69121ea3145108c07a08c7a0ea0cb1da2d89a0c80280b0370740b2328e98d91122184384818a3a46828040c800c408811c7c012,0x6da118488990e61280813a6c0d71ac34c690d11a0336638c698b314620c398530827e288ce0ac05e2404188c608c097b2ec5bcb41672c0578ad1562aa54ca915129c524a413b2744e49c13425c4ac941262183ec6d0d71ac3546a0d31a431c5e0b81602bc5609710e218418820fe1f03d8780da1b0318240446d4da1ad354684cf9983245f0b616a2b8564ab95429e4f49993225e4a4939252484688b113222428841051f83dc6d8d91841500242a15c2604a091116200d91af3566a4cd19932c654c49862c6574a092c2444847f8fa1f2370678b3140278478880ea1c00f190]
def n44g:Nat × PackedIx:=PX 256 96 65536 128 [0x7206004f541300054b54544b01100d0d13544b4f066969064b06080a07191001130706147900737308130b0b4b0700070113010a9090727208001300107906720713000319196767010613100a0152520006074b4b13010010130600130100014949134b03004f4f06010301035e190601035e03030654005e5e06030619340b797900540b3469690e0e340154010154626201340a0a0801343404040808100007060010010813134b4b07070607050510100654540603030000545401010606]
def n44m:=MX 438 1355 512 227 [0x201001db0402000db0180c54031536c100804020100804021b603018a806db150a806036d8964b25ed8a8542a6d8060301ed80c07036d80a05028140bb60804020100804021b60984c27b6080402010080436c062a1500c06db0180fb6080036c06030180db62a018a9b6040076c01008040201db0000000006d80c542a6d80c54031536c1309ed820100804021b60381c0db62a1500db6031500db62592f6c0703ed8a806031536c05028140bb60381b6c100804021b603150a806db0180c54db1500c06db0000000db0402010db0140a05db0140bb6008040201db04021b62a01b6c062a6d80c06036d80603db00001b62a1536c01008076c0100ed80c06,0x6d81c0edb150a8542a6d8a8062a1536c012a6d8964b2592f6c011a6d80c06031500db600950a801db01c0c07030180c54db0100804db15003b63118b6c341a0076c3400ed81c0e0703b6c070301f6c06038180e060301b6c34058d36c011a0d36c070381f6c070301c0db6030180c06036d81001040076c06038180e06036d81001046d8140adb018a8062a1500db6030180c54031536c00000000000db00411b6030180c54db00402010080403b6070381db60301c0c07030180c54db0d0163405ed80010006d8a8062a01b6c062a018a854db02c680bdb04c261309ed80c0703ed86834db004683400ed80804db0041001db02011b60301c0e06db00021b6,0x178bdb6038180c062a018a9b60301c0c06031500db6031500c542a0180db6030500c19030180db62a15003b60181b6c06038180c062a6d80c542a0180c0703ed80c19036d802542a6d82000000436c19036d81634db0180c54031500db6038180e060301b6c08008200208db018a854031500c062a6d81634058d36c34058d0163405ed8f279db15001b60800021b603018a854036d8a806031500db60301c0c07036d80e06038180db6038180db603150a8060301f6c030180c07b61a02f6c060301f6c05028140a0502ed826130984c27b62a018a854036d80c06031500c54036d8d269db0180e0603018a8062a6d80e06038180c062a01b6c0b1a02c680b,0x6d80c030181b6c05028140a05028176c032f17807b60080c07b60080402010080403b6030676c5e01ed80c062a018a8062a1536c062a018a8062a1500db60180c0db62a1500c54db0041001046d80e070381b6c0300ed802341a00469b62a1500c54036d80c03018180db62a1500c5403018a9b603150a8062a0180db60301c0c06db0d01634058d36c032f6d8060300ed8a8062a018a9b60301c0c07db0180c070381b6c10000036c0a0502b6c0603150a9b6040041001040076c010180c03b60004021b6031500c06db0180603db1500c5403150a9b6031500c062a6d80c54031500db60181807b6030180e07db01807b6001536c5403018a8062a1500db6,0x200208db1500c5403150a806db13c9fb60180c060301ed802012a15003b60301828060c8180c06db0040db6030640c06db00407b600804a9b61a0d069b62a00403b63c9e4f3b603018a8062a018a9b6038180c062a6d80c03018180c0703ed80c060301c0c070301b6c060c8180c06db178065e01ed800542a0036c100004001b631188c5b6031500c54031536c07030180c54036d828060c8180c06db0180e060301b6c00000436c06031500c542a01b6c040201009b6030180c54031500c54db150a8060301c0fb603150a8060301c0e06db1500c542a0180db6030500c190301b6c062a1500c54db0041001040076c5403018a8062a1536c542a0180c07,0xdb0180c14030640c06db0180c070301c0c06db04c21b60300c06060301f6c0603018a854036d868011a6d80006db12493b60084f6c5403150a8060301c0fb6038180c062a018a806db0180603030180e07036d80c06038180e060301b6c01006d800542a6d8a806031500c54db0d068011a6d826130984c2613db0201001046d8a854030180e07036d80c542a0180c06036d8a854006d89613db00007b60381c0e07036d806030301b6c062a018a854030180fb603018a8062a1536c54031500c062a6d80c542a018a806db0180e070381c0db62a1500c540301b6c062a018a8062a1536c100800021b6058d01634058d017b6040041001]
def n44a:Code:=K 513 0x1fee07c8d4c7a1c68da8f91a9c1de8a9c62d52a9c9ec98d2c2f87586c6c98d58f62c1ff4690d68ec351a71f0b24df926338932f4724cc7a3f0a64be26349d5168 2048 372 [0x430592bc220470f204e69c7a8b63e02442902527e1945a19c05c2b09f17d1e420cc19011ae1981c9d40d40243702b2ee3b0498b10a25144c05d42613c3f1541b8154a613801c0c89b8f710e68c5384c1fa79ca08ff460714f08a804018cf62c21aa5885e0710aa3ac5e0a41cc3900e0ed1008c8320190ea6a43514a2dc0888a8770c67a00636d0f03e840006156228dda2320c338778ad1568cd1791d1c09b0598e51a02984f08d0ac5ec61a2510680c4b8912b8b24bc9a00d0054c99372468e8a703535a73ca30040221188916847478c980b430016cf291010a1a4f18dc15c0480d0f41621b4252043ac9b8eca10084f51d337a2980c04b3705c4b68c39d31383584585d11042895a2938250c4d121084348300282127ccb807d18a2ec3d3750b45ac979021465b8e6017090280008e25c8740e709a0cc30cac01f3e82e8163763d2744848df1283289a0c80ea5ac778580141bc571d319c0085484108a2c862]
def n44d3:=F Wd 550 ((U 1024 51 [0x871df764fe89a1c750f01562685de67904f899923f84389d9b104340b626891e44c22785de40b4218999b1042d07a2685dfc7be2785dd418c1d]).take 46)
def n44x3:=(B n44d3)
def n44d4_0:=F Wd 550 (Y n44w 566 1024 [0x15ee6a45ee7a207555b9bc1c551c0ec306154a4e5f8a42205d55a1fa132abdc0ec35af5397c8f211024aa21e79f4a042ab59f5902f97c844cd00eaad3e411c035,0x642209154210f26b134c6355fcc4354411aab7328b3187be87d7741f60b21f68821556e4b707945ee5001f556e6f5ef0900f2ab71da5f5ee6c25ee665557b994,0xab77c8ebdca30c10ad0eed4d7012fe2bfe23b96ff8843590bfc52010bf9c80c5512b762042e72010882b553c4be1217f2f090897bc02c50a155b804709d55f3,0xea234d6269f20c6aa11934d67790847502381d7b8ed65ee66dd57b999355ee0f5f71d35bee6c95459c0e34b3830fb61ab2f4135ef091c43557a68ac79c8])
def n44d4_1:=F Wd 550 ((U 1024 51 [0x1984c0f089a1c7f1ef8a21c765d43f8b489a007cde48a200791634d62785dd44d51926626801d4661302562685dd44d51724a2685dd466d3589e077519b4c091,0x1ef89e177f1ef7aa278921a7bde489e0077dd966e27871ef77d9889e17799d464a2785de67919189e24791e34c0fe89a177fa2985dfa7522885dd46e228871d4,0x2177f1f9]).take 105)
def n44d4:=(n44d4_0 ++ n44d4_1)
def n44x4:=(I 64 (B n44d4_0) (B n44d4_1))
def n44d5_0:=F Wd 550 (Y n44w 566 1024 [0x1befc52112f7063c6ef93afda266807556ef02100caadcdf705bc386bde1c390bdde0102808aadc1330957b0827c8bdc1311c03556e6526bdcdf7dcca30c025,0xfe3c314be7c92112f73e77f9c844162af7e72f9c84411aaf7f1226681255690f3ee083f84d742f09c802155b9bee0b78625eef03bd57bc3148582df8afbbcef5,0x1dc525fd1325971e764fc65eb1e9a284bfa124bc918f2f63a52b2de9889df7848f7df0c57df096fb1fda90bde3e3507f2dc5277ddf23df73f15db5f8f249cb67,0xeef0212c87df4beee98826557bbd8e49aaf778122abdf3e411d7b994b9c0fb61af107f2])
def n44d5_1:=F Wd 550 (Y n44w 566 1024 [0x7e688165571fc27217bc7f9a205555b942f9ae85e13900a2ab7193e6bdde0425b2784e4026aadc6496e36befb997abee0752fbba230b7d0fd31135eef091c125,0x1cdf7dde1897b9befbbc386bd41e96e249a86bdcdf7dcca5f77cb7280c35e65259409c8582cc6a0fe5b949df731bbf15f27fc784e42205d55b994b820fe135e87,0x9cdba459cfda20755408fc8f8d62b9fc5211334a381d49ace65186b38a4ee73f12259fc4899a06155a43cfb82cc6a0f29705940bee50926b41ef96f2499f4abd,0x9c1e536bdcdf7394d803eaadc96e2237ace3b4bf7399955b9cca6d7b8dcde0b])
def n44d5_2:=F Wd 550 (Y n44w 566 1024 [0x3bbc17bc2404caad68daf984aaadcdf35ef09c80915448792dc1efb899b0a6b3be631aaf784c43559e3fcd1046aa3994dac87db008555b92dcc1ef59cca6c1f5,0xe1a6fc57fc784c43590bddf8afb3fe3c272010bddf30c55128e327cd67781097bc2621aaf77cc10162a8ede2042f74c10882b556f090142ab76102f705204eaa,0x235721ddadcd608e48134c6c04bbee73c6b12f77e23b95626e9984abd6992d2839df4e0c79239cd6250d7a78f31855703aced33078ff2397a91c52773be47b9c,0x1d6d6f9af77df7786259ca6d860856f09c80c5542687b89af0aeb826992dc447dc11c52e714])
def n44d5_3:=F Wd 550 (Y n44w 566 1024 [0x15e9cc352b0d5b9946189caadcc1c8e327dce65eae7a9e075cca5c42185f7fa31ee26049166b39be475b4de18965930778109678e1318556260988eb399461c8,0x2b4aace65167559cca2ccab399459556732834b74703dce3b5ae7336eb7399b65b9c7557ee73326b738eaac8e0f48e3a6b239b25536b2b51e5cc781c1663c0f3,0x20421955426e6b89b826b3be7c831aa84dcd72c9befb9d1509ac4d3e459d3e48408ea2b51e2cc781d7a7063c0f9608e0be8b82f8ae4b71e55d7dcce62a8b3994,0x270d74c4132aadde1c326155a77812aaaddfd17bbfa02f77f463acedf4c47b4adde17ddec7f688e550939eb734c6a556ef])
def n44d5_4:=F Wd 550 (Y n44w 566 1024 [0xccc2551d841330555bbfa5e075de132e955ad379feab243c9176577dc4cd8571087a599d5f09af5a6fc5c8ad80d77870d443edf459dbe88caaf4e0c7ba620995,0x196b46d6f5e9c18f328b04d37862569c64be9cdebd3bd585589b8d77174b7398bf73bf0816778121095bbc311dcaadde0423b554778108d15569de4231d5426e6,0xacc61e4438d74beee8c7beee88cae217b888d49356e6fbee65267daa890f3e67d2ab737dc16f099f2aa05bc267c2ab7784cf7556ef099ecaad39be4756b4c,0x43dce0c3c8e3aaaa6d62690f2e26ad71ee0840f7318776afa1dda909aecaeb9e3b27dc464d857dc1e52ee83bb5bb921fa72b781d77a68a0b1370250ab3bc1255,0x1747ac])
def n44d5_5:=F Wd 550 (Y n44w 566 1024 [0x1d68dade7faa84d21e2cf463c0eb3d6e07cb137192fad31b57dc7ad65a83c1ef5ee2235ce327e12c11c0f7047ac6b4c96e37307afb99935516703a8353])
def n44d5:=((n44d5_0 ++ (n44d5_1 ++ n44d5_2)) ++ (n44d5_3 ++ (n44d5_4 ++ n44d5_5)))
def n44x5:=(I 192 (I 64 (B n44d5_0) (I 64 (B n44d5_1) (B n44d5_2))) (I 64 (B n44d5_3) (I 64 (B n44d5_4) (B n44d5_5))))
def n44d6_0:=F Wd 550 (Y n44w 566 1024 [0xbadfbc4896673bf6899a01d54737eefb398f7c9d6fd870d677ec020501155bb082fbbc092fb82926bdde13e400d547329b9ace6f91cca6d86012a8efd870c005,0xef9a20b157b9be5bbc277de139011aacfef12266812556bd2bbe6072ab7780efbbc26052a8c79949812aa741ff61302154737eefb398f7c9d6fd8625ece63df2,0x773e5bfd25b9f8dfe812d478124b7f1be0c79df784f9242f731adadf238a6e5b9e12dde493beef91cfdcb77862beef9f25f67fc6d1e1390897bbc277de13917d,0x777f49966abdde1c359dbe98826557bbc2fbbe5bbc18fed2f7784c4759cca6d86b])
def n44d6_1:=F Wd 550 (Y n44w 566 1024 [0x85f737cb77f424beef2463df77b1d295beec10fbe92dd8ddd031135eef0c4bdde1330957bbc265d2af77b1e65caaf737cb77f496fc2096f02496ef63cf90125,0xef1f784c15551ca17eefb3ed0b784c14556b26f09826aadc41efbee652e703a9bbeefe8992df43e378f3ea0e7d649f5b5b1b9c45f96cfb99496ef50d65bbd345,0x6e77e0e5360c35e6f9651bc27217b398f31b3ee6f93aa1a67e0e5372dde13b9c9cefde244bddf308d417551cca6ee630f8d9f43ef93a0ffb09ac87fdcd102caa,0x139bf773bf61c35ee696e09a86b39be47329b])
def n44d6_2:=F Wd 550 (Y n44w 566 1024 [0x1bee6fc2bece63cd2dcdea5dd507acca6ee0a70593ea0f7cb77e14b6731ec6ef524ea83d653617d9f737cb778125f737cb778524d6737eee77ec312f77cf90175,0x77784f9019551cca5c87f93accd2c8ce73281775bc12f59add6f03f556778625bade132e15677870d6ebc2721673e473c2773be477862440c2a8166367dc41ef,0x1dcd6737eefa6731ef91cd02ec386b39be47329b61840aa3983983dfb59cdfb007d547307111bf6b339cdfb007555a7063c699cc7be4e8fef1226695bbc0926b,0x1d3be773be7211046aa3994])
def n44d6_3:=F Wd 550 (Y n44w 566 1024 [0xa256b4c69cdf72c9be477a72a1359cdf390b3be7211058aa3b7304220ad5426e9a20a955bbc1676c290275509b9bee737e15cf1f785cef048566b39be720235,0x235aaf4e0c79239cd49a1cdcee7306739b78ae73731b1543590fb9c217b41cc349cb6b7c8e4ed37848ef249df683be477862b9df3e490bddf2dde13b9dfbc408,0xef81dcef1ab9ccfac9d1cc3a693c46b4404a77eee08ef91de341897a77e23bd5677ef11dcabd3be6612ac4d9f5a6f9df4efc5c8bd3831efe1af4ef98daab3b73,0x1d6980471f543431e34ce63cc696d6fb9])
def n44d6_4:=F Wd 550 (Y n44w 566 1024 [0x139fcd5ce7c0ee73c6ae210f274d33071118889487f93a38a6efa77a86b70473009a6f91cf1a0b89ba926b31ef3f157a7063de79aaf4ef91d7a7063c909bbf122,0x13c7969c41cb4e0c61e5a71b5231bacb2865771aa3e377ac02698d81571ad331a78f8d283c6978571aef2e04d9f5a36b7dc4dd857d3831e4b4e0c78d3398f3297,0x4ef0988eb3bc05055ef09886b21463cf9880aa3994dcc3f551cca6d861eaa8ef4e5426b1304e406eaa3bf773bf618810ad83577cc2f5509b8d6980470d0c792d,0x1747c265c2ace6f9f22cef0e1acef098aeab])
def n44d6_5:=F Wd 550 (Y n44w 566 1024 [0x3bd4ed273c79cb26c6749707388b839c05f93a2cd2c84d852397a919ce652477a6ca17747c12f5b9cde4973bc1245b8982926b747c0fd559de123af683bc3148,0x3a6731e652e56b30703ed82ce07db9ace6ddced8286c351cca6d86272a8e6fd89aaa3994db0c4a551cca6d8624aa8e20f7df683994b921e0f1f05930685851e7,0xcd7a704cc2559d8413e4842b4e6fb89b826b3be7c8bd38270811d426e09f20a6aad3831e6f5e9c18f328b2b592381f5dd1cc1c795748e673154daf4ce63cdf7,0x3a70124c615518f14b98c3cb4f1fe463c502e63c0a4])
def n44d6_6:=F Wd 550 (Y n44w 566 1024 [0x58fed11caa3bf7886c5569cdf7d399498d4aa3187098c8aad39befa7784c635569c41ebe941e0be9cd2d380926b39b773b61896736ee76c386a1ab4f1f04c615,0xaf4e0c7bee77c0c17a7063df73be07a192caa39bf6b3bf7d1663df73bc6ae77efa02cc7bee778d5cefdf4b9de340c7f694737ed626e0c7bc090551dfb0b9dfb,0x3bc26552ab4e0c79bd677efa2c11c7d18f1a6731e6fb9deb9adcef5bd6e778d5e0353bf61c351dfbe8b3b7d3104caa8efd870c985518f7812eaa39bf6b3bf603,0x4e6fc2b89ab5a5ad272439cf1f63733cbf2136105f4efd0e6bd3bc312f4ef021722b4ef09964aad])
def n44d6_7:=F Wd 550 (Y n44w 566 1024 [0xb26f0212b4ef0c477aa8efd8623b955a737dc4dc1330955a7784cc15569dfa1ccc0551ca6efa7063f09976aa747334a132e1550dac7bc265aaab5a604dcdf3e4,0x2a3994dccf45569de123ab4e0c79bd6d0e6fb9cca6d677ec06b3bf7d1626e35a6011c7d50d0c78d3398f31a5b5bee77ae6b73be0773bc6aee9a6fd862569c69,0x6e084c09b9a5b9d1591d03018524d4e8e669416e8ef04bd4fd55023bc0fc551cdf23994dccfb551cdfbbbadfb099f2aa75bf6133e15477ec267baa8efd84cf65,0xec26bbf435eef04655663d2386a443edf4b9c352386ba05cedf463dcedf4465710b137022cab13735ce2236efa7063d23a0603])
def n44d6_8:=F Wd 550 (Y n44w 566 1024 [0x72835774207910eed691c1e5377d3bd405b9df849ca82c4dcdf7d3994be9de03b89ab5a459363733cbe048bddfd2fbbfa031d7a778250ab137024eab31e7e873,0x164c6bbcb8d68dac6976574b73a4b2dcceafdc11cccadc4dcd2dce8ac8b26fc2b95a8f2463c0f204702507ad9c11cca5f4f1f320b7394e6ae732903b90ff2339c,0x98c3dc4d21c84d7e1642687d713026e6bd6fa48792d2b5c79023888968fa31e0c781e40947c02deb1042e0134c1eb67d51e7d69981378f8d9f71118dcc1e04d,0x273326aa6d7a737a86abd3bc069faac4])
def n44d6_9:=F Wd 550 (Y n44w 566 1024 [0x63cb98f03dc49cf5b804707a31e4b4e20e5a6731e07ca2ce65186559cca734b399481ace6506967a381f5e2153942fbba381e4e8f53c44b434398339cc1e5373,0xe5cc781efa7192fa7063ca15cf5b8d51f1bbd635a636045c697c1725b888909b88396e60e5a71925ad31a71b5bd663ccccaac4dcd84b31e7b28abd3997a595a,0x1d243])
def n44d6:=(((n44d6_0 ++ n44d6_1) ++ (n44d6_2 ++ (n44d6_3 ++ n44d6_4))) ++ ((n44d6_5 ++ n44d6_6) ++ (n44d6_7 ++ (n44d6_8 ++ n44d6_9))))
def n44x6:=(I 320 (I 128 (I 64 (B n44d6_0) (B n44d6_1)) (I 64 (B n44d6_2) (I 64 (B n44d6_3) (B n44d6_4)))) (I 128 (I 64 (B n44d6_5) (B n44d6_6)) (I 64 (B n44d6_7) (I 64 (B n44d6_8) (B n44d6_9)))))
def n44d7_0:=F Wd 550 (Y n44w 566 1024 [0x4e653773bf603b98f37c8ef5cd6477c0c26b39b723b61350d663df34404aa8efd86259dfbc48807551dfb0e1808aadde173b6149300d5408ef09acc7be688015,0x1dfb91dfb063fb4bd9f68de1390bddf239fb96efc1cfd84ee77ee477ec3122049547784c0f551de13035547784c0c551de1302d5477ec0773bf6130295463cdf7,0x6e0a7dcd8d7417e5bbf0a443fe0d07329b96efe817dde0497ddf2dde0c7b9dbe923b783b7d03117dde149359dfb0c4bdde13e45eef09952ab3bf61c359dfb0b9,0x13939a0e6fdc8efd84d102eaa3410fbf6130595468342dfb09828aadcdf73994ddf77f4])
def n44d7_1:=F Wd 550 (Y n44w 566 1024 [0x1de173bc2926b3bc2654aacef91de13440c2ab6731e6fbbacdf239b0737a9bbece639f6831e6f93aa1d66fc1d39dea6c2e737ee477ec2926b39b723b61350c175,0x19cc7be421db9dcedce10882a551dfb009d55a737df4ef09acef09c808d55a6731e6f9844aa3bf61c308154673bf7891334addf2fadfb09832aa39bee0a87539c,0x786b3bf731b1567306739b073f723b61350d673f723b7493b9dfbc50859dfb14557b41df2d4d1de1390b3bf723bf6130422569de1359de1390bd3be6882c5569,0x74ce63f0995cabd3398f7cca9559dfb])
def n44d7_2:=F Wd 550 (Y n44w 566 1024 [0x19cc7be421dba49acefd9f8ab3bf67aaacefd9e6abd3831efb9cc3aa04a3ea868672b539cdfbbe99cc7be4e8efd86259dfb996cabd3be5a7784f91677ee658aa2,0x25d65df2398339cca48ad663d7773bf603b9dfbe97d3398f3026cfad270467fa4d3431cfa6831e4fa5b5be477ae6b23be0723bc6a4e8e4ee9a6fd85f4ef24be9,0x1754094343395acc10f82ec2e0bacb8d1e774d278056788d688656851e8dea88154ced0e4e43ce5de59cd0a7])
def n44d7_3:=F Wd 550 (Y n44w 566 1024 [0xf84c2f551dfb985caad3831e484dc6b4c0238faa1a18f1a6731e634b6b48e7217efa77e15f4ce63dec7adcef6196e77ae6b73be0773bd6a5b9deb22dcef1a9a2,0x1b9de149359de13e459de132a56428e60e6fddcc7bc26202a8efd84c3f551dfb0987caa39fb9874aa13704c38551de13901baa8ef0986aaa3bf730c155a77df4e,0x3b5e9c18f7dcad697d19ce6fd82ced80a6a28aa8e6fb9cca6d6737c8e65360c356d0737dc13a381271367d4d1cdf23bf0a477b1cb23bd3950b9de04973bc1215,0x13b7d2e76c262a2a84dd2d1f6c26bd3bc27c829aa8e6f])
def n44d7_4:=F Wd 550 (Y n44w 566 1024 [0xc7b0740f1f46839b783b603091dbd0e926b3bf61897a7784f91677ec2e77ef43259610ad3831efbfd5105a99ce6fddf4ce63de131615463de1315955a7784c47,0xe34ce63cd2339cdcd48e53617339cdb91db0a49a86a3bf6131815463cfb9cca6ee63cf969d85221f60e653723b69f285f4ef024b9db049d6e736e476c072d339,0x5477ec2637aa8ed84c6e5519ce6fddcd0737ec26362a8e6ddced84c69551db0a498d0aa13704c675518f0524c645569c18f35ce6e6ae673994ddced80efa7063,0x13bf6c7f69425077ec090556d07784c705])
def n44d7_5:=F Wd 550 (Y n44w 566 1024 [0x66b3bf6188ae551dfb09954aad3398f37dc11df23bc682654aa8e6fdaf4e0c7beeea8fa339cdfb059dfb02b9786a3bf60b3bf7a192caa3bf61c32515477ec3da,0x7f6132ed5409d1de132e15426ce63de132d955a737dc4d9f4ad4fa5937c8efc20b9de0497d3bc1225be9de0902cf915a6731ef09962aad3bc092657aab4ef024,0x133887360e745761493502747781faaa7477ec0fc551cdfb5e9c18f7ddd50251f54343395a9ce6fd862569de133095463f0997eaada0ef09978aa339cdfbb99ce,0x2218f4b4ce63ce2ac8119fe8c73e9a0c79be477ae6b23bc6a4e849e0c5])
def n44d7_6:=F Wd 550 (Y n44w 566 1024 [0xc7bee77c0eff54426a6739bf773bf603be99cc7be477c0c343598f78234ab3bf608caacec1dfbe9885e9de08b2af4ce63cdf710e6ddced80ee77efa5c4dc1493,0xfdc4d9f4ad4fa727d3c7de048b31efb9de35739bf773bf7d2e63df23bc6a477efa031d6737eefa6731ef90876c12755e9de090aace65377d3398f3c12055e9c1,0x9e8d056b27381f29bbe9dea22df4ef50d6e63dea12df4ce63df23be0603be9de9cadf683bd385b98f7c8ef1ae80b04e8ef04bd56737eee26ce63de096aaf4e6,0x139a25f93a3999593a33ba4d089a])
def n44d7_7:=F Wd 550 (Y n44w 566 1024 [0x5d6f53ba693c44b4442b4422a67fa2fdace5f759cbecb3e8f41e934a3a69a1c9cbdcb39a0e222739839e2254d7d1a0e079cbc0b39779678854d0b60e6b17f613,0xfb2eb7d3831e34ce63cd2d3418f37a97fa339cdec32dfe8ef5b56e737f357fa339cdf03bfd19ce6f5a96e7378d5f475ac0843e93a21f10eae8f3e8ff53ba51e7,0x131d0b06375974b73a2b2fa339cce42cb4e71165a7386b231e70565a6731e6fd65b41cd7ac8e6b565b41cd1acb733cbf704e8e6696e26e969cdf857fa31e])
def n44d7_8:=F Wd 550 (Y n44w 566 1024 [0xe01446a71a4878d2fc2e21b59f479e235a21b5a2155a147a2105a37aa1a18f1f45f25c09b382398d3c7c697a571a67d3883c699cc61f1a5931a5b58d342de13,0x5995b9cdeca2ddd502507a3395acc1c0f94daf4e0c7bee77c0c06b31efb9de35d1677ed315589ab5ae56a3c918c3c8109887d747c68fb8d51f1bbd636095c6b4,0x9cdf0359cdeb52ace6f1a59ca14b479cf5428f46f5434a20453982f62e0e22305e75c1cc1e0e07c1ca1691ccd62fdce6])
def n44d7_9:=F Wd 550 (Y n44w 566 1024 [0x95a8f2e26e011c446b47d18f25a5e95969c41eb9cce42df4e0c79bf5f5e9cdf84bd3831e6be99cc79bd459cdec32ace6f5cd56737f353])
def n44d7:=(((n44d7_0 ++ n44d7_1) ++ (n44d7_2 ++ (n44d7_3 ++ n44d7_4))) ++ ((n44d7_5 ++ n44d7_6) ++ (n44d7_7 ++ (n44d7_8 ++ n44d7_9))))
def n44x7:=(I 320 (I 128 (I 64 (B n44d7_0) (B n44d7_1)) (I 64 (B n44d7_2) (I 64 (B n44d7_3) (B n44d7_4)))) (I 128 (I 64 (B n44d7_5) (B n44d7_6)) (I 64 (B n44d7_7) (I 64 (B n44d7_8) (B n44d7_9)))))
def n44d8_0:=F Wd 550 (Y n44w 566 1024 [0xec1cdfb09aced84c53559dfb9a204154737eee63df22b541cdfb09acefd84cae559dfb09c21677ee68809551dfb0980aaa3bf61300d54e8efd84d677ee688015,0x1fd84c17551cdfbb9dfbe97d9cc7be4778d49d50737ee477efa05cefdc8efd831ee77ec2926b3bf6132a55677ee477ec268812551dfb09822aa39bf7731ef915a,0x1341dfb0995cab3bf732a55677ee477ec270859dfb98a6ab3bf730e15128efdcd1054aa39bf730895477ee6881a551dfb09832aa3398f784c18551cdfbb9a0e6,0x277b1eb23bd8d5ddf4ce63df2393ba4d089afa4d343415aa0e6fd85cefda40b73bf749359dfbb9dfb0c4b3bf72])
def n44d8_1:=F Wd 550 (Y n44w 566 1024 [0xd07784e42be93477ec26202a8efd84c3a551cdfbbe99cc7be421d8fa341cdfb09aced84e101c2ab4e0c7bee730ea8128faa1a19cad4e7360e715707342bfb9a2,0x1fd80c2e77ee477ec343b9db0a49c21477eee77ec262c2a8e6fddf4ce63df210ec7d1a0e6fc1cc6aec26b3b613840a6aa3bf6028aa8efd84c47551dfb09884aad,0xefd870d477ec26342ab4ef098ceaafa4d1dfb098ccaa31ef098c8aa39a4737eee6739b06839bf61350d4737eee77ec077d3398f7c8ef81c8ad6c7d1a0e6fdc8e,0x9cdfbbe99cc7be4e8efd84ca9551])
def n44d8_2:=F Wd 550 (Y n44w 566 1024 [0x2149351dfb0c4a3bf6132fd5477ec265baa844d1dfb0996caad3bc27c8a3415adfb09962aa31ef09960aa39bf77d3398f7c8ef5cd42e7f60902dcefd8524cae5,0xb1d6682b5bf6093aacc7bc126559dfb048d56737eefa6731ef91dec32c8e4ff46839bf60902acefddcefd8686b39bf77d3398f7c843b0738ab8749afa341cdfb,0x77b2eb2339cd839bd4915ad8fa341cdec6aeee77ec0773bf69eadcefda6eb73bf7d2e77ed335059dfb04b9562268efd825aabd3bc091677ec12b559dfbb9dfb0,0x139cd5c1ce12e0e6fd70737cb839ae5c1cd5ae0e68570733cb8399c5f97d1])
def n44d8_3:=F Wd 550 (Y n44w 566 1024 [0xbaa21e5a347a2145a147a20f5a37aa20c5a20a5a2095a1a19cbfeb3fd15a9dd26843415ac9c879cd0a72ec2ce5d759cbacbb073a2b8fa4d1ce7ae0e7397f613,0x31e34ce63cd2d39d0591ce42cb4ce63ce2afdf4efc2b98f7b2cb7d3398f7b1ab73bd865b9deb9adcef81dcef5a96e778d5c42b5a4e849f479e255a2235a2235,0x44a3e8ce5ff59cad6691cce2ac8e6fd7ee7348e6f52e737b1abb59dfb01acefdf4589b8053827471a56b0ea8128fa3395a])
def n44d8_4:=F Wd 550 ((U 1024 51 [0x85e008aa007cdef7519b89e238b220801ef7519b588fe]).take 18)
def n44d8:=((n44d8_0 ++ n44d8_1) ++ (n44d8_2 ++ (n44d8_3 ++ n44d8_4)))
def n44x8:=(I 128 (I 64 (B n44d8_0) (B n44d8_1)) (I 64 (B n44d8_2) (I 64 (B n44d8_3) (B n44d8_4))))
def n44d9:=F Wd 550 (Y n44w 566 1024 [0x1f91dec6aec1677ec120559dfb0a49a8efd84cae551dfb09952aa3bf6138428efd84c53551dfb09870aa3bf773bf61344a3bf6130495477ec26082a8efd84c095,0x9cdfb5e9c18f7ddd50251f4672b539cd839c55])
def n44x9:=(B n44d9)
def n44d10:=F Wd 550 ((U 1024 51 [0x801d466d624c0fe]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L:Lo n44R n44T 11:=by
  have f3:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 2) rfl rfl
  have q3:L n44T 3 n44d3:=(f3 n44d3 (U 2 512 []) (by decide +kernel))
  have e3:10 = n44d3.length:=by decide +kernel
  have f4:=S n44cfg (nx:=n44x3) q3 e3 rfl
  have q4:L n44T 4 n44d4:=(A (f4 n44d4_0 (U 512 56 [0xdb0c37dbfdf6f77bbcdc929204adc129e70d0357771bb480c061b8306f375badceeb73b8db6dc7cf6deef0a923]) (by decide +kernel)) (f4 n44d4_1 (U 512 56 [0x1b7df9837a60dd6f8c1bf]) (by decide +kernel)))
  have e4:85 = n44d4.length:=by decide +kernel
  have f5:=S n44cfg (nx:=n44x4) q4 e4 rfl
  have q5:L n44T 5 n44d5:=(A (A (f5 n44d5_0 (U 512 56 [0x74f7e81bb4877b7862e9f5920ab74ee8a8621a0d069b83d6de807a676e4687a1f0d06834a00d37123dbee1d2b600ee16ceb1a0d003b633ed8ce5a1f0fbd902,0x75efbf613df113f4aacdfdbefb6de913dbeedefa7d406de7a3cde6f36efceaa78eed55e555241ed402578681e0]) (by decide +kernel)) (A (f5 n44d5_1 (U 1024 51 [0x3524065705c121047150350d4350d4350d5c0701c01dc006fce913dc06fc7a150f31e85401806018722d45a168aa150f13ac543c4f1814626f6043c4626f869,0x1cc0f9cb005cb0f83e70c3e0f9c70f9c50f83e129c87184a0f9c5721c6714300f830124490f83e0f83e124491283e125c30f9c47102e70c366e090039b72ade2]) (by decide +kernel)) (f5 n44d5_2 (G 1056 n44g (Y n44j 438 2048 [0xa20c6b6ac10635b701444a224b395e75bce4fa2757e02040bf01d4f3abe81bc7e9d4f3a7e7a3e01a674bce7f9d0f3a3e73be1108f8f8737f8af5d1f0e679cdf,0x1d6d73f242763cf3f9d1e5f3a3bbe773ceefebf73c1daf44ecfa20831ada2763d13b7e74082ac068ab71104ebfab45c71dcee7738037d24adab0182889444ab,0x1379ef4e07c16b8ddf8d337ff1b1a7d0209192208276bce818113a04f079d1d6f44e9fa301d9f3a7e89dff3e7bf60794123282464773d1009dff3a04180ef7e78,0x184420f8777cf8793cef7a9122fa4f1faf7df4070fc98f1f9cef3c5e787e107c44230220ec3c034c7])) (by decide +kernel)))) (A (f5 n44d5_3 (U 1024 51 [0x48121f16f446121f1715e47c1d27a9f17c1ef2f5ee7a5ed7b1eb01048121eb7bc62004543c4f101830150891a4691a45415069188691a40a4dd373ac691a444,0x1fb0f5f93a4e90f9f80f83e7e03e0f8907d5d41a8017d0697d0491a46a005f37ca070c1d70c1b60c0340d0697cc341a4017f404005b60c83512043705f1]) (by decide +kernel)) (A (f5 n44d5_4 (U 1024 51 [0x3145fc12dfb435f8189fa189c4448616e92a00435604eb7fe02805827fceb7c83e800eb7e5f700c897d9fe189fd81df47fa061a830005fe204697f1b37e9fc,0x208811e912469005fe1500100404010040105980c63188040106218603145d180c6a001e3740697f4010c081819f37fdcb80c6d73c542b430]) (by decide +kernel)) (f5 n44d5_5 (U 1024 51 [0x68286015054825d51500110c541845418608002081190b819c27d60971e0642c62820627c6081685a1686816459811cc239ed43d0d7346a1a9ee12dea]) (by decide +kernel)))))
  have e5:337 = n44d5.length:=by decide +kernel
  have f6:=S n44cfg (nx:=n44x5) q5 e5 rfl
  have q6:L n44T 6 n44d6:=(A (A (A (f6 n44d6_0 (G 1056 n44g (Y n44j 438 2048 [0x1b41373e38b6ca82bb4716a165b60c71addcee773b8ddf8e1f4be96f0e2cade01b7871076583375e3883d66e3c4d79f9b7f7351feab99b6f517ea37ff9760c,0x78af1c4fe2c4715ea84f93a84fc652f39f15e90bc707ce17b1070fe4691166ffd78def9befe26fff8b86f3d7979ce27c978e3f1bef37dfc4de7f145210609baf,0x2bc723ce57f1397fc4e4f9b13af2f2f31c6107ce2bdf1caf8b28e57f138be71ff89c6f389e70bf8af1cbf5e5e638c20f9c7e94bc71fce1fca38fe707f8ca2e27,0x13f5f05ae47fe90bce8f8e20d6e323a1e7a7cf47c08f3d20f9cff9a7f88a3e46bac7abbebd7bd7ef514eaefdca75fbf7aad40a7dd0f70ba87bb89cdf8ce5ff15e,0x23d6acaca211089d0f44e9782757cead26e0572b8e9b92a7b7250f6e3a7e7dbceb5c4c8e979eaf3c5e74933d38f9d2f3a7e77bcedf9d0d3497e93fce8f9fcf,0x8274767c13a5e75fce8e8f8208301d220a52f45108846046044e913a59593ade7488441d0f04e97b72ba0571d37136ae4abeae4a3ff29d4f04ec79d1fd769e1f,0x2763cef7da34d46475bcebfc22110839ffd021076bcebdfad30884423e841f132ff404e9e94fe1076bd84cde757ced7fbf469a73f3a9e747d8d600603a04e91,0xa1027efb4eb1281e5fb759e0f1e4fde753d13d3e8d9ce8f9ddf80ee7a20fdf9d3f0564ed79d34b77cbf374074dddcecf9d1f44fdfb4a29d7cee7d9b4d7f68d3,0x1529e89edf80f67a209d3f8110542783087afe03c7f89413f7e250d70390874fedd703969e6f4fde763cf57c5d67419998f2f9e6fd679ff5d9ed3c9e77fcead84,0x61108fa107c84421597ab1f842aefe8077fe11088442211efd3a698442211f420f8acbd587c2156ff40f7e8d3561eac7cf87c034cdcf9eef3dfea33ce51de40,0x13f1f05ae6161fb87c3e387c3e30e1f0f8e7d2f12f07c3e2b4f39b3e7e7d3c80ad7ce37eab8f3c1f08844221108e8074d308])) (by decide +kernel)) (f6 n44d6_1 (G 1056 n44g (Y n44j 438 2048 [0x3afd7707f6d72e2f3c3f08844221108e8074d30884423e841f21108593fd035b31bbfd76a0747c7d617ac3f61eb081fcfb5c4c4f6dae587e7c3e0375eaf3ed69,0x1d84e78fddcee773b9dcfa4fbf87f603e7e632ac773b9dddd717bb9f4ae1fd7ebb8fbfc67d3d71f9ce3b9dce3b9dcfa47103e91c18c9eb8ee7739dddcee7d238,0x5c773b9c7d238773ba07d2383193d71dcee73bbe91c3b9ddafd7707f4ee7dae5d5fad9ad3cff6c038b573fdf139d3fa6cf37d61e5fb469ec273c9e7cbce869bd,0x1eefa57bfebf5dd19f9f3ddebd3d7b79ebf7ac3db599f48e2059594a2cfcee772cda7abe01c2277be9bd7893bbfacb40f4fa27f3ce8fafbdd75e24fdfebf75ae,0x1403f68e8556995083416cfda803c7403f313fbe39fff211fef7a59edf3bbe74fd17abffdea27b3ddcee771dcf7707f607d27e7cf7f98cab1dcee772f9f5f1eee,0x1d7e419eaf740ffaa19f7917505fa0af2e4545329f7ee81bcfc40be27dc5026daad32a10682d8fb502f8e07409e5c0ee40be26813c4ceb501ff41c0e80be9b,0x23a07fa90ab5db083a915794e5e4837f5eef3e082fde7563e83bbcb76a83bd047d554a1eaee82be50e9942af9e250f8af975413e83bf6419e86bde7e6e7920ef,0x281ebdc413eaf3a8fddb5d42bfb7779da6fde5da8827d7bbceb071b429f1b427e84be36aa11f8daa823d04f8fb210f1ea720b9aa09438281ff641fe827f5a08f,0x31b431e85ff6216fdb5dd75e76d776])) (by decide +kernel))) (A (f6 n44d6_2 (G 1056 n44g (Y n44j 438 2048 [0xa0cfd75d423ef2f3ddcd5dd077eef287bc4f5d425ef306a2ea1efd7c2d176ab50dfa087b90afa1dfee2eec863de6029a17f79831763686bd0cfc81ed177c10,0xa1ff421e883f5419faecf3aa13f7940f5eeee83bbca20fd90a7bcc1a94d107ebee1d042ab50c4a192684ab7643de83bd1efee41bfacc75da2ea0ff43dfaa1df,0x4844204781e111f909a92d86431117c321888fefcbf2d218d288fefcaaa41de3d5b220f1f61ea720d782514fc2aa90e7f7efdd06fa16f43ffdea443f01577,0xe2612101c4a0862611d2e9748e1d2e91e1d2386a27cdc7a889127a109de241436a08432190c86432fcb48634db636c6d8db1be6e3189c4a082189844213a224f,0xa27f453e73ff89c2fb4ce272d33fc98d9d0c2644713dbb9cd3fc453ea9c1f2e6ba5d2893dd28887874a26f44bed44933a6b36e8e91c0f1d0781e3a0e3cdd2e9,0x80d16fab71c7373737301b9b9ab459e8abdcd15f9fe2f5ce713d797ae75e5e5e684f73b427e3692b8ca445e8a7ce1fbebec31cdf5f5f5f58eb14e2791226becd,0x7889123e7346df0c86238fb4864891c57ae9cd1afa37ff8d73467e8d3cb7373455ee6e68bbdcdcec6d8d465f1bb1ae6e6e68c3d17fb9b9a2ef463ecd5b9ab73,0x37093a3e38de4c0743dedc247af8c4b5f03d3c55e2389bcf2d5d7f73f2fbdf111def4b6af11a5b])) (by decide +kernel)) (A (f6 n44d6_3 (G 1056 n44g (Y n44j 438 2048 [0x20b84dab959c27384ead108856260348deadc704fb2ac4d3f5580de128fbd8078ec0bd80fd47def0947be903e017efc0e23bf62d5d9e3ae5f1ed757507ea0be0,0x9d1d2f1a63d74b7e963ce924fea92bf887a773b965797be80bfa02d37f969c3e02fef95c4d83038ad148feac9b56dc4adab701709bf955cae0256c95b48deadc,0xa49f44275f0525ff759594e9e7494fce9108805287eb0229cfcead4a7e5b99df1b571abe1bfc374d33a7fe0b5fde5277a4df7b6aecf1d72f8ec269d7b927cf,0x4ebfcb0eb7da740b4e80736737691b38bf6889fed210c3486b768f95a256fb44afe883abe95fc69da27bf1e3a9f8c606e947d297b77ca74dcd3f62a0cf10678,0x1599baca59f94d4a94dcc34a5df44cf525cf052bfca449b72e60ab61e54a735dcd74b9e95be50ee4ecfe3181ba07fd869eb6e4b9fad3dfca3b1e96fc69a2e5f2,0x18e9ce74b92ffab4f1da79746e5ce71d8e9d4f2e73a78dab4f4f2e8ed3d3b9cb93079ceabd1cf52e26132639c4fb31d13a7a713a7afb4b11453411e3a09f1da,0xf669c4e9e9e9e9c4e5ddd317f779eef33783bc9d531feb0261f79e9b54444083352dea3d0e875307d48b22ce9b0341a0db7976027257a4bfe0d4c7f2e4c3f1d,0x14d3f68b4bd0a66f4271bd3fb4dd69a65f91c4e73e24c9e3cb24c9cf059955dfac1f577f4dc6e367cfa4dd2f7d1b2feb1b1b61c27d7d738b162a64b89bb31d,0x18dc9b45adef2e139dbfc6d36b57e1968e145eb19122de93f8d865a38515147c89099be6fc6c774b61c4f1b737373738ec7558ec763b2c4d3e58a68f733b8a67f,0x1a6d2b7a68f847d26e9796af97f2d6ffa4dd43218f95a422111b7c8f87c7c9f238ff688a7ed2d1347da269f44268f415e5a57f4d3e76bcb])) (by decide +kernel)) (f6 n44d6_4 (G 1056 n44g (Y n44j 438 2048 [0xfd26e97be5afe5fd4da0bffa4a61f9374bdf5a177488fd34fb115307dbbec8864591162dbbec56984420f87cf8f92649f0e6ee7b9ce6d7a4c93e49f8264132,0x5367f84c5377a2b4be55aee7740b25a64f2fe4e1f016bcbdf7d017f7df5553ed5162c5a6e371b3e7d26e97be8d97f58d8db0e13ebeb9c58b169b4b1ef91dbf,0x1d57d7ad4f79a2d87569fd406837a6c0d970341a0db8363b791ae206de6c69afe46b8813299be6f984d357fc9c3cb0e55efbef9377c7aa6df455fc5f2739359b,0x1a96f52dc116e087bd9b7b7b7a966ecd93133b9dd264c99373935ce4d264c993de4c99325d24c4c2766fb36fc409dbf102752dc4edf88419e4c967d3679dcfd60,0x373c1541273c179e0b932581d893273c1699f301f5abec1bd1aee6be781eab9c7b9ee71e48f26a93f499366fbf793ac979eef325e7593ac992f2893d367d426,0xd55035415552a554e6ba6ef4d1f2871bb9faa041fe4cf970973d377b717b49d56b7ca45312dfa699def2e092534c3bbe5b94c4dfed2b20c127e59cf1260b9ee7,0x5d36e276efafafafa8c58e2c58b16458b169b603e3d553ebe8f15cc58b147735d32aaaab9ee71e4d527e932471bb9faa044c1bfc37a9cae2ab9ee71e48fde4c9,0x2b3b26cf949a729a952ae137096937782b29a7e526efa6d1dfa69a02ffa4a5ef92bd74bdf7df7c837e9b4c5f4da04f2fe4e1e5c9269374bcbdf7df7dd36aade3,0xc324480a73495ebc9cfdcce905eb2ea5c0dd33597f0dda604dbff412609305cf73dcf264d5f49934db77d2531fc9ba5e603ff0dfe93f492269a69a0ef6b64d3,0x28a54f05981814891041491e740830230228f3d1499e89d22748d7aaa020773162c1c80a57ea5d1e8d7a8799bcf5d5af809ffc7d69f7f5b348910c86274fb4,0x6d72a0fed722e1cdb8e38e46e366f7dc71c61c73cc69a29dfc69b3020d70419a25c720c003e6889444a55f])) (by decide +kernel))))) (A (A (f6 n44d6_5 (G 1056 n44g (Y n44j 438 2048 [0x5c5971c72052272071c71c73cd99084c4a1b7130909acf17eb66712c7a7cf1ed6ccc333e5adf23c3f2cb4e8169d00e6ce6ed2d0e47da5a1d4218690d6ed1f2,0x1a93bfeb1c79990d6cccd5331e8fd6cce25af505e3dadc1e667acde6e3e971c71c262671cfe4e38e38e3d71cf341fee40967ed75ae0b2d1ee4c6a9f7c69b33e9,0xa9139aaa940a03d5acf57eb81c452dfdc98b47d67a7e2ec6283f1e4f3ef6d0416657380c0e244f45280820b9af80e02e5aed76b908484c4c24203c0664ffe3eb,0x47b5da80fed66713c7b9ae2eb90f33335acd69fdfb599c66c6223dac793d7eb66b59ad401f6b8e39b40e38733dc71c4713c0aaa711844213803d5b383b80a1c0,0x1884ea43c80a5bdc9edfb93dd6a01ecf40d08793133e9267d2967c989940facff2264edffc9dcf6b140793540b7a5bad993ffeb711707b58f0f6b66b75b32e8f,0x17356239901cdcd50a408d901cce74db21480a9ae3880e7db64d7365e95542fa8af5548f9014c79d21cce91221969224488c6464ce73484f2c4ea9014bfa427,0x9ca4bd4cf9014dfa3af75c84bd5c6fb931b60e7da89fb77360847d5c6e4c6d839a88fb773606b8e513e74435c6b94479d11e950fea89c6dd374c811b202a40,0x6deddcdcd830541ea7bd8020e60e71b8912c6c6dcdcd50fb9d8d0ae6eba21eef527e74488c14ffb060a83d4f7b00aeb9d7293f2029df535e40539e8bbdd7272f,0x13e46d846e366dfe36c1e6c6c6c8040b7b77360e6e6a87dcdcd8542010109fa9af4edea77cf7fa99f9325437b060c2371b60a7fcdb7a85f797944bea77c8040,0x18a25596a8ff5fdf2a6f5e5eba565c1ebfbe5dbff1f0f2fe547e5b8a8bdcba5ed6a97f8ebb4caafffb2d5179b9f832f5f64020214f8dc6e367c3e49931b607c,0x2e9268e58e561c43a44edc4d809ba49a397b24ce913f3ecf1027deb2e2cb70ec586efd517c19baf589fad537f70166e7d527a77f])) (by decide +kernel)) (f6 n44d6_6 (G 1056 n44g (Y n44j 438 2048 [0x31d8ec763ae9bf2739746e5ce74ead3ab4ead3c765ce74eac6d5a7a72046c80a901ce3b1d74c80e72e9f99739d3ab4ead3ab4f1d060329c19074593c7c097bfb,0x1911d8e8539d3af2acf1fbaabf50def7574f71cae974f9f989f6e947beaa7d8403e79e4aa3d53feb32f742def754c5f2eee98bd0afc6d5a7a77e51b7e4abf273,0x18afb0cb470a2c891f1b35587b99df1a87e733988db0e6bce2b97856e1f3e70072f0ae5e249f3ea7e701f1b1b1b71c8ae6abbce739aab7ca139ce736448865a48,0xc59115f64457da49cfcb8516448044fbbf399cc5a4890bcbd22443218acbed2192240539aaff5e865a30e1459115f61968e145912244d563ee67432d1870a2c8,0xb99cc5a4890bcbd20194939f9912028194f1d062f537696908fa5e0bb4ba04865a30e1459115f69273f2e145912019bb4dda5a423e9782feb4ba04865a30e145,0x26fbe3685fcb9f9ecb73ee2903b73b8aad8dedcedf5cec6f6e76e6e6aebdcdcc811b2039b64285202b7f202b6f6c9bf55cfaae6155a7f60c8679b85161915f7e,0x97ae0d9901ed76acaf7165c5959662e120d65289469431f1b8dc6cf87cf8f87c8db037ff1bb1b1b698b15cd839b99023640730a0bdd8dedc3e1f3cfce371bf3,0x55f7bc2553fac0f5fbf06bad737c1966557bee16b03e0d6e4c57679baf71c6657bf255f7aa3fd65eb2c787b5aebf])) (by decide +kernel))) (A (f6 n44d6_7 (G 1056 n44g (Y n44j 438 2048 [0x17354d62f94fbd66efdcd7dfc993d62f8f0f77afdafbf9627a1f21567e3a63d26ecb64e7d4944d8fa4dd48d5550588203f9c080e84932a153c255f7dac0bd80fd,0x6d1c28b224489a5ad2f7e4fc93cfbe47d7d667be4b2fd557acef7c9657be4b43d63fbe4703d647ac6f59fe937df23fdeb37d3d7be4b47d09c9f63ec84eb27ce,0x611f49577ff7cb5bcb9374090c863e569088446df23e1f2d2d1f27c8e57da5a1d2d2f8a867cb8dc92dcede2b1f3f2b470a2c59115f61968e145912245270c,0x5ce43ec87dfa36b5bce739dd37e4b53df92d3f7a5e97a5e988fcad24480a569d79f95a4890141579a611083e1f3e3e49927c927cf8e6ee75e92132a6d3dfad2f,0xda3a1696d56a168b7fd6f7c63aadcf5b7eb6bd6cfad8f7a5e9d65eb7c8fb7fce16b5fee9a50d7da5a5a42211f1f0f91b5a9e72fed1797a1968c488b15cd69fc8,0x7ce0efcd787c1de49f7e70253ce0d59700fd71dc038356ee7700dc56037d2af557e100e0d5a46f57afd0180d20b2d42110050ee1213120a1b713890b2d410407,0x2b3e7f419eefe83e5e0481707bb9dcb3f7758bec2059594a304a2e0f8d15fcbb526267777eec358379d583cba49a5dd961f1f0c2a52add986c377bf371dcee59,0x4b847d30638816528944a3a499ef67b2b93c3b1ab6fa8e92613ecf6571f876356bfc42e4f444faa22725573ee9edcefb3e7e7e61d5c5e1d55feaae1f392b8f83,0xa654b81ba67c374cf965dcee595966])) (by decide +kernel)) (A (f6 n44d6_8 (G 1056 n44g (Y n44j 438 2048 [0xae8f1fac10efdbf0dd78ffb9767acaf4fdeddf2b4a296565717d63c9650442b2f561e748882d563eb9be0ddcb25c19ed7f41f2f48d0e46dbd40c58b1f5f62c5,0x41a95bf7189f7d3bf333e71f7e6e9edcefb3e7e61d4d7e27d932b2de426ad74ff7d1787edde91399345d3ebbbd77f92ea9abd1cfaeafd4e7467ef4da6583d6a,0x17b02fdf54beb2ffbb7513f1dba88fedd3db8ee7779f9f9931379f9ff226f3815c1c91fab2af693b3043de4d026cf73b1c2b720d849e9dd9befcedc1be7e7e60d,0x1831c2bcfc7e56528944a25204a5a80f68e8776d56a04d6abd76aa8fed797abef1e4aa6f60080edc4ab01a2ac076701b888203549ead17123fabe7e701aebf83,0x55b8afe8356038007260565ab2ee7565997e32b01fd6655dbfaabffd515c001ebb55eb01eb56b8d70603711060568b8917d5a5007ad659b24e0d68ac93c93050,0x1da4cc55dae41f6bc7c792cce416ab715e79580e001c0b2ae001a2df569401db02b4dbf02e0f459f6c0babd708d3dedaaed71c5d7fdc18ec0becab3bd99c82d,0x143fada3fd6e6128b080d34581a70308b034e61234edfa85cda305bf51b7ecc26612d44e34edfb6fd1a76a03e250c93b5042ab50956abdbb93b3032add9665,0x7e1e1ed63dc598b5e5eb03e413fcbc7fbe9e6817f6f3f35e1fb764ddc1b79f99cdf9bf71f71f716d407c4a1ddb55a82dbfb501f128776d5b776a0b6be1313309,0xb424b80b4e1f0170170251c836f40e39adcd6b3ad675b85c196b25ac97acb5a27046f71b2b9c6cbc6cbac7b8eb04ba735b9ae0dcd6b3ad5ebfb5c1acb8a24b59,0x13268ad1b3ab67e7d79263eb568ab453ffebab5f9abdf1fea982f8ebcbc74a0e944a0ead9a2ee00fd8fad306f50f0faf57d3e12b5ddeccaddcaddd076bc3fb83e,0x494957bfa8ef1fc0a7e6e974f7d1787edd89aeff8e5])) (by decide +kernel)) (f6 n44d6_9 (G 1056 n44g (Y n44j 438 2048 [0x535f898763135edee926eca94fe2355ebe7303f609faaf5f8d7e7a93f135ebebefc4f55f5fd939f525ecaf4f74ba57cf933a7b28d7f88519fc46a1d5f1e8dbd5,0x4994efff25f7ec13d0ffbdd5037eb257e79f9f92c0fe053ff6f6f189a9ef39ce70e9ce926ec9d501b6e4a4bd3606b8d320d7a0d06b006db899292ba49bb2c388,0x19327baacf60d09684c0b2946094ac83c2773b940fafbf9327baabf613760c0fcdc7adef60c1d2e9441e4d50099dcee4d9e4d502a0132fbf59265f9ffcaa07f2,0xdbf15bcd7baf7505f500fd7f793ab0eef3ab079e9b565bb01c8d615472c72aa1f6068686889bd7e7d65bdbb0609ee974c667b2a83d8287f60c2b20f09dcee59,0x73ca0fd34cfe7eaf2b43cbfbe1bd5549487e3d58a3f7fad55541c3a263b01d7f7a3ef1c1aa4b9ae3f554fb0a982f8ec074a0e9491a06a33164596f50316de2c,0xaca6df801817f7ac8fd1fbe1771fbe12ca32f463e944a25077a3f5823ff057ffd602a13dbbe5f915428165657cfaf8f807e8fd6e8389d713a471e8dfce9103d7,0x62a208462c1ea801aa48fdeaab6603d4b7fc7aa0a81fbc36603adcf1fbf839ee5329f87854984d96dd5548aa17c3f47d97d78fb0f28a7dea797878772994eb2a,0x11e04586cc2413addf39df3761d36aa2c5dc3a5d2662c8b1809a316308cd1eebdfba4efb849fffd6849a6bf7f5605fdde75795a3ef75ee807f3dde0eef3af4daa,0x3010106dd36481fcc4e887f62d840b23b05f])) (by decide +kernel))))))
  have e6:618 = n44d6.length:=by decide +kernel
  have f7:=S n44cfg (nx:=n44x6) q6 e6 rfl
  have q7:L n44T 7 n44d7:=(A (A (A (f7 n44d7_0 (G 1056 n44g (Y n44j 438 2048 [0x1dd59201c3c0f624384b752b501ed1d06ad410aad41a4107c7e80f6f76c16c23a0f9484a4280f554fafae628f5e2c58b539aeb77eab71edc7579efb54d7da81,0x60c9b836f226ebd0379e4dfcaae6f378ddfc1d950b2936ae6f37acb65b2d968a20d083b60ed6e83460dbcdeb5bd6d960ed6f5bd9a5a5377eb52f67b3d98638,0x2bc72fd79797bde38c8e2e7c4ee2c47163e95c578dffe913c578e0ff162188381fc578e17825d1bef5e5e5e36dfc5cfb0671ef8f9b80975f374237625bc81bdf,0x105e45ab89c8fd2278af1cafe2c4310727f8af1cbf04bad6275e5e5e5e578c8e2e7c4ee2c4716012f4a5ef810e2fe913c578e3ff16218838de0974713ce1ff15e,0x1efdf5d0ea0681ebb366ba4bde5db77ef4fac77bd3cb96a7efde9f5a7d69f5a7d7bd3eb4fad3eb4e3d553ebeb98a3d78b1628f502e6a5bbe3b9b71edc77d1df47,0x3e1dfc3c36b71e282849fbf729cef7ef3baceeb3baf7aa1433baf74286c9070b770aa75670467479dee752ee750a19d4674510a19dd7bd3ea81edb18728f75d,0x140ca860687b90db5035451f639be3ec3b5539ae0d773b0e04ca1ea14fb9cf94ca6a819cdfd8f4ead9efdf29a89e532881a06c2c3deafa85dca7dfc315e1e18a,0x1f90455cdf1478a16f8ac2412e966312c5bd212121263090909e1dce7ff855dfb94fb94fbf862bc3c315e1dfc3c3dc81cef424e2ea03f7f77b85d1745d1750,0x105006950b60a00c9248fe52a16d0b74a8a00df8b094561285b42dac25613736b09b9b5a9712c5afe6271389c4e27126543e4115cada16d70822a9be94dd3685b,0x11e38f2b60974d318962d7f3138932e2713891750ee862a491e487792b31481a07aa18abf0a64894c87829918d2997729934f712c5b2424242427ba121248492d,0x64483bdf37e36d2416f3c87390d32242adf864890a93d7a42e9f50bf20eef9deff8d615379722705ae8f2d0f904572b722e10455372312c967c822afce28f1,0x9e4f6e3c3e8acac9d3722110833d03afedc787d656413fde74777ce91088696ef97e6e815cae3a6e80286f6e3c3f6b0afbcbeff48905c321877fed2192241d1f,0x9d22110f2bcadc0ab95df2936ae815c74dc4daba00a1ffe5fa33c5f248793da938bb8264ef7cde67c8cd8b4edac7f936e6af0ddcec79d9f6ef94ee782783c9b,0x8302302274bd13ade89d2275f2936ae815df2936ae3a6e26d5c82577fab8ed79dbf6e055cae801809b571d027489d7caae44220f1f82757db8f27b72cac9dff,0x144edfa2767cf6fa27afd13a04e913a1e06131302302274fd13afe89d227448b583c0e045d002748d9d107e504ed7b71d8f6ef955cb2b24dab9108844221b82c,0x9e8fd6e2cb9ad0d63d00f383cf09c79e13fcbaf81c0e070381c024480588396c169e7f3cdf69ecf3d5f69d5a3d6d9ece8e242cb49b8ba006045c8113cbe09e9f,0xc86a3ed3be416d1bd7a417224170c861f1fb48648912247c6cdb4905bcf21ce434c890d33e19224351f697f21a2faf483e1ff1ac34af90d2fcb69dfad0660b10,0x637635cdcdcdce36e7f760c0676c38e7db60fedcdc04e6ab67f55ccb6b9ebce65c8905c32187cbed2192244891226da482de790e721a644869ff0c9120148,0xeb599059afb9baf6e1e7dbcfcfacc9664b32b4fe7dae2cb902cac8e1047a038456518070b29444251eb8b2e776f2ca5165ba0b5b578e2032b9b997636c69f4f,0xc8912244db4905bcf21ce434c890e1be19224029121c8fab20b703ebd2359e5f0b358587e3ed0b2d3efe773cfd78587dfd13a7e837d11c2c8e10cd6d119adbd,0x15971dcee591c40b27f7d01c2b965087c0384601c40b2943a3e9e384a1d250e928c38b2e7c6efe0ddd06ee8165ba0b5da78e20b529017224170c861fefb48648,0x5d77899bf44dd6f89f1026a89ebd9d5d2e9401e4ce913ecf64711898e3882613d503704fb761fd89b9104f5d9d9ec4c71df1026a899fff0ebd75fe73aefd44dc,0x66644dab9656503a44220f979f0f3a44221a5bbe5f9ba06eb5dd7bb9f6eb5dcfb71d376bd9d5d2e9405e4ce913ecf6500f87633e7fc41309f7acecbb2f74f64e,0x49b571fbf4101f937f2ab96564e903a26d5c7488441f1f4422075b1d6db906eb5bad6e577cb6c0dd6bbaff94e9badf96d3cdeddf29f6f41027936ae5959cd6d0,0xeb3d3e166b3efe8058783d0378587dfd13afe83fd11c2c8e100b2664753323a99931ac664166bf8de7bbbf409e817c6656a07fb46643323cfedd08dd6aba0420,0x10ea09f3c5ef0fdebc6f3bb899eaf6ef9735b426644daba05959401f01fff3f3e8205f26d5cb2b2822110884456377cbddba0773edceebddcfb75add69d371e8f,0x7a210fdba4664c9a6e3eec4fb138fb791fdc608cd0bb3a898e1d2e9415e4ce9ecf663131c7104c27dfb131c76f5c13ede3ff626e1c7389ebb04ce7e204de913,0xb75bf2dbf2dadd68f5bad675c08400aca2b28a07e3c2c591c1eff417e384a25204a1d250e92901ad675b31bdf83b60ed81ba0b5eb78e20b5652907db8131c74,0x5b8f0f936b2b288442211158ddf2a96dee7b7776e815cae3a6e0b1b99906671c66419be5f975b8b2e6b4198787b58f1d0f383c743c74dc83720ddaed6e8472d,0xfcaae59594420161d136ae442211088a02c6eb5b95df2db0375bf2dbf2da74dd6fcb69d3f410779ebf6ef94f0fb740b2b282bd04fc0dd01faf05037a209e4f,0x6042026d5c7d7d0423e4dfcaae5959405f01d20744dab9108844223b5bed6db906eb5bad6e577cb6c0dd6bbaff94e9badf96d0b15cb280590136ae0b100b09b,0x304bfe5f949b5740ae3a577caf2ecea78bc4c3b189a12f74ba509f933a7b27bbf8826137efefdbc4f5ca09bf5f13acecbfef74f678813544cf67b742375aae,0x11ed98a56a0817988ba839afb50dbb5a85bc7431e5b64ea782853cf6fb702ae571e4ff9600605959427f03713702b8e813a442209b572211018862dc0ab95ca5b,0x2362bc111faa53f7237f57e785cc7dc3da821df424fb5b55bb21311edf7248206541808399fb50dbb5a86fc70873d0f78e86bfe8c4d3c04da8217f424f52131,0xf8222fd99ea1479440f5635e3a96236786e995228f1eaa9a945368a7dd10fcaabe0a1f15fcbd0ee6bca1f88f4278c054ca689bf6449e89fdea29ff0471eafd42,0xd0b3ddfba2afd6f9df6225f])) (by decide +kernel)) (f7 n44d7_1 (G 1056 n44g (Y n44j 438 2048 [0xaa976588ba2ef7efaeeddd19feb59b2bdf66bbb3dd77bf7d743a81a07aecd9ae92ebb77465fad66ddfbecc3df66cf66fdfbd3ea1d40f5977761efde3ac394d52,0x51ffea8fbfba42fd6b120ff7ee893f5d77622ef0bdfb9cfa89eb1ebdebdeae7761efdde961f7240fd7517fec8f5ee63ee576475fe08d7d57cf878239ff7234f,0x289ffc3beba8ebde7bbcbcf779d585b5eedd077efdde522fd49dd920fd41d14f82f07175048de849c5d42ab5a2f6a189410ff884ab7ddb23ff48bfdd137eaf2,0x1f7704ea2ef04db6491be4e3d949ea38553ad4eb821433a8ce8f3bdcefc768b86db84a428677541227a2cf48bfaa23f465faeddd217ea903f529a3cfd7ba2af,0x18f29e1e08afc7b5237da3ec8243f1e6e3a36fd5047be8eff5451e88fe01a94f5d473ef287048f29e4779d9e7825e7bbcd16a0c5adda8badc2ec1db07ee6bdd00,0x2f2c57744de3ec923c7daa49fe3d55731e58a05e58a236514fbf7491faa24fd523febb77497fad624afd9b1187abdfbe53513d63ca20681b0b0ede0927d18fec,0x23cdc779ab825e7bbc8f29e4779d9e782431f040c77d6adda94db8a700f078704ea53e091ea49fe3b9a8e6aa914f8fb24af1f61daa9cd706bb9d8702650f507,0x7a10a4bf0857e10a13132252fe83c0f1d014afe424a1f7e10afc21109a91a6bd78484441fa94d277a4df45bf524ffa9157a28f44ffb54933d19feddd25fa49f,0x3e6e3d84849017f01a8192406a04857e5f8fe5f83c5f842aee644a7f2741e078e8947c857e10afc2135202c232035ebd7af5ebc8fe540c894fe44a5e8f41e078,0x1e9d0703c0f1d21312fe74e8977fa0e11e8381e078e838bf12af8e3289c8438bf071e6e30e974c24274e9d3a0f1d0781c22803d3a23d0703c0f00c4f7e5f838,0xc88490924242424242424242626491297c9d3a0f1d0784b7e96bfa49d11a810529fc894bd193a0f03c74bf0857e10afc215f8426a4848461ed7afd3a6dd1d2e9,0x14b9f6f4450ed2b7a0967e1312090adbf104b1f69090db8941ab506e42110c4c2352028032480a00c9248fe741e078e88a00df97e237e0f17e10afc215f842910,0x1b25aab450ba084c50aee640640529fc925773d078e83c25efe8fe49d1fcaee6fc215f84246fcbf11bf078bf084d480b972f51901af5ebd7412a7e2713d2d1e10,0x644d673761eddad1e0d0587820c74bfe8260f1e6f371d66f2d654050714b28f656f596ca2965145ad418b5b87b476eb5683b5bd6ad6ad6acb5b6514b47b52410,0x598019fbc398e8fa61fe393d2de4f4b6c4263f62188620ff1327a62f620ff0e1fb390bdef1219b9b35599427fd17ef0aa3cb5e899373559ee7ef0730c4310c48,0x14dffdb9e6e17fa2d9b9f1d2de4d79883fc4cbec471d2d9fe57139fe71389fc5ccbd93fd5353532f2f399cce6737e9795f78e393d2dabef19354ff157e4ab3f78,0x1ef073f5df0b5d79d5e75e9b3da2dd4b7a91820cd772e6b8220dfc751a04750100862138fb109c3d9b99397f137dffa5e73736659b6f6bfe5af1ddc2e0629120c,0x3ad99c664e9e9dbc7b5b33d66b96b735a77fd6ccd6b66f2deb6661bec1ff5b01f719b6719b803dac7b5b33dd7bcde0ef27583583bbceb057f57935af782dfaf7,0xf779d6e5ab5af70c75efde0efc11fd605fb0efb41dde7579d75ebaee474ff5735eae6bd7bf74ebfa8f6baf558bf7516e7b19ad1df759cefdc790a1d759d2f,0x558c9faae456fe27cf69fc56f1e02adc80ea56f36d4ab8d3f53f53dfab735d5d4ade29569fa9faadcd7e2e27babcbba20fefdd3b7dc8ea7f74ebf724f3faa7af,0x18b162c5f3764b8fe4fbe5872872c6bcbdf465fd197f2c6f8cbfbe97137663bd92639c4fb31decd3d3d3b013a7527e274f4f4ea73c4e9e9e9c6568a9560301bc,0x15e5efb62fe925fcb53cb5c345fcb63cbf9707ec5c92d5dff1fa571fbee9b30e15bc6e9b7ecbebebebec7162c5b78b162d772e6badff8e2dbc5575efb162cd7d,0xb9adcd7c05f1e3ccd2879999a9b4fff8c3abff495eba5ef971f284ff941f97f630b68bf9e52fe5c5eb5bcb925c92d5cff1fa571fbea6e6f017f27df2e49349ba,0xe30ebffce7dafef941ff1d775acb58b98d16fd722fb2dc2fe72ff7484510fdaceb7eb6671993ffa80f1ed6ccc336335b3281fd63dadad6cde5bd6ccc3bd847eb,0x194a27c7a50f4a9517700bdb2e49143fb526dcd186e99f70e28e4f51bd444fdee6bcd5e9be053ee64cb9aeba7e6a85f9bc5c40a86fcf47e6788a5d1f36dd65eb,0x15c6b059875efe3dee5c1d8f69b9a6e596b6aee4cea47da51de8ecb3b4a6a5347528ea53730d21adb58c453a7a29ffdad6d0ec27c751bfada51dee2cb80af6f,0xc1b400caa9a0652221a7501d4a57308bcad06b6899f180c08ec89d2329aaea43c733a91f6b659d9457ca3a9475293a7829fff18767d44782a33d497974da75f,0x5991227f20cbb378b881071888276fc106007645cec740ca7328126cb05e505140c08c9478a32947f829ffd172a4bd45fca4ebe8a451daf695d0d57415e0730d,0x2748910cb4912327223b1d2e45a172241d21a644855df0c912326bd2241d4f4f49fc6b44f9072208353c79b68c05fc8682a5482e5cd40cddb53c5c4e6bd772cc,0xd3c74f1c489235c458cd168c4634edac8f936e6af0d5027539d4e09d35992e26ecd3d3a93f13a78e89d3d389931ce27d9a7138ef669e9e9e9e9e9e9d809d3c8,0x17b1b0aaf2a4af47539d4ed918bf34bb69746ad3ab4e1d61d94ead3ab4f1d8ed3c763b4e753cba3a77a569f5a7d77bcba9e5d4f4f4ece7e3b4f4eac769e9d2,0xecf42cb9ed64b94d7c6f65d1d563aac7558eaad9894e65ec7aedaed65633af554afaa142929925d4e5ab0e51d37bb3d973d97058eab1d2c63d8b74fbb4d62c9f,0x34adc77f9c3a689cb1d8c3b1d31b1d9746f51bd1c1da732f51cb9ea3b787aa4dea3af5fcf4fb53aa165d4f2ea752df1da7348ed3bd474e669d5d95fe7d63d903,0x2c31dd63aaf70b1d563bb23d985b2f65cf54cfbd972b1d8eeca7531ec31ab2ea79753a97f8ed3ab1da78e9d4a7d3c61d8c3bfcfd25db7497076397468883b1d,0x1a6fbe605f842828282b8855d3336e46b6e68c374c79c27225e37a8de8ba7735e6af4daee598727aa77a60753b9aed13e69d49cda4f881efdd039729bf7baec61,0x1d91fae75e93264f76f4993264f4d9a7ac6346aae0b9b78d18b17ac5f5f6dc11f1f16f6f6f6e5b9c6fe88f3c4f334a9ff6258d2a7bda5a5a412ea99cdfaa6a6a6,0xb1f49bacf77609a171d7efbe6f7f9e91aa9f62b0e12788a33e8d545b7062c56f5e345699bacc99373dcf73dceb07c192d172475b5e3c94549])) (by decide +kernel))) (A (f7 n44d7_2 (G 1056 n44g (Y n44j 438 2048 [0x149924c8bfaa45275fc62325664a4c9792646532fb13daddfed543fdd507bb13a2b8a12e284dcfdb6f8f22f767b1aa58d5f3a68a29e8bb9aeaaf2bde1b65d3,0x316de2dbc58b166bec56153fda16aa7cb557f68596368e17e6bdd9ec6a963522958d71f46f4a97735d55e550ef0db3534a88fc61dcfba264c9ba25517a4cae89,0x825d389f2df22ff497f38ff2fe717e5c92e497f0a5d250f54fec385691559fc586457ca2c88aadfd587c58b6f16de2bebec57d7d8b6915c67c586457ca2b8af,0x96a5bd4afc489122446158fb4b4b4b4ab7f561ed3c5cd229a9ad0bb94f2e9e4f30984ab32f4da89f54fe777fe92a83cb7c8bfbe56272d5c7ab1ffa49724bba5e,0x1f34b29bf95af96d2acbc12e8117befbe729e5bcfc7e8db9bcf11ce448907483a023700c39b0e6e7c5cf8e4f26e6e6779bcce6744a4e932d10faa9ff8ef7aabf,0x190e721cdccbfbcd11ce018736202015b7c6e01cdcf8b9f1c9e4dcd7bcde6733bea4e932fe90aa7fe89f34fd2c567e0974bdf7c58bcfc7efa42a9ff9557bcfe6,0x1a6737ea9a9a9a9befb397841020409997e322417f482e4399ce6739b9da3168c2b4fb47c98b4b4b4b4e3ef1c6d0e2fda261fb4b42d54f9768aabed155ff14473,0x17d38defb68faf93ec324264f4c5efa65b90fae6fb6f6915597c586457ca2b95f56feac3ede2dbc5e27d2d117962f3f994bfb65d3f334ab8f6258158696904ba,0x12ce3faf7e9044cbe98ff8969da71b9f8c955fe5be45fe9f95affce5bd5c7ab1f925c92e54ae368947e18ad3df2865a48b490c34b9dbb9dbc32ddcede45bb9c8,0xb4abaf69696904baa6737ea9a9a9a9bef9817e10a0a0a0ae215c658d2a2bd45fda2b4f7cad0b3bff6969fa4b8dc98dc9fd25c956df1b2ed24c6e4f17cb8aa5f,0xfdf316f841024c620ae215c7e325bcef45bd1cf5e669d989634c6c34bd3d536bc09faa6733d5353537df465f842828282b88571f9ce37f4479e2799a55dfb12c,0x7e22a31628d162c58b17cdd92e3f95ef961ca1ca64bfbe58df196bcbdf7d197f7df0dd306e992eff32c1ff48e37607579f5310ec49950dff54c3d3530ec5c47,0x3f2dbff915f2e0fdbe920808bd74a7fc1251775f6c5fd07f7cb17f7dd3661c2b78dd36fd946aae0b98b156ffc7151b78afafafafb154f7c57d9b15f62c7162c5,0x6846557fff2c5fb514e17e5536a33f18783fe938cfbe457cb8bd6b7fd24b925af5d2f025d4c4cb3152d996e5f195a2fefa9b9bc05fcaf7cb924d2551f96b868b,0xcda4e6a2e0f2dfb87d8e8508e0b87f9b6e87750f148d38516bb978b1fc657de89932e6bcd1b8b89141e2befeccf76a143682e1be6aa6f43350f14b1607eb42,0xdae27c79eb4e131162d772f29c0d8a562ab15cd77d1a2bebec5d5c35efdc5b7ec74284705c47bec542aa18b16469c28b5dcbc591e35ba36ef4f56ee6bcd1a93,0x32953fa1948654aaf51171bf515ffa35e28f1571fa33b15c67ca447e5a8ef581e787cbda4bca84f83d1717ef2e1476ef22a2e2bea537f630b5c2deffb5bd9f,0x2b7cf83cb925c92fe71ffc7ead3e3f492631af976c62ce301c65772675c9ed2c0f47659da563253529a3a94752b188631a33daf8fed57fe67581fdacf60b8ef,0xc0e5bb9dcb725ed7ab936c1db255b8839049edbc5c1d1d975390fb9e4d96cb6593269b51beaffdbbe92a87cb4cfbe4c5cbeb5ffe925c92ee97812e9ecfda65,0xa52f581f522d40445a916a45a91468b522d48afafb15f5f62d48bb7162dbc58b162b4fcab3f41264acd525517d524792b9be0923c9833c179e15efc92e0b9ee7,0x3380b389c7cf5adb1ba67dc38a5637a55e8e6cb9aea8dc55e2afb85def1ce239c49ec81723eace2701671386285f49d7bd0befa8542a10250b8d0b3df2d9efbe,0x13a25656393f55b2142c4a94e7be513913a03633938f2673d16f45be5e9ea2231eb5b6374c7970e28bc6f4abd174ee6baa371578ecabbe521ce1cd705c97ab38,0x271cea851338e78873d9b39ecd9ce73d2739cf49ceaa24f549b53c5eb0bf58d58873c47ab2fde85b36f6b2cdacef595ef6cdbd2abd2abd2abd2ab6728fe3f513,0x4e7b36739cf49ceabd273930993099d122099cf104c9a02cdacdf80b36270166d667ba44ceb36759b7a726f49309e4f887a72626f49d11e939e931af4d9b38e7,0x2e5cd4c54b77eaa998ee6a9cc3f78a79e6002efc3af7ef1185b281d9b59fef75d8c2f6cdbdb36c2f4eaf4abdc2bd27057a557a557a761ce76ae9ba6739c73d9b,0x2a84489de6f8cbd173940402d3fda02bd733c727c727938eaa9f2f45bd17106e981570f45e2406d5eb99e393e393c9c6f4f4a857a7a88374c1ba67d2ebd5512a,0xfc37fbeae37f981f2c5fd8e5afec2e3ff02ee53e51757d1ec5fc72134557a3a2293f1389104ce636af5da5a56ffc6d34d4d4d4dfa0546828cbf09297e11ba619,0x1f91498371ba6260dd71f2dbf2ea4ca81133ef86ff0deaaf5d306e5e5daf5ea5b5f555c6ac98f93c98fe64cfe7bc4f91498371ba6260dd71f2d8f2ea4ca81133e,0xf17aa61d8b88ff7d1f0820498c415c42aeaafbe025e879765daf5eaab8d414707bf7553ea8f557ae98372f2ed55ebd4b73eaab8d5931f27931fcc99fccbbf44,0x2a78b89cd7aee598cc8913f9065d9bc5c48852e3e4522a5d026a5b3e3d554a94e5148aaeb17d557ca1ba60dd325d7a1e583ec38dd8236a621d8932a1bfea987,0x1e2157542cf0dd30a7e12c1d82530a7e0c43b12633a998dd9f7663d3530ec5c472ff020a1c2b3c081263105710ae28a041a81dbdb05fc8682a5482e5cd40cddb,0x5cdfaa6737ea9a98bf8281708502e10a0a0ae215c7e325bce727a2e37a39e8ef334ecc4b1a6361a5e9e9804baa6737ea99eb8fea9a98bf8281708502e10a0a0a,0x7e1bfde6fb70f3e7bbc9e396dbe62406d00c46c718f8e4f27938e26cac6ad0bcc4af4744890077990d7ac3ffa22c6ff3293f8913ccd2b83e9b6969696904baa6,0x4b1ef426962fea099557f2a26b1eab13fe79de77cc0311b10100b9bf680e31f1c9e4f2673ce374c79fcdf0d9e44be5bcfe6f3298f3a594dfcb97cba6d7812ebe,0x3b65fdde441226f2da7cbe4cecb0bda61a61727b49a6c3eb8cae2d4a6a54a551])) (by decide +kernel)) (A (f7 n44d7_3 (G 1056 n44g (Y n44j 438 2048 [0x1453011220bd234daf22bf54c8f17ae2e6059fdf465f8428291415c42b8a28106a076c17f21a0a9520b973503376d4f1710e0b9a9e2c7f18c99735d56fcde2e2,0xbd3d5bb9aeabbe6d2736939a583f3131228e7a46588ec8a298089105e91a6d7915faa6478bd717302cfefa32fc214148a0ae215c7e07e6262451cf48cb11d91,0x20bf90d054a905cb9a819bb6a5f66becd1c17353c9c0d388b388ae6bce2711671388a0835dcbc7a05fc8682a5482e5cd40cddb5349bd3d526382e6a78b23c6b7,0x355705cdbc68c58bd631bef58bedbc76f6f16de2dbdbdbdba2970374c78a6588c3514a5482e532a45331b8a9a6a6735fef862fc214374505710ae28a041a81db,0x64f1b9f8c993264c9da4c99324b925c992d33759da4c99327653be0c968b923adcf1e4a2a4ec8fd73dcf73dcfc6e7e3264c9da4c92e497264c993d3669b78d1,0xbf90d054a906a076eb82e6a066eda9735f8b891a9e2307065d89126f1714072b73759920c9923ad0f1e48304980b923bca3c94549d9106e7b9ee7b9ee7b9ee7,0x6a4da9c4d3f4b0760768bc9928ffc61e3fc99275f47188c9939325a5f049824a7f7265c53fbc53fa9fd4feae1719321e0878eb47c181feb7bd57fa7f51041,0x65716a07f82a0fdad5a1e0bf8eb5ff5d967672df2958fbcca79952a46abb9735f99cc69a34cdbc6b33d657db8d6fb17d9afb3469afa35772e6b9932e57e6ab0f,0x8f6efb54a94e41731475c7eacbe534a75f056af968a3c744fe3b45b4a47d497be9727a69be8b3c9ed3734c125b72ccde09302cdf597f25a93b4994d7195c6571,0x838c948caa9a0652221a7501d4ac6038c6abad9f1cceb93dad9676569f28ea51d4a1dcb9aaaaf5c8daaddf6a9529c835ea2b3f95557af52d9f1eaaf5ea236ab7,0x32761f8d55a65d69d55a637ad395c6b4c7e373f193043d68f8dd42796fa2e0bfae5f5aff24b925ab5fbaad3ba91fcc64349b055db400e33682bc0382b28ca3a,0x1a9283a52072dc03b96f3c67872dad3f80780792b4bea9302e6f824c0309c613a7df92adbee70992502652581c6ef296a43ea5b3e3a63754dc5ed549806f00e37,0x351f53c547d8df6dda8ab8fe2c9245a8f628db76f1c58ede2ab7f7d8a544bec51d8a9e5a9baa6e1e0aa0a9673c419e2a5a1f247824c19e0772dc15251cb6e5b,0xf192b7bcbb8497544fcb97fe69f524b925ab8fba2a26e9a4a7f22e4f4d392a229fa8d31522d49248ede3b792de3b7535f1821677dbbeca7d69f484fb23ea78,0x1e28ab7ae2ac70533e45021812b0a1ba28101258d3aa69eab87cb455fdd824bda4ed25824b92b9bf62d4dfeddd67fc9e29a7c53c169e179824113c774f0f3c6e7,0xfc672df45b85c92eeaea9b7d377d27596b8fbe5c345b85c92ee812eb5da6558b98bdb7e5c7bbb2e0fe044287e07e01a295bd2b9619d70f1e02adcab1ba63c,0x5e3c06bd71ba63ce28d3530e0a67c8a043170a0a1ba282b8855d34eb6b599f805ab89b2e2ee04037807453902317700b955348a3ae28f1838b9acb5c35f2e7f,0x20b13102c3851b08b0e160c9c2458989108861288c27065832ea27708612309709845845f27ecc2211300e0c916116117091184a2c22970374c78a6588acb8,0x3dc1b7a093dc9a3b83bb2f7ae066665d5fadc066e3dac78799a019bcd99c665d7e3dae0d6cde5bd6ccc3ff6d7c05f7fad7f7eb1ed63ccd17020b13102344f832,0x92bdd42b0f70a4a4a142ec89a8db3bce992929d5958142f63f6036ea9b95c03f70763aba95b9e6e0f049591d5c152515b9e6e0f05947b2dcf6592b2ae0efce8,0x508ee1dfc0fd835c68b52143290faa1bcc4ca8765ab98a14265f86e85096877a8a653989950ecb57ee4284cbdc6e850ebdfbe50958497561d959b3dd7630bd25,0x826ac3c55e2a8ec5c47fbe187a1024c4c4c4c4c4c1baa6374cf828f37aaa7b52eefaaa57894eaef42e1a178128ffc835331d5a9c2ad8706a5dde3d494e5c2ba1,0x1d6d6b6672071c71c9bb9b38e402771ad6e0ec2bc7735c35c71867ece22e39039009c7879c71c7ae39e7c0e017b187ea953d8c258bd1d825318b5f0621d8932a,0x145c72070fadb9b383cbcfdc3eb729c1e71c71871cf371c462e663cbfad99c66511ebd3c79999a2e6661bec1fd99cd6e6be00f6b1ed6ccf59acfadcd65b317acb,0x8f6b66619acecddd9b5d6d6b661ed60835c18bb80082e23022cc383f09c7910580414eff1745c0fc2772071c71c5f5ee384ce4ddc71cd9ad6e0ec2fc7722e736,0x14418007cdcd7c005c05c041afac18b8106045c0599c8f032fce0bd4410575f83c0503facf47eb3d3fad99c66519ebf3f5b345cccc3bd847b339adcd7c01e661e,0xb345cccc3ff666e04df5af1f60bfac7b58f0f6b1e1ed6cd00cde6cce33332cccccf07c7a2e0417267d60f44780082cc0ece22bcbd827d705787a2afcf2911e,0xb5adf4dcd3728ef69666f0390300f5ffee235020a91f6947799f659da5343d287a51d4a3a94dcc562827e0701ab9229dbd1501fae06666605fadc060d6cde5b,0x3adca9817eb72a72a72a81c1dc72a71ebfab8483c4aba90ee0dcd63d1deb1dc1dc1dc1dc8bb803ebb91ebfd9c5e9e0afcf525e81a3ee4577507fad15f8e8b3c7,0x5488772a70759591dc814894897d7b8e415251c1e047e4771489489c47e5288fca51837d50550622aa07075d5ee0ee0ee0ee0ee55ac7f2d8f17420f88ada99a0,0x51053b7a2a03dab903023b22748ca412a7a01621b5a1ac50607f6b88a1dc22f5f417efc262655a3c82f9fb6521421210cf89435e2501dbaa6e1d65c1e0720,0x2740ca1c126f504310715dd41fa20c08ec8bca329145bf5434ceae86ab948fbea0af039da0da0621fb22b20caaa1a7528ea5228844ea03a94ae7a8862d2827,0x55a2ef555ba6c5fd588c6bc80c77fb73b7080c73d56cb642c474c2e827382b038290152042e0b930ad974c14ede0b12f720dc9104f6f820a92f460076afb311f,0x5d705629eeb936fbae627ea85202d12eb880ad17faaadd362fee9f6ab67b398df9018fff6e76e1018f7aad96c8588e985d04e70560705202a4085c15cc2b65d3,0x160739aa1480b44bae202a8c3d5643ebb3cf77b22f641e74460730398c7b060c181cc8fd81cc18101937b020100290183020325f60403881004075c6dfdd7316f,0x26b95463eac6e36e71b733a2399ce67318f730ac0e73607324f733a36c080ca3d8100801480e6c080c9fec6900e2039901d71b8f75d1b75c15cdcd377bae73,0xa220e9c6b8e35c1d38d73e4d7616cd7616cd71c6b8e35c1d38d73e4d71d85b35c7616cd74435c9cb934e5004e1d4e57a53f5396013970b66b8e4e535c6b8e4e5,0x1eeaec7ec7aaa56031d59d5449b564d5d4ad18653f7b4fd89dedc8d763f638ca6a04139988b31f311844735f8b766f171461d8c3a009e030b7b40616c3b1e16e3,0x7cc779b6a7b8edede8ed1aabf98ef14f7c5df17157720828c53219c1af5de3c06bb97ca7ea7ec479b6a5cd7aee66a7ea7ecd78a5cd7e2e2a9cb90253f7b1ff9,0x157b77e747702bee057d99fb6a0edcf3715d4accf25a86f7b4993476e79b8ae554d2b45108f701d7675739d49ee433f68820c8303d8fdf9f98cf3b1b63da3557,0x940388b6500e22d94088500de0a01bc140653e5ebb3f75dc8209db75dc993930391dbdb06433835ebbc780d7af5dcf1713c53c5c4e6bc8fe437b6bb455ab89b,0x10ebbf6008b7b40116c3b1916e34441d38a01c5003a71407c94022d94022d940378c99bc3bf43a9ca6f01d378da2737822d940378378280714038a0074e280f9,0x7034a1c36f379bcde820d656565bc5b78b653e5c5125ac96b208dee36583e365e365e365e36504ba6f16de2df77bedf6f1706de2dbc5c1065d1065dd5d47ff23,0xabb03ac2c2c3b03a143aa850bdf619d43a643af6b237b7c8c285d81d8fbd62cf750ed646f43baf7ef1abb03ac2c2c3b03a143aa850bdf62581a50e1c3870f03,0x1d43b1f7acd9eea1dac8de8775efde3])) (by decide +kernel)) (f7 n44d7_4 (G 1056 n44g (Y n44j 438 2048 [0x5f62a2e08c83c542862b98af51ee2fc21f37d42862d36bc7c8647bfcbf99679725957c9657fafef996ff65af5d2f5d2dacb43e9899570f63cbee8465044284b,0xf65c92ee812eb5da6598995719eee85f0221425c8d30e123557f373154f716dfb8afafb15170ae850b98aa7b8bf1df9bea14316421930e10f1628f164f37d7d,0x8dd32afbefbecf7d5feed306fd97f54374cfbef86e374cf8cbd76f513b6630d763f63edd3536b562812e09709eef39aeccbb32f4dbe9bbe92e17d97f7cb868b,0x51ee0e3db85f65fdf19cb7d17d9724bbabaee433f68820b0303d8fdf9f9a3d8dda3557f31de29ee6bef68d55fcc77914653dc5b7edf62bec52feaff769837efe,0xcfcc89122453d3c7418089f74b064fc9720180c063483018d4fe9260c06359f3819935e0634a30dedaed70ae26cbf3f380bee0568aee0ef8f9b85caa9a451d71,0xc1ebb39bafd5b77eb8a6fdfac806030194939f99122448a7a78e83019ba58327e4b900c06031a4180c6adf49306030103018d67ce0617935e06480603019493,0x44e9c4e9e9e9e9e9e9d258e74a1ab4e974269d28ea520e9122196922448914f4f1d8ec8a4cb91685c890748699121c3fc3244805224392f56417935e90cbbe8,0x44e8f8f8e204e8e204c9a01d227e7d9751f504e813e204e956ecf67b30e8dd496f397250dd3fba3f4a84b7525b5eecc3e9c3a4a73eb0e5ce8fe9f5a7972dd9a7,0x1496d44d27b2e86e9fe961d3d3b04b7528ea52e9713133b9dc4c4ccbfe85a826266f0a2d40a2cb1bbf5a0d683f35b5753faad42c28b3a49a5dd9ecb30fecb33f,0x145997c1d1aece6f3fe77de8a785e5cb96ecd389d389d3d3a4b1ce943a74a9d28ea54f4ee926ec8763ecb0e204c9a209f67b2c04f8813a55bb34e27d986c3775,0x34f4ee926ecb33f137492d389d3a93f13a713a7132674c4fb3d9ecf1026724cc7ce251339ebc9f3bb89d2add9a713eca54e953a4b09a50e9e9fa134f0e9f752,0x227234391bdd0cc7fbaee5cd704cc591c591b30fe2cfd9b9fb3641adc6d8bb6f8a33c8a082083075c165de882cabe84451cc259f126f7f1389f3a11045111326,0x59a7c75dcb9aeeadcd756e6e7ec591667e820c8a6067edec62c52a44c9a2099292899dd974937659a789ba58711a89936b104fb2c04eb3b2fffdd3d9e204d5,0x34f4f4f4f1d8ed3d3b37fa78eab4f1da7496ee9d2c0d2d8953f78ee07e053f0efe19e42842ebc8a68214265ee977a12142e5fc868355705cd55c123639638e5,0x1870e1abb2ab53d3bdd9e85973d8f59bb0c61d321dacac8eab1d0ace3d82a142c7b3a7d97b1f70b2e5a5d1ab4ead3ab4ead3ab4ead3eb4eb6a1da78e9e5d4f2e,0x1eced49763a67392aaf4bd2a99334b4b2e5a965d4b4b2e8e965cb53ad4e669ccd3cba9e5d4f1ddd8eeec77763bbb1ddd8eeed3b08eeec769d2870e9e1c3870d5,0x106bcaf06c6f7013c64a0d25ca6ba953c693dd9ec6f65cf65cab65b3102b67612d3abb123a9d5be3d8eb17f6c858e850bb23d77b39ce13d50371ef6f2bfb8dc,0x3ba0ddd06ee837741bba0ddd068341a0d870e1c37b0e1c3870e1837606ac0d8fa6dd01a0da5320dd81a7e0341a0d533f1836306837a035c68341a0d068341a0d,0x353a54444f68b7523a9b5477ed4e951110743a1d535f1d40ed40402010083345432643b52332669696956a5a5a5a5a58e96941ab035606c6641b1836941b4a0d,0x1f833f01df88fe0cfc4753e1f3fc54f87bdec65ab3dfd5197ebdd6ef3783bebb632d59e7ebdfbf7537faec1abceaf3dde5e7bbccde0d68d66fde0e9b54daa093,0x1d5bcb41eb041c106b2daadac1d960de60c49f4445b74445187630ebdaca9b5412753a544441d8ccd40ed4656ea093a9409ea2220ea72d40e820111fc47f11a22,0x15760758585876074287550a17bec4b03870e1c386ac3870ded64de09bc1aacad077b196aceff5efde6faec0f228f229a8a2cf2b6af228f303cf7795968359683,0x18de92c6e3496312554955d953f0e74f5db5d25321d7bb3d0b591bdacbe050ac63d8050bb23d744ce4275959003dec77c0bb03b1f7ac59eea1dac8de8775efde3,0x2e363258c96007c664963257b59189283494c993f0ed8e258ce4f93f3a3ddba3d32f4cbd39ec05f348953f158d58d560eb8d156c98d55ec64b192c425324aa85,0x2080ea72d40ec664ca228cca22680643a64c876304460dd81a7e1932a67cc9f9d1c6edd1c6f406835c69971a65c68374881a7e0341a0d06836306c60d084e0d,0xe913cebaf3dde5e6c13bcc137826f06ab27e41af85375959d22797981dfbd1116dd11154daa3bf6a74a888a30ec61d7b58a6bccd4b04f51dfb52813d444408,0x1ef5f707afbd7deb74f9cb9d2e947b4287cda0fba7bf8efcdd3e7e62753cfcdd2f6b35b196acfbf5467fdf5d9bc1378355977ec1aa9bf9bbcd8c9e5c8b5722,0x140ca10fa9eea4b774f0fbf534b75283b5083b47834201e0d76c16eb710735a1ac759591c7a0d0b2b9ad0d63d947871eb28f5960fb420f5d107e707ae0ef5bacf,0x85a98988a7530ec61251c94097a3b146c43aa4aa92ea87b9edab5b277b6c73a2ea1de30be127d45d43c028f27b257bec43c218e949d2b24bba50e1d2ad4b199,0x152727aa77a60753b9af49cda4e6cc4cbd978aee1c79ea7b50a1b5158ac0c60434d42866be513930ee84f2ef6bdfbd4c31aa818fb14d8bbd4f48dabc0a7b1847,0x6937a7aa4c705cd4097db52727a7a60739af3693a4e6d7728c32f473d306076dd1b2355ebedd2736939bad58a0784e78d9258fbcc1cd79bfa9bb7235b75dcbc,0x4cbdcc662850dbf7c086e850a2810643382f1e035dcbcdb52e6bd772f14b9afbb37766d772f1245cd7393e66fa734106bb979b6f40c86705e3c06bd7aee5e29,0x55c4deb835f702bed1ee0ef5d5accf25a86f7264f7ae554d45c743c8f700f763d738f49ed8935b5db5afb6b5b5debefcfcf5f7afbd7debfaafbe1bcc66237cb8,0x168fec38adc71597f0502693e0959609c2c1025d53532b067157c5cce025d49db379ebe079f9f9ebf38bb81e7ac7d7e72cb7bb562fcf5dbafcedee859eed0a166,0x4b850505057cbc08e6914d4d4d4c5dccac060c0600dccbf959603062b71c5603691eadc71cd5960c79dcfe560ce203ba738dfc032c18ac18ae58e4bf5c2da5c,0x25c8b42de7f3488920b69fd34dc86969bec4861a69bf8281352f])) (by decide +kernel))))) (A (A (f7 n44d7_5 (GX 1056 n44m (Y n44a 438 2048 [0xd806d50ce0fc2779a4d3705267ddb0ddd9d2f0f9e02fbe33a3c674587415f28b1f36108f9120a2c23da8506c032bc161b6a54474b9b97c73b610cfdbe1d1304,0xe5f1ced843349337c3a26088b0e88c4cd11347e696108f6ab4145847b54a0d8066934060b0db5aa23a5cdcbe39db08669266bd2bfbf83d9d9fc95ecf77b3caf,0xd6f56f56f7427bcf1e041e0b3f86b15583e8379a4d37052af76c577ad2ff7abe848b0e88c4cd11347e696108f6b14145847b57a0d8066934060b0db5aa23a5cd,0x1dd20783c1e0fad15a01e0f426daa1079bfa0fa0d78ade68292de8016cb6695ad15e5ecda11a5ae819bdae69bcd1fdb82d92ee96e902d8ed6f56f56f56f08eade,0x2cfba54cfbb3ee0f72d96b99c640e59d4f572da2b63ae7772dfbe59c0b960fcb209c7969c2e5b3eecf97bb9cbcb72cecf40ce8679a6f34dd9d9f7041e9366a0f,0x83c1e0f2a12a911bc85d00eeee0eeee9237dc60f53f50da6b64a8dd1459b20490706dde0f2b369c6a107ee0eea1df2fdd2ad9c6d9aef38c1ece0f6795d9f7,0x5e98677d9df67159f5ffefb3becef83ffc16d37fc15ff5e0b3ff82da2ce305f059c1f0e15f01fe57e33f89caf8cfe33f95f9dffc051e92f3a96ed9aee920fa5,0x1d3366cd9b3dce6e933d2a94df14a86adc774dbf37bb2f96b2401ef8ddb0371a95f3edce6e96fafbe88084dc3df576d97cf99d6f68f9f6f5a35b583c1ece0f67,0x2cf875734cda3e7d68fcd52805ca2c018a6e64b1fa524b3b35418a6ad90924dc83971b98b325992c398bf1a159b7b3141467af7f9999b36628b859b383774cc3,0x77141466f9f33ca83217a18cc6c85ec66302e962c786c612f788b0e82b1361fb08fb161c4506c581dd5eb1e5df635ce1c6d57139aec7fde29490c23e3765f3e,0xa4299b1411779423b0450b326642f011a80590bc04027ec9402e29c58a5992cc9330e10471604549ab25f3e61cc5f8d0ba6628281ea54ef9f3cfbe83dc314,0xa96205e5feb320132cae6d95de50d8493f1724e6df72499754939fe49cdcaa5927516eb595dc91922bb2aeaec939e954e4b2465b271057647de8a48504681b8d,0x373fd803325992c4b27e96450924af55cc926df724926e959a2ca4a8ab76aca6a4616a45d317492824f6ec24dd2494a496e98c254a4690bf24bf58dd2bb8ac,0x6465ce62925a9a6628cc51987bc5d4ef9f3cecf41eecc3d0a33df519be7ccdfd1a8cc46d59a3317a5631fab7004c66eb58ddadcc9631909ecd54624dc83b608d,0xf8f7dfb8e53ef23bb2f9f334b65a583c6cbe3e7c447e95abe8bd6b79a98bf245d497480b8926d4b2a592ecf525d4a6d4974da498bc0b805e4dd36a537ba69197,0x28f6f7414032bd0044221108a26459fb5170511088822110884422110884445c4112ef22207ed03fc8e0f6382382dea8e08f11ab3c2392515bd5bc638e7477bc,0x10f23b72429fe887e91b643d9bb7c27e1379e54d98d8c884422110c644221108888e6355eb5edf2d6fbfeea133795f95dd52dbd3171fe9e92218eb22784447c8a,0x51832c1943215f7d2f2659be41ee8a352df3ec914f053400820214b4800e0b6da3bed092288a2dbbba5ca421a1010a5848a072ef2436f2e6f20f20f24641d2f2,0xd76f400b3bb3b20832df22065811ffb77cfb2de26def83786e954daa410ddcb7ef36a904372797bb9cbcb7276c1c3f7b4ee3b98b9649dc93b0641a7604e8654b,0x286b422767f9f6d08ded740ce6d6febdfcf82e2e83af47b8ab5bd5bd61eb0f08eadeadeadeade8e76c5def79e3dba76e7f6e49537fb96ecbeee2951d7016bb2,0x115af15afa005c6d9a56b45797b374162b14e16a3e712291f40e3ea11ee32d0062695729713848aa35500f6741c2cf62c587ec3e7f079fc167059d9eb4578967,0xba02e80b8eae8e302e8e8e8e95a2b43a3a21ad0ba1c8ae8e84fe59ec33d86767158947cb39fc16704fe7f72141e7f6767ad15e259d0cdb3a113ddeffb74162b,0x5bde8decedf61bd9ec3a3971b5cbd1cb8ce6c13cae5cad7155cb7b96f7396726e5ba65b8d96f4b04eee5d8cb67cb6f1c75ce593cb7362c5058458677d9df6767,0x28a2e4283d0e9441f45b6d438db8dd09f54396ae2ea28a28b36e3217055072addf2259b0cd50ba214bd0d11cb59b2d04744af5e8e3ab8cf474b0e96257676f67,0xba0eaa0b96a3aa82f1b5e0d81d54172b5e961f059c1f0e5df1d3cf2bf3cb1e58afcf2c78cfe3fe77ff0195d7b55ef5d1c75719d107faba3a489403e883e8c89,0x1211d15649552137211d0d98d5bf967d336a4eccc0a73c1d133ee89814ce82dc2e3dd135ce8533a32e95a38b5ba3a5874b0f4c33becefb3aacfaf7275fb0fb3d8,0x1db93870748aa6ca9b72754e0bba5ac46ba4ba6f997ddf4df05d36e9297492e69be7cd89b626f997617da937c174f74bd089b4d970a992c54cfa265f352749ce7,0x77c3c81e45d254cbe7cceb7d6ef9b05ded09eefb7e7bbe1c5c517e65f9ee71d35c7763f06b93ebbc5bae4fcab956ad393da48efcf9f3db6db60e0eb81c1db727,0xa1d2ddb745c7c359ed92e4eb76615cb3d0ef9ee9b1d67beb9eeff74aedb9d5105cde2c93beb7b9bbe7dbb9df2f77cd8aef975eefb7df5cf739ba576f5eede884,0x481cb90e959b972e72f2dcb9dce6e933d2a74d71dc3b794bb78ee9b7e6f765f3564839b207d5714a80bb620eca6ef9b35dc4152dbbedf76716e0fa2b65acd1cd,0x2400904ee71d35c77e7cf5d2499b33aa4c1aefcaea41414d5a49680a25001411a2ca00eb58299b08a114731056a6f66cdbf9f3])) (by decide +kernel)) (f7 n44d7_6 (GX 1056 n44m (Y n44a 438 2048 [0x774b74dfc452a5d252ebeaa5bba6bba45d0a509237400af6a1d5d74b50232c85dbfddd1bc8802443efb2214a941711754a11174ba1204908d1081848a910c904,0x2ff9a129ece6c7113ffd9cd3ffd3f1c9f8e4f022930b673ae17ce175c2eb85ce2a9fff0bae169f8eb9f37f8bfd06246be354989244d077163af521367a266e23,0x1c740904eb8a0a7ff3d7e77fb5f0fd783d75fe1b367ab466da2ffda13b46769f3a75579f3d71470e3abb89cd794fa63ed3fed19cc3ae3fc73a9afd9cdfe39d45,0x34b4628a36f4146aeecdbe42f908f4757194678a03175771036c54a9ff0e0e701707ff6cc61066c3fd8cf0e503b81f2ca7fe4b69bfe1ee96ffc9ff398a3dcb9,0x28dd7ad556f9ebf9c855b409aed15ecc74ce7afcdfe2ff4fd1b7f55af5a614c4922683b8b1d7ac46d7a899b88f7463b8140eb2a37d880562820981764046fffe,0x17dbebe3ae7cce1c7697139aec7fde28301d1b9f15ef8465f3effb4c8ecd23568fad1f5a339875c176d4fd9cc5cecebfe684bf5be6c7104cdda99cc4cd76379bf,0x2e72c9b97ce5e765a9ccddb47494ba92c29048ef07cfa17dad5ab567cd5ab7d6ad59f5688816a207311007bc5903e7dbe1e402ebb6f8821bb9cb7cd6eef964f7,0x54a32981764046452ffd4b088450a6820997be6b159b5443e445d82b52239295cb976d47721b7b914721ea54ef9f430f72e477240e4537c1963b9cbcb72f9abd,0x108bdd2f18fa13cd6abde56f78f0e0479d99ae7a586037a8e42798eeab49259c27f15f09ef3cb6a86b21ad5b59afd6aeb57581477dd314a5b75a5c174b4768a28,0x2639bb68e31d66a76b56ad5a82a70b7239e71573c1611b9e8282a70b71f6c8e79e81dad4055b8c2ddcf411f68fd8ae35c3fc3421c1eea1333b6a383754b7314b,0x329086854a191a1aad42a9040e21f8c4070fbfd69140eff40b723bb6b87b7b9147288e4a52732ae58a0a5cf72d52e593cb7276e23591c0f21ed3b2ccebb868e,0xa19b08a18bbdccd9c4fae59bf72deab372e5bc6fd72e72f2d1e3f4f5a8a7829a14e0a2a504a614ba2a436fb6968d853b5a29b68efb45142966f02a215376d4b,0x144b616f282db797de2bef08a4e8dd0a4552d0bdef90be479fe7f8df7e1dcf9b398731be5af9dc7f9bfcc5dcf9c01aff9f37f73d7f304222a89aa81bdd620705,0x2852299bc25f217c839882b537e812dfcf9b973a72e4503d4a9df3e79dcef269c87b8629bb97397979796fb2df39e11c7346853b7a80b742ddd234c82f48c243,0x1dd97cf8e715df34fad2ac64af89bb9ba739da75ad189d71a917f9f307107575111e63da0c93d2f18fcf1ef3c78144a0140edea14ed4518a14e5302fde1146211,0x3a873a126849d6d46b4ba4eb275938bb056a0f52a7d479dce1edee5bdc87a953be7cf3b9c3f77229bea39cbcb72f9a8573964dcbe73176b539654c7ac6cab7d7,0xb1eb1b2a15d6326d328aff7ee3d7a1d477c1ec87b35d52dcc04712f74bc63e84f352af795bde3c86644513babdc4cdf78a0c06fb1ff2ebaac6c4ccb4dc63d9,0x286e343452e2e28bef503d40c13fda953ea42d27fb52a7d485a5cec6dee5bdc87a953ea4349cb27964dcb4db964f2dc97e9db5bfc4cf6cf1e3b238c243cbf6e1,0xa495ea149c93bda926a345e05145d317492824f7ec37529212937fbd2f492f4924be469260a877b5b5d429400faedc47750ceea57118182f2f1519335a932c6,0x173a0f70c537d47cd1eb9cb26e5f3947b13311ed651e56484d5f958c81a909a2884d78159e577f6e5d52da83ac60ffd9ffec62154855213724845c9211538de5,0x1e978c6f349af795bde3c917525d2005249b525d329a20292e82e84da498bc0b805f7525d05e4dfef529b6914bc8e465e465ce62925a8e74e4503de2ea77cf9e7,0x87a953ea434967a67ad47ccdf3366cd9b38bb66655bb1eec2eeebeb2f9f32ca98f6750e77c4df1315c14b35f45fb5317e743530ae3522f83883abaa1cd7b41dc,0x705360161020494800d80e5de4c6de5cde41e41e484f7df649600c4892cc985b77649955c1d7015c965832aeb993176ff0fd4a9df3e79dce1fbe85198a49bb3,0x2fab3ead5ab56ac1b25b24bc1b61a351bbc99f7845bf8454b37b99124d5827cc7d9392760c834ec09d0b9f7d2f2ffb7c83dc92ccb051988cb0650c9f06fb2653,0x5f64e4dcc98bb7f87ea54ef9f4377387efa146629bb3bfda4b3146628ea2e99e07ccdf3366cd9b379db63d40f7d8f7a3b774760f9f426eda39d3de1d1d79e5b5,0x900d0b76e2f70f77cf8801dc3df440f92a899eeceedc1f6ef99b366fd9df74ee29626c9073ab346d917104966ca6e04492c77d509ec92c5371d4dd8d592c7cc,0x163577663b80c2066ec4dba01668db22e624966ec8477c59b9ab258f98fb26b99ba76e822e4955c402ceecec820cb7c883feb8b06bf4b466237cabb27dbbeca2,0xe23f1b110ef8c1dc9fe333cf63e8fe8769fbccac7d8fac2acd30bf0f3ab1f67cf4e99a61747d4be2f36b1f6342c7fd9e7b1fe1e8d63ecf96377cff3f4f42b0e1,0xffc16e803029f41f20e761cf00e4db87267e99eadb85c7b133fbab4c1cc8773e66ae6ce61dbf27dc3b9387727ddf8724f3e876e90707070733cf679e1c1da0e,0x3f7d2d1ff04723ae77ccbe])) (by decide +kernel))) (A (f7 n44d7_7 (Y n44h 438 2048 [0x55578411823a410f684857fe1fe0afa41154214805cf485217fe6dfe4281b5cff054015568f9e9225555cdef059a5f7fc3fc28bb5aa2cf74b54acaff1bfc6186,0xbdc17a7aa2a6a11940d5ee65b3e91e5862a00a0aab4fa069557b9a7ce354a514016a9d798c8dff0ff0cbbdd54eaf02d777ba6fb7fff7ffbded40148ed06c8208,0xaf56959fe37f8ca00a47542845552d11b230474821ef090affc3fc15f48228809914bdef48e9047fa6712346311fe40748a7ba35d545883d75429984605ebc31,0x1ce79df90268409a28a28a140080228d21f10d7553b3935a5401415f90f846baa9d455005055372f8069ea9d45500555ebd7379c166ff87f817deeae09f69694,0x7fc3fc0d3555554dffbffd6fbd401683355541caaaff0ff0d49b554b4b9a91d7fc8ffe88002333ef613f109f9ce2739e478780c04e6fdceeef99e5e79ee73969,0x800283806c30000000125002f77f802b480029c030000000125002f77f802b480d00a00aa00a000000092801683abfc028294014155414015432aaaa1c5ee55,0x3d9ca04804d8028000a000e001870007cc2001202f7039c100980050003861c001f288004941dc6cb60341cd880500014001c3309e000f8c40024000500ee09f,0x9af144def7e5b60d7d426e0d3557a6f7a7304d365b007003f4213c03218ee00000009008000cf767281201360000a007003f4213c03218ee000000090001408e,0x5fb9d02613e13d025e737e77e409a10268ce68924f21e20aa9048825debc5137aaac6c6fbc4d63ef5f90f58eb17aab187abd5ee8fbd55a3d150d8a9bdfc77f1d,0x19f7bdc75e38bc61c4fa3c3ff0ff09cdfb9dddd638cd5f0bcfbdef79dfbfe8ffa28a28a1fb9ddddf339b8f70dddf9f9e6f3777ee7ee613e13f3979ce737e77e,0xa09420942aac922ae245ff93fd4039f22aaaaaaf3ffe4ff55924555e60b98e670582cdffc17f965f5f9fcf7777a515d7054aca609de9fe37f8d4186a3803abe1,0xffe0bff0582c160b05249d248fcc498ff93fe4000924792490a7bbfe4ff91bc92394cf9de639b5e48e0787ffdffd39bf73bbbac81994bcfb5959de77effa3fe8,0x8dfe35061a8aab248ab8917fe4ff500e7c8aaaaaabcfff93fd5e491f0453cc1731c794382c319bff82ff022fb82c9f9fcf77775923dc13e0b055959dc13b9e2,0x17a22239be712945d44d2fd9f58f0a255592455c48bff27fa80048aaaaaabdff27faac922aaf516708b28b13c961fff7ff4cb9cdfb9ddde94575454454e77eff,0x36094453d45d6622f40511cd145df455d28a184891259c2b285112444ba89a512244898e0a244891224802453ce136aa9f10cc8946d34d4d46b1f18cee113311,0x14489165558a5749086aa927d52ff179828246aa253cd17f46d574d3bf1aaaaaaa59e2b2c6bbf546d34c6546554631d18c8caa8c4b42f3051241145df458c4332,0x18caa8cc25b1863cf1c433be4bbe4b2cb2efe36e318c63692c6ddb8445288a51630524966094b74a2258e94ed45845a3e8bbe8b188612fd288963684276a2c22,0xd34e2411e592b6002af0f3c70ae9050f7fbe93eb18c636d636915dfc6dc56295d55552cd18893ea251b136d615e30ae9ba747e3127d4668fc677f1b774fdb198,0x121b78ac1c9e0b72d01890345ea0f61960c489b70444580111610b727804458b71477fec5feff8bfb937f88b61218acf505fe2b267e35580df60b75187e2532d1,0xcc964b2592cd48025c1000d600c0c41c1c001c0d700c38379107007770074421ef93fe00e0e000041bd1007a624302158393c1664b24899331db70fc476e0800,0x668534d0a64c9933533264c993214c993264c993264c853264c98dc0722cc8b1dd8c29a69a6853264c993264c992c964b2590a592c853264c992c993264c992c,0x5d6e5bfdffd65a13bc25a62c5adb5fe3e4acb386b06eb4c5ba672ceae63aceeb2ddcb3861861baceeb2b99315ad23ee7eb3f5dfdd6775aff32feaeff23bfc8e6,0x88fb8a447c0dbbb670fd83c7f76c1fc53b047b14bb81b70f52ee1ea5ca42311bc9d8a4a5b165967759d659698ab06d0595d60c2ceeb2dcb03e167759de969567,0x9a6ad315fab7dc2fe62b57f315cc355acad5acaaab31aa69aab2969eaad662ac8efbdfadf23be65aff7ad7bf997c8d5adf7af77770fe37bb8be1fdc23ee29e29,0x28916117fa2ff448912244b2cb4c6ad32caaa00aeb1ab2cad5acb2cfb45656fd5d02bc2ca5a7a9a6d282ad7fbd6bfadff7fff5aff7f59a67f32a96b3f5966356,0x341870aa80165005a5a7a894b55b6b158a5755555129eaa8d89558a8caffaff8c8caa8c1e1e5379247effffe7d937994a2d9811ed4587ee7ec639e737c631d29,0xc65462cb2c6ccb552802bac6acb2b595a82bc5544368296feb5fd6ffbfffac3d744e560979247effffe72d13a2d9fe2364a2c7714a2c6308b08bfd17fa2448b2,0x193fe6c449211998f0fffbffa73ef447811e7389e5fb9dddf33cbcf9dfb39ce7fe8ffa28a28a32a60a2ba25058d5002ca00b5129ea2285629689555588caffaff,0x167c298410addd5bc2850a13910a1428441134c98e904856eeade1427213e0c2eb850a142208993089675cb3ae493a491ffe4ff90002411e24c484492499eeff,0x7ff47ffa3d1f7b9e491fbffffa493ba493b023c71aeeeef3e9f2dd1ed9ddc1ffcffff729427784efd0984e44278444c98f32b21de989131e1110a64c22611088,0x16335e491fbffffb2cb187c08f18c229f767446e8bb06c7a8bbd]) (by decide +kernel)) (A (f7 n44d7_8 (GX 1056 n44m (Y n44a 438 2048 [0x2965ba5be48c909ccef2465ff00a07daec9f573ec85d926c9085eb285ab3b2316195294499f719e1a14ddb6778a006047183971633c665c5f066af866519971,0x915b7004f4a915af6ea9dd4ee180837796855ec0486fe110141db046b0c0522b550c057c19abe7095c1d3014c0530153a801672676427009065ca8c02c924e,0x2418e81209e61ee29249bb33bcf5beb9ee1e9c8fa1dce96fdd3983d74f9eb9d77d68fad32ed32f5ed05c850559ed90164889942b59d90456b0db9307a02c906d,0x14d9210ed650e567644a6efaaef8a10b881880280c5f7dc400e0d8a649370edc3b76008ef1621705c518a19e17ee2f83357c17ee321cc43d4a9df3e863ac748f,0x124b0062592c7cc7d935d73253ae201672676427319075c82363272596e96ec4e62733267bc9885ab58d5d95764fab9f6571225c81a333da95c24b18cb86a3f2,0xeccdaa9dd4c8f2eeeccabebadc6e06350aadffb63310b8aad6a863218c5e6979a51ebe0cd5f179afee26c900b346d823df74d8119258029b9b925995c427b,0x167ca01b80f3ebccbbf78b1b031a85d5c97b5815b78b3f12cc62ddbe2cf8b4a2d28b23d89e2b3db2c6c91132866b3b20a3d61d7261158d920fa51e8a28f5efd,0x5ea552029dd4c8f3aef3f6e01bb5dcf02854b9a81461459f12c0896eae80e968034918d2463422546844a8d22898c998c1a46aca45acf6db63774e9ac0bde2c6,0x31630be3bc7c352a78b4c29bc5ef16df161ea0f16e62f51cee7d16f8b0a7d16f8e16a238f46f1719685b7d16f900bf2ea590197bd4bbdda9264a9d367d1a3700,0x5f45c5c7f1f0d40e2e0985378bdce6a419c5be0d9ea054fa2df2aa2d5440fa2df45eecbe5acef0d4a9e2e66dde2eedb3d40d9c5eec647d16f867d8bc751f45be,0x2fa2e2e3f8f86a071704c29bc5ee722c37d16e62dcc22f73e8b7caa8b5545c081f45be8bdd97cd59de1a953c5ccdbbc5ddb0f51cc5b9dcfa2df070ba8fb8fed9,0x3161ea6e7d16f99903ee3fb65f45ef171f7a99de2e1a953ea419e3c37d162f8bdce4581bea6f08bdccf51ce3a8df08bdc7247d16f954406ea2aa2e1a8fb8fed9,0x1dd1450dd9fbb78d1a406b7ef145f7bc587a81c47fb78bdd2ab4eecdb87a953904370efa6f6f9370f52a7208693bd89b8afa8fa2df0c3c7c136a2c5378b922f7,0x706459ab022894aecabb27d5cfb2aeaede28bbd5bc5c352114503806f1726f110004108b78a2ddbc5d46f8a1bdeadf744df1450dce37b7c9b901ba8aa82a8822,0xe4cf209fa0fc6c000dbfa917c9b87b87bb72a59ab02289483f717d94b3532d4cb5c5f066af8cb532d65244e4e402ce4cec84ec40cb76714e4939f85c92c994b7,0x51451459b4c512a0a254c512a08b218214bd0d1cbd9b8491a9cf0660cc1362c8099ead677ee47d2137267c98b33d9fcff900cf6ce3922264e33b23161f7294,0x1028b3e1bd1a3ba49922e0261a17833e1bb3f7a29790eb44139e46584d832f8eb2f7d34d4d18a6a2a42352ca0a8e306ef5b9d4c452a3bfbc8a541636882f5f05,0x3bedbb1324c4d716d5a3062b3041d6d1649ba499260cfa9867db08cfb930df6c9df26e648273c8c8106406605e9a6a65f74dba92eca967786e06e92648ba62f0,0x34d35346e9b75211a96505bedba5302fde825b751066be1a8dd1459b4c9203854c1c2a08385430df643be5e09cf232c2ac197cb59c1534d4d9ba6dd4d194b361,0xf6c97529a997edbff693a92eca9677c774d26edbdfb0372e98ba49926dd1ef9bdf1a3464dcb964dd97493241ca941ee04ade525f2a88273c8cb0bb065f3565ef,0x11a16ea348a267b6ffda4e5e9a6a65f1dd349b805d9019ddb7bf606e92648ba62edba3df37be3468c9ba49922e593765c395283dc095bca4be551662059ed9,0x5cc473dea66f501ba9a6a700374d7ab767881b00370040ddef526bd402602004fd0dc0103440d74d771a16ea9af50d0b750130d0b758005bac37103440ddcb75,0x1398a1eafa6e28f2088e6a4ddf95d6ed06ddb93766775bea4df172fa2b93840e75dcc1eaf9eb9df4e74dfbe585fb978e5901ccb0bf72c2fddc2fdd65c9bb9cbcb,0x646a54a953091c8e12391c8e4673105feee64d3e7af2f38e99a28b5bbd1bb8ffb283feebe04e702d3988e1c899b581605ab4b4d5a0feb683fada6e9769c7d577,0x1799892c915278e3e8cc4ccd268e58e2a1a54a953b8194a952a54ee7e154a9829dca69c00dc06e5202953b94b74bb9ded52a54a976f54c009fa0a54ee91a991ee,0x59ebb3767741ea54fa90d25993664d9b366ccbf4edadfe267b678f1d91c6121e5fb70b1eecae9636542bac62bb135c4c49916fefd9d99e3c764718487b135c,0xee167a1414751757fb4966282973d9b366ccedc46b2381e43da76599d770d1ce9ef0639bb68e31d6ad5ab45c517dea07a81bf3fda953ea42d27fb52a7d486e1,0x1ff170fd3d6b29e0a6c5383653615302480a4324b1f9d61cfb736b9df7d9259b2963a9bb64e05462a6ed8932b243c952a6479373243887e311fe1f7fad2281dfe,0x17c37ce6271fe9febc0aba395eabb46497fed2d2d1887ebf9ac3850957f7645dff7fb4eae7cf9bfcdfff8077fdfffbfffff8136015ffad39dadcc56477fd8cdff,0x1af55da7fda7cb34cda923dda976de6fe6f3da9fd5f9353ec7e53fdfedff7ffefffffe03ddabfffe02dacdcdadcf5ffff663ab8ff4bfd2cffd62d0b76bffa7a43,0x871ab9b39ac2a1c1cfbf9af873fabae1cfee873f0e7f01a87100afc3838383abf8d5877c60e6457e37cb34cdab5cf5cf5fe653f4f4eb9c7fa7e70e408b89cd7,0x7743421a1754550d7c057c21a1a10fada7b7c7d7e97fa4e11df66baa5b987ed2c79fe9d7bf1775099a0651e2a85bf13df89f8c56be4eb27e13e7cd8fb039245,0xbdd2fe9f4eff1a84fd1b837742ef2bf311cc5d5301bda0f1d7afa7a6be7ccd5d3213fc5feaa1795f9214a74d2a4bfaeaada0507fff04fe1b560a1989a5fc2075,0x18aa79cd599093424fc4d9535d27593f09dd531ac5e9898c4eae9e9ffe61b3a6bffaf9bfcdf398d42d783d7473cb4f2d3569754c3f73999ac5497e715e6e6ac3,0xd42d7f134d4d16d2bb4f2d109c0c78760e49baab681692c7e1ec1925961b4c87b75455a48af31c7db75604330a9974308e98f7ef5fb5d74bfd2f8fa8a28257b,0x1c1213818f0ec1c92c4da93d338a970cbf49763f1f892cb0c6da5de72f75455a497e9e92e63dc9a534ebac4ba783d07735fa7a76a3574d7b557ae70e414b89c,0x6c3614d36194ef39aa0c560557560a53d24b0740e87bfbad0f3b02373d074ee7e0fe2fe2c3187142a82f469f37163521249c1586c29a6c329de735416ac0aaea,0xc6db33a8afa48ae63a15705a8632d2bf0b961ae1aac13f8ffcc7a1541aa34f9b9cfda15705a863182ca7a11b0d707f1ff87142a833469f3739da6a4249382,0x9fe89b71a6c6db33a8afa48ae634250c57f958f2611f54fe995b40b4fa760ba0e57ec8a85c8da36cada61c47146c3ea623ecc88f5a7d7fbf87fe9a3fd136e34d,0x77e31870d0c623d301c34307ae9d1f4892af86ff4e0381e32de8c3043d07a96fa4304386860fcd1f9a30f5e07e74f4efde60061f531163d66446c7bfeba817a,0x30fa988b22b3223d74eba5ffdd5a7a7044db8d3636d99d77e27bf13d277ee9e9])) (by decide +kernel)) (f7 n44d7_9 (G 1056 n44g (Y n44j 438 2048 [0x35fc0a7b185e290a14705cb13122082b27cca2c4c4111283496007c6111283d11d91041a8b8d0882204222546b116262441a0d068342206a20d25258c41a0b8d,0x164fec0d269a5434aee4104bf0d7726411007ce476c190ce0d7aef1e035ebd772cea33a8f14b39ace6b9afdfbe29e538dbf02985ee15e2940ccef279783c780d7,0x75d87835e3b0d56519ba3dda06cf3b3cb079651ec1a04a60f2c3a6d596f6f1ee099d3d2374c664111b34f133302bcc89d772e6b9952660f7c6c11a8088ea1a54,0xba6332cd3c4d8409f805e2753f95426a8d44d4748201027c45413a8c97da0340a8c2b124fed37599327661b30f0b5836811fb41acde0ef0134dc99a1f82c1a,0x933cd4079681ab40fe4f3e16af3dde5e7f93c933cb26f680d01e581325ef74c06fa80e9a892bea1354a8151d24c264c26f6b1677accf595e4cc202f933a58540,0x1441b97827f04f3760f2cc4ef2c1ed66b5035809faa4bfefe16ac43d88f93406fa804daa13f2626f0b559feb37d65fb42f615018785ab080ffe16bb4dc998403f,0x76c1ec7efcfcd4f7b1ee3b7eea51da3557f31de2904023b9b53b80804f3f72499fb4dd664c9801591e06f8f06cc01816758070c4761ab40feec21b3783ffb30,0x54b9afc5c5588c37b6bb792b89befdeae6bdfbb525ac579f9c1af702bc577077b49ef476e79b9acaa9ac51d3ca2f3dde7b81e7ce433f68820bd181aabf9b9db,0xb12fb9214ff192e1f5abea0fd1b923e32827ecfbe027c0c206172f56fd5bf193cfab6f3eadd7720828c53219c1af5de3c06bb9327260729a354b9af5dcf1713c,0xebd4e87f76b56b599f81aab89bd5f5ab58a8bb81078405383bb88b902317703595535a8f777944e87911e8079cacc53c92778e937c7f197740c77a3b5af8c81,0x3291955434ea51d4a451089d407528772e6a720b9a8bbbeaaaa11a46d503bc7d8103ed52aa9557af5035c61d4b9a8bbbeaaee6aa846d5b0207daa5552b35eaf2,0x11dde20a928ef0ef15251c13a51c13a50781de077781fa3f5de247f2e40dc9149ff5436e50d26c1572e4f7d6d00372da0af039da0da080dfb4360da04651d0372,0x3164599fb9fa42cfd91d5b34756cd33f638b22c34cfd1ded4188eb35414f813d7d504fc76ea9b8782a82a5cdeb2b23f601fb540df59684c0d09811f00f02c8fd,0xc591c5919ab7d24dba491bd8b22c924304f37304e663963960f7c6e37a74922cd8cc591edc5924591c592491c72c71cb02be3cfd1a273f4d5bcfd])) (by decide +kernel))))))
  have e7:594 = n44d7.length:=by decide +kernel
  have f8:=S n44cfg (nx:=n44x7) q7 e7 rfl
  have q8:L n44T 8 n44d8:=(A (A (f8 n44d8_0 (G 1056 n44g (Y n44j 438 2048 [0x8dd81cdb7d4c43b12633a998dff54c3d3530ec5c476810204c5be1040931882b8855d084824dfe98bcbcbbc2f3f0cb072f2c1c1248f665f88200332fc4b8502,0xbd8f56197b7761dace1a084c501da40e69061036ff6a0849dab5ab4b9950ab8a0d5ad2a838bf42003dbb5b1da82108c9fe5212a6a0374c1ba64bbfccb07ff47,0x11b130989789434696da5b4dcfad4b6c9c6b46b2b2b284c4bcdb530e19b8f4a4f65098978a61c393d97a7e9ac95a3248a50e8612b52b4374a95a95a66cba50ed,0x28774315b708f6d6ad938d68d3b27938ba8771b6f14c2c327f77b85d78a428593d96c61e65a32946256a5b76d0c0d68d686de8d68d6f512a8cc3b76b3dbb4684,0x6a621d89319d4cc6ffaa61e9a98762e23ac5fe040b55be1040931882b8855d7c2410c5c7049bfd317971cbbcfc2f3f0cb072f2c1c13981398b85020545c21542,0x353939cd54f4e3ad3132d5fcb168f3a703e747b4114ce1fea98283f11eaaee7f9487735c1141f747491ef0f6ad5f1fbd08374c1ba64bbfccb07ff471bb039bdf,0xf7b562f067af1eeccbebdeeed77ef77bbddeef779aefdeef6be053efe1421be790f9e7ca6ac5bdce0fcefbb55beecf5e3af7f0c5787862bc3bf8784035f0fe6a,0x197565acaca03658e89ad09e7d8516e2b711458e58e70beb7792b61f78eb599b33219d4a7401d1053d33a6265f8df7e535ca653bd97b98385fdf677efde0499de,0x3309dc2613b43b85529f477deb17db78afafb1535bb2dcec93b679db3cec93a30f65b9d769e38d3b45bc73b1dbd13afa8af44becd9d9afaf44cecc4cb12aaa5d,0x47806a30ec358c8dd580ef75b90f7240c7556d847d8aad8f3a8267504b80ee03b48ed385b8ee155bec3b565b6acb73ad451dc2a37bf14e2f9c2f1ede2dbc57d,0x25e24ba9e1d6d7baddeaef70f814cdffeddce279d2eec53800f0029b177ab189c738bf5310ec453d56ead56f567ab08f2998ecf26cff962621d5d8fad580c5b,0x11f61ea801f6a9887621ff9f27564ff9c7c9e4e213e4e5d89fcb1310f125d97763a24489fcb1314bb1221cbf9187fe761c69762303ff3003b03e4ce663b33bf9,0xede63222cc8be145e5810538c7c6e6f8991025d2df3cef3f9b639e732279cc89e7f35d5d250df31221914432254db3e658e5e3a244aaa68e892eff31363aa80,0x31363a2303bf962621f2793ddc9eee4cec9bae39f2b6cd9f72b94896b3361bbb074031b176cf82b94605c7c9febcd1adf2c644b2c5c700645b4019117f3cfe6,0x337a989887dd14a965b761ee8e29bb531310fba29ba7431d6596187a861eaabf9fe56587dd141d5a0ae26b1355b64bb4a27676d01b776f76c06c7e55fcd513f9,0x8fd99eedfac44b76e66764eecfdeddc9d8c3eddec38ddbebbdade8ef6b7a3bd849cdee6893a3b592a965aaaa27f2b0eb54c43b155b0fb54b0f2eac7433bf9d8e,0x8efa39e8ec07d877a3ec7e2a3aa7e301fbda776ee747701e020076a3333ad77e7e63eddee3b126e16e3f9d5b5bcdc7ef6b7b7a3b127bc4ee1b0931fcea9425b,0x11ea976234640968edc1c987f3b1db8ab61f6a988762ab61f6a9887621cfcda26ad8fc75db44baeda24794eba5d33fcb13111a04ec7e2a3aa7e301c61f61f61c6,0x6ddacacac95f72b6f789b78653038927d45d14416f014547561eec9ecb630c3b46ca5ab6a35a777ad4b296b169d6ad6b169761b55ef5ab6aced6794b4fca8fc,0xa264cb9af346e2e24507873bcc9993d90276fe69ccf9bc5c5ccf919b169db49ff26d82db52973d518ba2a6af0d00443e37b85d4bdc90bb2ea43dab5ab5b2780,0x1520b973503376d4f1710e0b9a9e1d0f18c99735ce6fcde2e2e63c528c53b152f2b0a54a76f914a99a3296632980222fdb2f6cb92439fed49b75dcbc3a1e31cef,0x7a1d9fdba4664c991c2280264221c49ec8c9a711a6e3bf70fb7ae47db01fee3713d1ebb232e69fa8f64746dac17c71b1f734a54a9aee5e297f1fc3a3ed3f80a9,0x18ccc26254993cdf18e0221c49eca3326934ec78e0d269a4d34dc7dd9b8f484d23bb1361c8fb65bfdc6e028d566feac65828e8db59ff8e232f31345e8f533af4,0x1db84c4bc5264cc9eca1312f14993327b2426f1711d7f3abf378b8b99f23362d3b6d53e4dbdbb5ab7b53f18bcc556a7e34d5e18b325ee3b3d3a1dcfdba193238,0x46b46b2b2b284c4bcdb5264cc9eca1312f14f17149eca69d6fe2e2e65a3293b6ed8f6ed1d6d81ad1ad6b1f20d68d6f512d5bf6e6eddacf6ccbb65c921e0f6a4,0x84464c9def8ceefc9eca1312f14993327b2438b8b8b8b99df63b1acdb6c7f26d976a7e3356f6a7fb7eedbb668ca8c7ad8cf2d53098978a64b64b4f0fb525b27,0x18e8d9243d3ed496564329a8104e878c73bde1932e6bf1717171732fcb7df1bba3362f58db727f26db57f2fb78ad9b65d19a333600cc09243c7ed48329401db,0x64b64b4f57b525b271ad1acacaca1312f36d4993327b284c4bc53c5c527b2e2e2a2e65a329dbb76368c80c86ddbb76cd1addbc4a0f2198073be8d3264f2f9e4f,0x16a4b64e35a359595942625e6da932664f65098978a78b8a4f65c5c5ccb76c22dbb63dbb68906b5ac7b54f1b6ed7b3ed8fc6dbb66eddb376ed3d6d4c2625e29,0x5c2bb80ef36d499328b857701de29e2e2e2e2e64e9229069ddb08b6e763db9d6b3ed57c6db9d7b5ed93c6db9d9bb73b376e74f5b19e5aa61312f14c96c969eaf,0x678d3a9e3478d6a6493249b71eaf0b286ea2a26e80dcfb73a6f81b8f0f9e0f6e3d7e78fdbae139d371d5c276e927649d3d5ed48e1cc793aa6418170aee0e76c1,0x13a25ab7edcddbb55dbb4ea79d2f3a7edc7abc2c3d1edd005901e7f6e596e3b5e1605878bdb8e8f9cff3dbe7a7db8ecfac9dcf3a0b0ea78d6e44371d4074943a,0x9eb633cb54c2625e2992d92d3d7ed496c9c6b46b2b2b284c4bcdb5264c9dff8e4f65098978a78b8a4f65c5c5ccb76c22dbb63dbb7b5b7a35a35af67e41ad1ad,0x51a8cea54a93a1fb75dc99327b3e35346a97f1fc3dbed480d7aef1e035ebd773c5c4f14f17139aed29bf2fa3c6db53b153b15218bd52a5f9fc8a54cd194aa329,0x13f9fa9f2f3edfaeddcfdfea7ebfb9fff40ecbdcf4ff7abdd87bf7ee7d7cf9ff877d74fcfeac5e1b3630ec61eeb77ef6ac08f2881eac35dd80c3dd55bd7bb361,0x129eba7e3e4fa8bb9a68669f84a5475765734e4f65b1842da377adb56f51ad3b54ad4b296b16d9edb3dac5a5dad46b7a895601deb734f5676b3d734edd8c22ef7,0x2c5b1e01a8c3b0d632375603bdd6e43dc9031f34d847d99a63c03dc7f7edee8784dc7805b00b500fc03826d93f04da803ecacac9a57dcadad773e9e7cbf34f5,0x7c102794cfaf9f4f3e7fe0533effb77407e80bc79b8f00d6003a06f8070494d8bbd5c123a05fa98876229e69d59a7aec611e52a3abb2b9a63b1310eaec7d6ac0,0xc923f9d3a74e88b82320e429d214ec8e647f084422110884422110acf24ec924ea992764793bd11927634649db3a324ed9d19274848cd9d9a8c93ad6cd8d6b00,0x1e9910ba6442e9906c376792890f89e493a49d24b3c9679085210a46a49d0dd9e49d9275fc9d9275192405c11907e93bd2764732480b82320f679db3cec8e64,0x18675ac5b67b56b58b4bacadaaac5ed596676b3dd14b504b5220cf6a46b6e8d49d3a48d209412d48823d03fa0ef417f2209fe9d1057b52884d4842214842e842,0xda3c3b52b5623521d6b56b5087ac6fcf6c9f6b76b2b2b2596b507fdab0f379b8eb435a4f65ba2882cb0e29ba3eec3dd93d96e8a6e8a43b46976d5871ad3964ad,0x1697a7a6012ea99cdfaa67ae3faa6a6fbe8f853dc3c2141415c42aebfd681024d9fb02049c3e3e13b85e563841277f63841247f665f88200332fc4b8502587b76,0xeb58857deebb185ed6214facacac61d9b1842850a142856b5d8fb3d858763f2f7cde17e6d8057a15030ac215842e78c96f39c9e8b8de8e7a3bccd3b312c698d8,0x6ea99cdfaa6737ea9a9bef9870f0824f708505710aba68b0499fcb049c7d32ff09dc2c204c20491bd997e20800ccbf105c342efde3d75d3d872618d5d815f2f9,0x19af99b126c04d91f311f311f28cdb60e88f960e7cb39ace69d1221ca24489122448934e9b113d113de68f6fa221bff321af8913ccd2877d89634a1cf69696904,0x632fc2f3f0bcac70824f1ec708273027302fbe8f84ee10ae10a0a0ae215c428281505c1028e8d66447ca3119136da8093680928d92390689126e4e6f3327c5b1,0x15e5353c890e9d2a0ea7735c1585f34eddf4f897678de6325bce727a2e37a39e8ef334ecc4b1a6361a5e9e9804baa6737ea99eb8fea9a99a2c16c5821b841270f,0x5e90d79ce6ba28f9b49cda4e6aeef191878cccdb91adbaee5e22af6622727aa77a453e753b9af346a4e6d2734b19a2f6d18d3b6943e4db05b6a52efaa317454d,0x2927984c239997399973a2020d772ccdb7a1817f21a0a9520b973503376d4d26f4f549b9aed3c33bc78a762f4f2b0a54a79f914a99a32967b60d4f11578c727a,0x180806119fc0311c0308cbe018398398679367936793c9b3c9c6cce6673331acd868e6ca68f39b2cc6ca63f462a5f85a5b300f585726afebf4d94f2782ba6917,0x1606611a78cc0d5dcce06ef22a99754bb9afc5cc317fd0219a2fe46231a76d28fb1b79ca5c666bc37814fba793ce6b82c1bd9f0aacf858b78c5f71b88912244,0x51afd36d2d3f7d9ecf67b3c09754d4d4d4c5b3ee0a859e9c6b38d67138d67138d7394bce356738d78ce35fbe0408102e10ae21574c5fe705c10cd16cc4631cc,0x105fc8682a5482e5cd40cddb52ce6b39ae6bc354c354f0a28c53b152f2b0a54a7af914a99a32967b60d4f27034e0bce0bb9af389c179c4e0bb19f1a7031713e69,0xfe92c1240f2c14e38521fa3dfe1049e049e04c204c20409754ce6fd53535353027339817e92c1320f2c131efe13b85e7e19670cb38428151332fc51041a81db,0x2f2b073100c33377ecff4b3425e847d980000cf26cce66c43363f49747fe5d937a43f47be9e4f309840000332ce67a3affa23cf13ccd28f3d89634a3bf696969,0x3faa6737ea9a981231f2ee600177302fbe61c3c2092e10a0a0a0a0466f84282b8855d7e939be90bff4fe93920f9c8a3ce47de77e9795848bef2b0f2bcac244f,0x209cce605f7c370820498b8a2e10ae215c7e8f6fa2249ff3229f8913ccd292fd89634a4af69696968b049a7cb04370824e3e997cbf0bcfc2c204c20409754ce6,0x1a62ffa2fde703faa793cc2610dc2c7bd9f0aacf8514b81ba63c532c33ae1e3c06bd768b04d160862e8a78127813cac244127bf61225fea914cc6e2a69a99cd7,0x2f9a22250e2529d0076db1ffc99dbbe99de63e5eafc73bd277968afd56cba6e9c488c254f602b0d2d296bd29fb4aa5d52fb65e70c0e154cbaa5d52ea97a6a6a6,0x6ebedc1710e5b6cc66406d00c46c19fe73b6391b7c6a977a2e37a54bf99989cbdf2cc7a7a3ade0e803b8c7c727938df349e4e933963b63a88d3c9170d52fe6,0xdd7df0cafc937de7f379a594dfc963cb694abed1615f7c24b0af82be0af93139fa66ffbcde64c622c12e97812e96f82ad0af9c0f97e6f3196cbe641fc7e109,0x6d4f2b2d5a0adf2ae196950acb93d954c8bf2676efa6779be195f82fc17e96256f6be0afbe4c0bf16258a631160974bc0974d7d3132e7bcde632d97cc87ee953,0x654a89b1d899f9e779ce500c46c4040259fda00ca39f8d52e9804aa5fcdfce3cbb2ea74f8ff9393d16f4927ce1bb1310fc63e393c9c749e4e9339bc7ab4f1952,0x17d43552e989afc754bae2bb933a75f69277a3b19d9cd7e32b8b529a94d4d9536534672f6aa76aa5d70d19ed717f6a4df33a4efd8ced27b20591fca475f3654d,0x69bd8c2d2d258822c414e0bebb016c05b016c0409754ddff54d4d4d4c099eacf505f7d44af082040817085710abadb2fe18b19f2f932d30d3095fdac630fa,0xc532dbecd7d32dc57d596e2bc2f4abed45924b3c5b3e3248bc5b4b5e94fe8b78e2c76f445db8ac93deb91dfbecd8bcca6bd73ebd7452fbfd1153d8c258b4a5bf,0x64b78edc6b7d8be8defc5509e95bda8b2498c8b8cc649146469e3288f503e96bd29f8d15197dbc7163b7495f15f653eb4fa427d90632dcd7d32d8cfb1bedbcd,0x6ce5d9f18883cba25bfd2d4b65bcefff52c796b1725b4b7e953e892b16b49a0b7d16c97feb91e7f1142e8853ebb8fd716d207f912bfe324e67318698ede3b7,0xe3318933cb68bff4bff4b68b691afb4a27d417a5bf4a9ed168cfe4ec5ed2525f826338969965a6bc5a6085a72b8969b5c6e7e3265165a7c65712d32ddbfa52f,0x3b6a78b894a27f1a68c00199edd705cd4f1191224433632307065d9bc5c4c34a23f449ed257fc63459cff7d7fa5ed27693fe97252cfec5b5276928e3d1bfe30b,0x16677eb2677ea2338066c2793cc0e89c31384e88c2611cccb9cccba208353c79b68cff5a52a5377f31e3c528c53219c178f01af5d4bca3308a7ff1a4780d40cd,0x1dc6cf98912225ef88d1d113579d11991131fa313dc30100c27df8062380613e7c03073073111a600e69679367936793c9b3c9c6cce])) (by decide +kernel)) (f8 n44d8_1 (GX 1056 n44m (Y n44a 438 2048 [0x3ae67de9813b4fe0e27f075c1d707e41e6d7323dfe6e607c13d7c13b7c13ebcd7f3cd7379ccffb7e73737b7e159be02fbcfbda7a1d661f9805e05e7fc79ff1e,0x75cc8f7f9b981f04f5f04edf04faf35fcf35cde733fbce6e6f6fc1c7e02fbcfbd2148baf733ef02f02f3fe3cff8f698fe6f9d737c8fcdf3ae61dfe67f99fe6f9,0x7b7bfdfd3da7ff79f82c6798c0bf799351bd51edf2b78a3ac6f5f06f57b4c7f37ceb9be47e6f9d730eff33fccff33fccfbd302769fc1c4fe0eb83ae0befc1e6,0x11d54150547550404fc1ac055a3c7551c7551d551ea22a81a3aac408ef83a07c2de77e783bad7e783bad7e0e3ba93f3c1dd47f35e3fe0e3f01efb1db5e7db5335,0x1e679fd272ba4bd5fe6d733e3d6be7f7d1f513fb769edbfdd67d29f3a9aed7df63caf67428e9d6f63ca8fa7d3a2ea8b6ebbfb55a60a97efca2aa3fca72ba71fb,0x1383d6e2707ad383d683cdae6047ad1f43d6ea21dfe6e67fdb13d7db13b7cf6f5cde735a7b63da13f6f43fb7ae6e6b4f6fdb2b37db1eb44ed7f17d31dd3dcda,0x18142a8b9d0450a964250ac1089d0bf086430efb477f3f7e17db539d4cd5fc4a1ef86423fb04285609ae6c75f9bbd71f439c3cd8bfae67d9b987e6f91df1c4ed,0x143df0c8481608386c10378da07826bb01d18da0936d7bf58986a0fa313b9f413f8c0048060028028c6d18dc1435c6ca258208a258283bba1a10d0f1050ac3c,0x301e7c5d6261a83e8b9d04fe3001201800a008ac6e18dc1044f6c1425dd0d086878828761e40a1d45ce822874b2128760844e85f84321877da36a0d91213f89,0x30d6e8684343cf6f50f2169edfb7b84ed85a6bdbd43dbe6e6f6e10d0d04c974f435079f13b773fa4e974fae6e64375f843434120d13fb769edbe1bc6d03c135d,0xf364f44cb18f9b7a09aec1e6dd4e9b6c1b69d6f78ebe2634854b132c4cb7cc3501e1a80f0d6ed6ed7e6d733f0efe61a7d7340e40186a00c0e40e4143dc4e055a,0x128eaf1dd5f79f7817817921df1e1bd7c7999b7db6ed2dbc3f41bf0d41f0f553ea17dd71faa3ec10d42dec041821b6e7ad6db6e34df032d0f21de02dbbbc05ac4,0x1489471d2638e931c76b3eb6b1e547957d3a57d17d45975e986be3ca8eaa0a89a3aa82ff5e0be09fc1f0775f0775f0775afc1dd6bf04fe3fe0e3f011c15e4e75e,0x11cb4b0e5a5872ded0458942d0145d8fd8f5195ab16b1d7711cd443eb8e4cb13ec9aa89c4393cb6213ca393d13b4ecdb55077b880402887ed511540d4f975d0e5,0x1efbc6fbc4058a7eb8df78a87b8f7dca765804589f5ec9f52c589f5efb27d4b1627d7b2d89627d5405010090f5c6fbc6d435c6fb20f544d50553ed9443b522d,0xbcfebcf1f31226dcecb242fe92dad16b2ced627589da5b7236c0b91b6585d2498f172c95a0431e8e191f275ab135df47d0f5195eb8da25a89af6a1680bbece8d,0x1409eef7cbca17384eae37e3e771fe473fe3ba5ba5afdbf8bffa1c23c8bb13e7f7eb09eb09f4e4c4e4df63fa66b4faadf867131be9d9817f40e9e7f54fea9fff,0x17f5cbe8bbe9bd9f2e0481748be9cbbf217d17ac5fe711f11f8df8dc2af986e96e91ff13fe25d36f97f9c6b09eb09c4efe90fe677ad9f946e70b67f733a9ff5c,0x275336fa6f937d37c9beb93dec4b4dfe5363ee1cbe8bc3504dee2e70b9c8290b89c81786a1adc5f726f717869f5f7434340beb75a26f71786ab6e868685613d6,0x4e458ef1687d0e7fd45ac77d7de2bb716e3e87d71f7edbf16f8881bc7d37eb8fbb7b7ee4cb13ec990443d883efae4ed3726346936fd7c77d7ef78b739beb78b7,0xd194a3bd1a3ba44091730f550875c4b8058875037c59f26f452f21d68e3b8bf7c7793706d802f8eef3ee2017db7db603bef7c68c9be3464df10153754024df7,0xbe4c9852716be2febf6febd6fed7fbe757e8fe238febbf7f5eb27593b47cfe7f4b14b7c7748bb3fb00ba54017c775217100befdec06c077ba440917a3897031,0x5ffce9c17ef3f9f90aaf7be74fe57e57f3dca77a1f439c3ac5fd69f5a7d7fbe3e87d766ece4589c88e447221f516a21df8b4e4cb13ec9da13b41ec41c9eb93b4,0xc0275431fc3fc3f22fc8bfb1fdfe27f7faeff5dfbf22feb7f3faff952375af7dfd22fbf9fd6feb54af6ac4faaf5eb91ad58e3adf8afd1c3a384083bef013e41,0xa2b8636852d54add7a2b45687be19173a088f52c848f5821c5091eb086430cbc7f9ca1546c8d7c1f8708e20fa0180bd02f803f3d7da2b455ef636823d61e23c,0x974a2ab6615b30fbee70b723ae7ed134ad6f7dcecdc0715f7fdef7bdfff45ffd5d00e1a29ef7bd18dc31b7bee7414a3df8dc31b8208b3d8294bba1a10d0ee83b,0x7bed12d447552553f7b52f6514cdecba52c58ba5efb2c5bb2d8962e94b174a58ba57d5dc8fa8ced33b4c857d5dd5eaf5753b65147d53550b553950fd2e94b16,0xf7de40db3eaca4c993bea32172db2178bc3903db2d8393269d4342f726cf43441722e94354c95032e972edf51d2bdbeaedf576fabbc5515c7bee53bedf53ea,0x1cb1caae1e21a9eb93eaca0a86c320d2c4353172ab87570d4dd4edd90689aa24aa96aa0a1a528916caae1960cba54e2e977174b9065ab83aec6b92ae2e96b8ba5,0x6b40bc8978434342b5a56b41cbbe5f45f62f2301cbf05f82ef9706070bea00977a1597ae0f17d43c2fe42d0bd5df5642fe6eae2fabb6d38ea57d511837d41bea,0x18ab6670cd99c307e0302480f01f0cabbfe03e1828ed7c29322cf24585f50c605d369be205e45367218c0bc350d6e2f04937b8bc18f817912f08686817dc5e1a,0x15595f1d13d7d585557477d555f991f89f3fbe4cb13ec7b10727a26f9334749c44c4e4df660626924c886c7e1ec1b2d321ea13fa125922a4f049b0dd5a4d1c63,0x14f026d22fc8cd5a9f235c8a7d691953f84f0227ea453e453e453e4e13f84fe13c089e28a8113fb1fb1f4fa71e47d56dd0fdc912afb2443c912aeb10efc5a7edf,0x3e37fcfd3f9ed08e7f9ef9cff3fe7cfc47cfc47cfd78f5e37979c76cf38ef1bce3b4f3e3d93f64ff1e93f5d3f1c9f8e4f85d685d6f1d685f8e175a17593e170b,0x1f1be73fe7c6ff9eff9fe37fcfd3f9f5f8dff3e87bf9ff3ce7f9e73fcfc455311dbc62fee23e3f1aaaaf89c5fd7f117fc788893b889cff3f11c47cf7fcf7fcf,0xbd5bd5bc23a4b5e963d5bd5bdd0bcf1ef3c798f62c6ed6b7877b4f5c7e0cc394a0cc7fcc78f78f6bc7af19c3e356571f9f181363f9cfc4fe73fc7a39fa3d5e3,0x322893844120941af155a2be11c506cfa35f400e334aebe826458f145c514709efc42287ec8a72b62c23150482231ac56275c57c57c3f9fd383883af47eab7ab,0xeb8d20ea451cf28790b7559dd9e5e50f2f216ee9e42dde2be1004dc7ae8d7405ba80b759b91435b89916b21ac86b21ad978301100446dc0ae11c22451ae11228,0x2e741d2b7e8534e72c505cb8b796732ce65eb2f597a1414b4b9ee72f2dcf7aee71d772ea6c47539ab9cd789c8faee75c773ae29269cda6593724f2f4e787f44,0x76455c5fb6db23646c8d91b23b03646206c8db65326c85443b21510ec88b670e62722db1f2b8a62dfa146fd0a378a1c6fd0a378a69be2db9c5c9c7271cebb9d7,0x195e50094010cfd80429a2a68a946d4559dd94a946ca68a9c68ab1a8175771818a2511b075b47653b336a885510a977eccdaa21010eca50aa48f2f7555d5ddb6,0x8389c05febc1d7075c17fa7a41f05b5f042f2bf2bf35e6bcd74f4da6fde0e3f01ef5dec75de7cb75c7d77b5c77b5fd3973fd03a79fa539a05fbd69e56f57e69e,0xe2436086c10de5f1ce8e867edf0c9abe1dbe7cd3f38e1bae63121be036086c10d86e57f8657f86bc6b1098f7a63a717f5d2feba5fdd32092bf3ae97fa74e211c,0x83e16f3b1c9f83f9af1ff3bff80f6f2bbaf0f57bc51abaaf3ef3ef02f02f78f78f207ec57ca07f91d08f5734140e8f571411c195fbf9d5e5f9c70dabab318998,0x29e9f242e485a7edfab865776e3e79c98ee163d79e161d4faf86716b59556254f91675901cdadc42c1cde3b1fb1f4fa71dfd0fdc80abeb2023c80abdb10ef83a,0x8773da4c72c9b263b9c98e591413cf64f58d53f9a29a9eb2eac5a9f8e4fc727ec9f227f3913d685913f1c9f8e4f914f85aa42f6e74242f9c2c49d85e393e170b,0x6b4887e48863811e76669bb4089fc2c3bc2798e6ed0227f12709ef3cb6b5ab56ad596057eb56ad5ab238d9038111f22d06bcd1c1b44aff0f52eb7f8ad77f1b73,0x786895f9124c8875b8af896e5d5b4e8981e43da76599d770d1cb0ef0639bb68e31d657f6b56ad5b60f80f60f8b4f01810d5d0780f80da4579e03e031475a2591,0x7b67cfe9a1df82cce5ac4ccd16bccc49d5333c1931fc1c7023ceccd376e89270b1298e6edd11655e162579e5b5ad5ab56ad5ab56671b307020ba45b45799179f,0x1da0fd9845b97b17065a3d41222f7aa410c21f5b4f6f8fc6b87f89167d7c77d9a2eea1332d2a3c542ea2aa3bf69d7e9d74acbba58b4c7589d627bf13df89b07,0x78dc32b6d1d172cb3b5ab56ac1f01ed8018083f01f1838c1221c8875b80e44384c7bc438dd241f83f097f4698fd5fddb2c6b5b72a375a82e127ad98714bfbee7,0x87b4ecb33aee1a3963de0c7376d1c63ad5ab56d83e03d83e2d3c060491e780da456834081bdbada28103ad221d6910e1f531381f80de43da34d97d68dda39665,0x70fbfc3c5cab528eb4ae1fae2828b22e911c94a4e655b9e282973ee793b9e4fbb4b6d70c910fa4e87146935a159955ee56d3665527b193d8e5b9756d3a26079,0x1532391aa48d51d3d751760f60eae2fd83d83d8337376521ec1836ca5b7b07b6ca5a5568776db60deed6d576db60d5247b06a923d830e21f8c479c3eff0fa6614,0xbcf01f01d0f689646b48875c886f2f23f4ebb4f0530f6538168dd94d4ea60dbd80d94ec1ac1b8166d446dbefbe6f6d94a95937691e0540d5376d82548c391a9,0x5b6b8687be3b41ee87e9cb9fa897eb625124f63af6396e5d5b4e8981e43da76599d770d1cb2af0639bb68e31d6ad5ab6c1f01ec1f169e03021a9aff80f80dedd,0x17b43dc7e08b9cc57fa07fded0ece992d74f74d7e795c90b3d6a2aacc88f5d3ae95a7743e99ba4ff44db8d3544ad4a3c582675df89efc4f49dfba7a77e31f769,0x5ea3851dae45ee2b013c02578d7b56fb31d324b5e19c2d9b5bec7bfc5febc5da7e8dd78d6214848b2eabd575bd74ebfa58b5eeb5efeb7faf8a36b7ac58fe7c7,0xeb879797fb3cbf79797fa797ef3a23fe2b7f3fb4faadfe2bd116c5e16b5e2b7f5bfaeb575abad5d6af44adc575abac2bf6026c041f87b8d48cb2034755de68e,0xbf63fadc47f5a36b728bb546fea238a92e222fa8b6ebf55d6dfd6dfd681204e20af8a35c4adeb16495ad9b5b1e8dadaa2e5af6b713588d8f91d809b013404,0x1acdf5af6ad1754574515af55bfadfd6a95ed5da57aac71d6fc57edc6dc6b8d70472bfe16dd79e16c55ad785c16be2b715f1aa3ed511dae6b152515dd50b96ed,0xeabd6bf5d35f4da6fd58e3adff7afd38ebf4ffeb8fafd3ae3f4ebfa72e7fa7fae97ed4e6971bfe9b4dfabe9d7eba76d63ad88e57eb7e91caff4472bf5bd4e3f,0xae2ab86b1e472bfd2e3a71fda6bf55e35884c7a2ca7574e3afd38eabd6bfa57155c34eae93aba75c4238ff1382ed7bfd77faefce2e37fd3ae917562dad621623,0x1845b8f0d45bb40bbc506d7778a0aadc9c09ef142b3ef6b94d63a45f517545b712395fae5a4728bb5eff4472bf5c94e3fac515af1c47695eab1c75bfc758e88dd,0x1c7780d2f2f30d0a6f0c778b5bc5bc5bc22de214de2dee8b7020dd1451450df42828b9aef73f745b8106e8ae7c371414dee7aaae7aabbde2863bc508a2dc7de2,0x17943cbcbfd3cbfa3a0baf48d568af8448a2b45689916b21ac86450d6e10d6435b09c4fcfb23840f228d48a00920204455de409f3f08afe7ac87844afe11bc50,0x76db767977db26db77db254df6c9537db2a0d7a2b66be19e3ef94f75f40ff19a56b1584e12f8a384f7e3f7bf645399b1611c170482235c56c04451dae10f2ff6,0xedba9cb6dd73dd94a5beca77538ef910276db6404a4a01ba953be4409ca95d5db655ca95c06fb29ae54deb952b9524db7db79365396db836ca72ef7db2c77db2,0x179c0f21d6ad82b560e8ead82b56ad5ab3e1f01ec1f0b8780f41f0181240780f80eaef3c07c06f48875f0f075a443f24437979cb1cb7c774e67ec0642fdb7db7,0x1797e5797d54635e60157dd79f79f7817817bc285e03cbe213be2f7be2cef1ff3bff80bde78f189b0130680981e43da5b790f52dc886f3c07b6d818f0e8e5d178,0x7c1b77cc46ddc79bc6b658e26b3c9eb0d9cde2cb8cacf27c1281e3c9d63d71b56c4e4e0f29d8abf683cb23f23f23f23f2480affb2032480afeb202f827f041e5,0x3adf4cf766cd9b3ef193778764ef78b717ee2fde2dc7d49bbb5b20fbc926faecc695664f726ce4df5cd5a66b8df8df5f77f8a4c0ae3ba52928c798f4a6b1d727,0x176d64ed9249bedb306bdc95462a64c8cdd04d38c0aee731d63a46f5beb74ab5beb766decdbd99037b34655bd81d66dfa0e95bf4ce4dd98d3acf16640719da33,0x59bc85d9b6fb6ecdd892128ced1609594760eb68ecc9374881260d8aa992362b3246c5c9c77db277c9b992db2ee2f60bf79180db48c918f4288cb23366778c8c,0x16095fb22a46d81d46d1b656d30e238a37b445f7544451dadc96bc30760f5d6df957cd75e3b3ff5efeb6fe7f59fd6b62e494bd4b760577498766ca08cac4aa4,0x509d62a4bfaa7f4a4f1aae102d3e9d82e])) (by decide +kernel))) (A (f8 n44d8_2 (GX 1056 n44m (Y n44a 438 2048 [0x2cc3d8f0ec067b0ff076211d8feb9f3071075e1ac22f6a934925ed0770c731e78f2faaf795bde786bc6837af86715eec052af765d77ad2ff7ab6ed5eae57e89,0xdd5a48af31c55db07676c1d9b1e9999a66648ff0f7ef6b1d49665259988291c08fc8a8540110884423b8e4e50c301a2627c5e850bebdf711848ab881d83b30f,0x3ac3eff0e8d2d07acf4cf57fb49664d99366cd9b3eed2db5c2582c43e93ad8f5b18fda3f6b313d8c9ec6cc0cbab4963f1f996990f6538e4466661ec92d49361,0x580331c9c05985b7764995921e481925b26e64b65ad9af6db655c5fdb6d9b33b676cd99df37881b33603b6107a41ef6c2d93db15327b60710fc623fc3eff40b,0x190f6ea8ab4915e63ed83b3b60ec06ac766c7a66669999973f816c7ef5fc0b52599496660b87e9eb594f05360183102c204092cf0c92c60f653f68d6f7db39b,0x599c67b9550899ee899c19aa99aa99b366cfb84507896114228a03c2284501e07228a1a8a280be266aa664e04d9c5042703088cd7556d02d258fc7e24b2c369,0x2f3b3cc8bf79d688c7f5e46b91adc56db6db67b87c77f43d1cf2f2f2f3235ab56ad08a157dc348ba07371c81c8a28b7451419ee17c5578a26716e8a2899c199c,0x371fe19c3fc3ec1730aafd88db09a8dc8bf4251b5adc402222e256f11c8e238ab6445c45445eadc958ec7abe1923aa06b6feb7228178cf2b6cdb8670feda26b8,0x589655d5d930bf5aeae2fd595c5fad717eb5c5fad7255d7326aec36e5b3246183acd99db0ca85eb1dc561f7b64896ccd929182f17b0bf5ae5462a5717eac66b1,0x1d548a05e33cad8bb25317217d5c5f930ed53074c1d30759955d249875c8c1d624c46a4c583526215217d5c5e2f630db930c1d6183a6a47151bd62558c2eb158d,0x12fc1763f484654982e4989d7e9174922ec35d54935239b5b89c5722a4974452656c5797912e96bd28a9e44644447adb79b58ec7ab2fc301b8acbea814b54fd2,0x875a048178cf2b65d37229bd1a8bb137c174922e9b6294ba496b8664596174dafc17e0ba6e44bbc5d3698bc0be8bc85d37c174db3a873d62f58bb358dc4db38,0x2ccf064f63f363660b9df6c6df36c7e3f125fcebafc37eced493577af24b24b524a92811275e1e23c15c54f30767688bc1eabbb4b1fdc338adc80d61eaaaefeb,0xbde55fe3d699eb62357d98ff443f493ac728f1466b416cc333c1bef3ef18e6edf09f84cc6f79e3db5a5b6b866037c7e03e363901513578944d0f7877b0f28eb,0x3225f6455f5855f63f5f9135182c96d460d475182c92d460be09fc1912f321af306b57bcc9ab1eaf3ef3ef02f02f786f2f9227c09d7cabfc13f8ff9dffc06af,0x35f1bf0fedd62d7c1661774b748165f6b7ab7ab7ab784756de92d5eade63ce0ab355bc3bcdeabd7017817b531d0bcf1ef3c985f75ef2b7bc7a449dbac8ec89,0x329c9c9afdbc9c4bd2dc9c9f27a0d78aad1bd68e2816357d096f400b31b34ad62ab46c28e13dedee8451ff0c22b09cbe08bf2b375a20883f16b158965556b5,0x57450ee37e1f0edf58b2cb8e8383b707149995c774a5252b456894e4faf8f378bdff38aacf2778347378b2e36b3c9c7e9472171e4e1e3c9d63d742262a1c44c5,0xda21d2112750a5848a910c90446b14625114388fe423d9a50512bb33a8f8aa802211456f5c08c17366d0fae604706f2f9336e79216a2e203085e826bd0691a,0x10e351a659714174922f2224499b50e364491a91266b4e25597457c6e3d249a8673595542480b750232c85f6a0d91a910e46c884909224505c4a5e10894a5e645,0xef16e2fdc5fbc5bb1ca3c9a9377ab5dcd9241f7924df5dce5880b978e5901ccbb4cbd6e202eb2e4ddce5e5b927bafeb207fb9791a4279726ff29bfd522ca697,0xa17fd9043d420d22a21911ba0aa71995dce63ac752bea4dd9add6eb9addb93759175bea4df172cc6b93840e7492ab9675597d7326fa73a6675bfbc64dde2d93b,0x38a4ba86775985449bec8d99a5a2c76ee2f40bf79100db488910f46871b22364778c8877564ed1249bedb33640920445bbc44566c445438ee222ec864df2f54,0x82fbe63e57e57e5a79af017dd79feff838fc06b79805ff0f17c28ffebf3fde47a4a66a5bb32bba483b965038d42552224dd9b50e3642e859376df6937491bee3,0x1d3d31aff7d9cdd3ad8ab5ef1aaf8affdf59774faff7f1ff059ddff05febc1d7f82cea9c05f0740f78ffbcfbefff6f1d43ebfde7cf7fc77a427e0ffbdfe0bf7bc,0x208e0c883b7ced1efce386da2d98c486f80d821b0437b7cf9a7e71c37586eb0df01b0436086c3797c73a3a1e24cdf0c9aa2397cd7a57833d2bfc359f9b5ca6b1,0x104735741693621df9107679a35787abde28da2d79f7b87817817bc54f361c9f83f9235bc1277c05e5f17c3597c7903f68c4f08e1fe07423da1d0503a3da15,0x83dd421c11c16974704788d570b0375bd5bd0bee09eed8c5ad6f5c7de7de7e0cc39aa0cc0deb31a266151def3c98f3c7b61fb1f87f87f87f81f6357416954d5d,0xcc08e0d86c6f50de5fa26e792be7ed45c465f415385b91cf3a27c59a55efc6c57de11c4e250fd914e6ec58463868ab9d9b865e8291c3f741aadfd7bf9f1fe47,0x87e11dea1b5054b477f3f7f38ef06fcc62437202f069ee86ee7a5f83a1c3fa118f09f9e4d5f0a2e0af9456d02423da6505115032bc163bd70221108ee362f6b,0x1070fbfda4dfe816e47697476f72dee7bb4b6d708e4b10fa4eb63d6c638e8e3a3b94472529399572c9e593739796e70f26393d8d1827c5d25008fc8b4c87b4018,0xf6db476d32f7451450c6ab1bbdb6d15717f6db46c8ed1da36477cde347646d47b40e5a396f6cde02c82dbbba59694879b42021a397f682c85510f680e21f8c4,0x189b71a6da643deed2db5c2c66b18b41eeb63d6c7973f512fe2c502e4adf2bf2bd27c27e1331e1e4c7af63478fd3d6a29e0a68030510104042974400d85da5ee3,0x3a917508fc4144afa95e5782c37a7b131b2cb9bb7cf8fce386f531890df01b90178375705e0d86f2f933405c85b84fcf26af861f5311e98447afaf69b5fb49fe,0x314227314506f72dee7b845078d6114228a03c2284501e071be2869be280be27397b955055459716e8b2e196346e5b7b9cbcb724e0aacb27971411ae2be74e8,0x3f3c2ccb473fc3cecf3220bce9dee10047f523b3fb3fb87c77f43d1cf2fbcbf22878435b8ad5ab56ad08a157dc34a3e073737c1be2dcdf1405fb9cc5089cc557,0xeb115f2d3ef08599787f8f9423da8d0512bb50b2bc8830586da95f086f897376f9f34fce386e40dd61be036086c10d86f2f93378d13216e13f3c9abe146dc238,0x8281d1ed56823832bf7f3e69f9c70db57b318998c486c10d821bafe72857e71c375cc62437c06c10d821b0de5f1ce8e867edf0c9aa2397b57a57833d2bfc28,0x477f43f78d838de3608e66a82d66c43be0e81edecd2f0f57bc51b57af3ef3ef02f02f785bcec727e0fe6bc7fceffe02f2f5be145be3c81fb15f281fe47423f1b,0xa11b6c2be50d0908fd8144af8caf2bfcfb0a0de2f6263659736bf9f6f9c70de331890df01b90178375705e0dcc0a95fa25130acfdb84fcf26af87b1fb1f4fa7,0xb5ba84914515761b72d91220bd546c8ed84544150efab5abda244b646c9488178bd1955eb90977b920bbdbbcbbd66cbbd425dea14bd0a597aa20bbd42a884bbd,0x639d4b09f9d79d7a57833d2bfc28fc94ddc85f5717e483c54bd52f54bd5464925917aa849aed490b36a4d72a4c36e42f40beae2f4114a82f545307a932a1af5,0x6b1746b1149b4705f82e80520e352423d26bf4148ba4917f9f348a0db61be12fe1e3c297cf5fcf27ce386dc050dd65fc3c17f082978414bc21bcbfa117e1097,0x43985707984fcf26af84ba6e4537aa02e84df05d248ba6db052e925a2ef7fdc33c267f5c174174565d3698bc0be937c1741790b847a87397e10a6d7a52f5ab17,0xa61ad8af8a37cadf8814548c02be697f21a011fa960ceba0860fcfda297e1ee7e5a5a2bf9fbf9f0ff0f36f62437c06e405e0fc35705e0fc3302a57e89a5caf,0xd6dfd6cd72b63ebc78a37cadf8c90a7f54099b6d73e58d0982ed9fb11bc51b46f54fb3863cc1d8fd6c7adbdafe180cfeadbfad83aa7d49353f5badd6df9fd502,0x1f2b7e20515307eee63a60fae3b05c77bf60e2e6c95f8efd1bd511fa88bcc1d8f56d9b54ad2f1afe1923fab6feb60d6c76d447b60ec4b96b6cdaad56d9bdadbf,0x10e2352732ad64eb2663c3c98fe6c62bd9af73e58d0982ec5fb11bd2368dea9f445f60ec7f70c7ab1d8f57c31fadbfad835a12fcfeae23f25aa04986b62be28d,0x47d78f5c8e23f2b7e32429fd5023b711abecc7fa21fa46d90f76b4b6ed3a4be3f01f03bc1c80a89abc502e5d55c3fa5787d7a7f48f98f80eaf1de1c51d1eb1de,0x1670ff03b05cdaabf60e2e6d35f8efe45fea8e35447660ec7ab6cdaa14578ae458f575b7f5b06b670ea23b307625db5b66d5715c8b19c5ffaeb6feb6feb91b95b,0xfe8f9dec667097b1d8bb2aebbfa3e3c5def0de1fa3f1c176347887a175f1dfb4bfa387ffe70f62baa3bd58ecc3de31d6275898eaae8e4eb1fc1c5760fddc7f8,0x186e153ebc2a087677ad980e8dc1904cb8eacc2e77e1bc3780d316fe0cbb2b0184ba6e05dfddf2c5795efaf048adb84f05596027ae08605f7177c7d7e37e3e77,0xbf8a37c54f5f90bcc470fa988fb32897257b3fcbbee99a47044db8d3636d97d68ddd3c8fcee1dc32b6d691ad693fcab68e4c7fd259dac4eb1384c7ba871bc1f,0xb1f6e358b66d6feab792d567d7db7d7d8fb83ace2b7c779bd51ee3f73b774b749fb9ca2e46c17e0d6fe7e427dfcfead892afeadffbf87d569deadffbef56feb,0x1ad67d7db757d82e73f5fb1fd6e23fad1b73d51b46f54712a23b5292e2261a97eebda6daeb624ad6ffeb6feb6feb4090271224d54d6b8a367f5408b9fab597adf,0x5fba0b23f7df9fdfd6fe7f260af91bb5bfa47e4adfcfeb7f591bb591bb591bb591bb5c8b3a4adfc38eb7e2bf547eea23b55c3c95b95525fd53edc2b0515ad6cd,0xd6f2459c32b689e56f2b3d71ea0d78aad9deb66b4dbb814709ef70f4e125bd03f745423186695ae32dc2709cbf6a3cb5b9ddaa47e47e47e47e491fba1b23f924,0xf15ab56ad5ab56accd7670c7d9c31f670c7e4583f0c7c08ca39e9863c83b3cb1e5e41d3c82fc8b38603a2212fbda63daa799c31eb930c9863cc7995bc6795bc,0x2f6b8fae3c8ec047c08f810791db89ab47a39e5e5e5e5d35d9e5e5e477979d3c8ef3a203a26db6db0ec78f5f0f011ed11e5e5e5e6b56ad587ad587f344ada256,0xbe047c08f81079195fa39e9879790767905e5e41d3c82fe880e88fbcfbdf2f69dee2be2624687f131233123300bc0bde56f2b795bcade6895b44f2b7959ef3c,0x276f6b4b6d70cc495bc5a6443e037c7911e8fd927570c83821d5c78ad30c2d05b30ccf2e19079828c7ac77837dee1e79e82d5124c7f363f246b18def3c798f91,0x4791d809b70f70f810791db89ab47a39e5e5fecf2fc7797fa791de7440744adfcf8fa7d563d7c3c047b8af44adfd6febad5d61eb563f9a256d12b715d6aeb0af,0x13b7b5a5b6b86464ade2d3221bc1be3c88f47ec93ab8641c10eae3c56999f570fe95a89abc7787907ac7783adf91f979e54d26cca2498fe6c75c8d6318afd0fa,0x2cccf960ff23d6f56f86495bfaa173adafd838b9d657e3bfadc406b7e8dea9f445f60ec7eb63fe888d0f7f56dfd5b7f5b7faaad8faf1fcadf8c90a28d9fd502,0x8fc3d30f2f20ecf208ef20e9e477f4407447de7de1df7b4ef57c4c48cc7131c4c02f02f795bcac3d6f07f344ada256e3cade567bcf1e60fda22fa22fb3863d5b,0x8efb37039fe883db0493ab8641c10eae3c569861654dfd144a8da3bc3be9a3d63bc1bfaf991f79e82d5124c7f36315cc62be87d0f22f811f023e041e45fe26ad,0xae1db06c1f01ed69d264857e83de0306])) (by decide +kernel)) (A (f8 n44d8_3 (Y n44h 438 2048 [0x6a947aeea79cdf9599f273aa1ee1bd3cde6ef3adb32dded31ef3a7e7eaaaaa9d293aa3ce99f3a55053dd52aa954a7aeaeea79cde7544c69ce86a06a39dfa9554,0x19cd547b86eaf379bbcd76ccb77b4c7bcd5f9f955566f359ee6b352a674567cf6b45daed795d57b95e89df379ad178d7cd6fa2fa39df96fbd6a6e1bd3fa9d0753,0x797e85fa155660fb0e008e92aa802802f72ae5faaf3aaaf72e4a0f04564055555555df2af69eabb5555ee5bf96fbd566e1babf5a286b359cdd7b95e737e2e67c,0x1207bbb310c7b90f379bbcc8db32dded31ef3208e7208ee21e739cde6428a19d26fac67b9d0823bce3291239df88ee21e7379908646744d9f31a73208e708e77,0x1a55354eaa552b9f5d5784f75e134372b4a86abc27ba7c6e1a6c367b9fcfea5552644dc39b90fe644c8da1cc8991ce390410471e644f9c23844f2433e7c22640f,0x1cf73f9fd991d8fe5fd75b56ea75554f553d54a7577573b35cacf764deaaa7aa9ea64f174c9a2fb976279da0f773fb9fc1d550753a0e9541553baa5526f14c434,0x3d9cf77bddecf3b39e773dd9cf73dcff9ff73278be7fc5f71bc6f773fb9fcffbb3bea676fe9dc6e4d37b39ce7b9fcfe7f23ee7efc6e7efc67f23ee91d8ff67bd,0x2597de97de979e70b7f43693ef694a0bbbed29d4e03da53bda53b9a73b42e85d06918cfc61b47d186ef46e8dd1bbce68d7c680918ba0c351ff3fee74fb9ff3fe,0x9a36d5a59841b7984cc26f309a3de613bbeef3b4c5bcb7bdedff7bd37bdef7bded294e1b9ef33badef399cf39d9e7bce679cee5fb1966b197deede965bdbac7d,0x1defb9ee79da679dce7b9cf739376e4ed876e4c9da5e4c9da5e5ddb93b5163cb39772de779deca94c634cf79ba677b4c6397e42f9877bcefb9eef3bcb796f309b,0xedbd0d29d4e229946947ce2de8694cf69dcd0ba1741834f18d186569069e30c1a7869e368c6e8c1a7f46db919f48c5d061a8fcd3de27b85c48b7717e69bd37bb,0x134f30f5c809bda529ddb97223dcad01e7779e776edce5680f739eedce4dda5bba1da5b276965b276965edeed2dea8bb91dac65e4be966d1bd8d27ded29413e71,0x97d2d8c098c0bbd7ac3d632d669a5af7daed6537594d487b49ce69c87b99e7b5959d3c4c6c67886e8da35fd1afe8fba3413468268df9a7c44f80b8a16f82fcd,0x1e2d7ddc9d07b9ecf7b59dac6723d6543dcfe7f0dd1b46bfa35fd1a09a34134746f69f9a6bfde6a9ca7395b7ade87a6e739c9bd9cf9de679b5b78e6799e58cd63,0x33e3073e1d13f44fd13f44fe73b22b81de0537f121bf090004767d9f7b9cd5566b3cef08e6d6e22477ac65f4b636378026b1c812077bbed77a9bea6c23da16be,0xb86e7f440fe0806e1d554ea693843ee7b9ef4d37a6f5b98b721343343c832ddf8870f9618720480187b7a704f537d41bd1fb9dddd3a8869385c337bd379df86,0x1ce78bcd83fe071c30abf541e20fc19eafcd99b3ce799e67bbbbb3d9ce901674809fbf9024034d7efdfe5fe69694d357e46bf23bdfdf237f239cf6f540a6c283,0x5794feb94feabbdae6795ce56eb79ce739ce56593fcab2e72b945f32cb2ee59739ce555573755ddeeb7cae57395badd6f7437395cadf37bdef9ce737bdef755b,0x5920587a41e903ce1f4a6d80249b607843204812007b5a06c0c0cc59450d68001d178a115f68b8115cae541640194a1006028455005e9fbfaf9b5f9092405bef,0x640903645036142080023bb9ef788ce4809240188e80c1a32080023bbde23bd2024903336b1fcd2811d25986c26be92838b105e2e4381955c80657b26f3240b0,0xae578a0b200cb230181faac8c01faf48efebf97af849202df7ae721d2261c0991d203a04708987032411900c91c47486302c3a0583183183cf1358c024e87640,0x2ef42fbaff38be12480bf235f91d280fd660684d57a01d5e2e438195e287017b3ce7e1b5f960f67ec902c01f83f0090d0364090240dad0361455a005178d534d,0x426ef3009bf1f21c0cbf1c380ee1f5ff1df86d7e583d9fb240b007e0fc0240c03902409036f40d851dc01dc30c30ddfbfe71958bf0924019e460303f7791803f,0x3b41e80aeb768049b41e18c8120481baa070295ba0d8552681cbee1aea76d9ada40494035369e030369f54da780369f5cda7ef887fb2024903755be701fbcc03,0x695ba0d855061874f5da3424a01aa7c0600eaa7c003a7a36fbeee7c24903755bdec1490d4c1c4884e975b40e3042b9540e066ab2019ae21f90c902c1920586d0,0x1900653e100603e11540178f84bf887f79012480b7deb3983faa00613aa9804eb9590e066bb41d0a7ef5c30da1960f60d92058006018048180720481206ea81b0,0x105262b30714213598fa838d105e2ec381955c80657887e43240b0648161b43683d1198fed0093683c51902409036b40d8515680145e4d22afbc5c10a90b9505,0x21c0caf543a0af9eb861b432c1ec1b240b000c030090300e4090240dad0361455a00515c350c35cae5416401967c0600d567c00357a2f7bfb7e4249016fbd694,0x848180720481206c8a06c284064641c70864870f2186e41b9ced20249006227c0600c8a089f0a00321e8a1c8ed04049205136a334a03f5980613559804d78b9,0x7812500dce07037ca00aedefb9ce7024903755b9cc1f91c00c2640644c030991c2321c0c91d2321d0c90e1901f480c3686583d83648160186d0c783d210f680f,0x43000000c801e68800000480fb0a00c0300eea0027f6001807cc877b81c09f5005739ca00aee73b20e0700b00c81f804990764090240e6ea802abbbdd757395b,0x1d8160190552012640f2064090240deeb74001d526b1deebab75b092806dec060dee802bb7bedef7b09240dd56e8007f440003d20e0a000e343a00dd040d0c003,0x3d902409037ca07029c7e00ffbbdef7b9ce70249006e70380bfc5f005fe5f5fee739c092405f5f5f5fdf5b06e3a5d4014ba477cdec381b779dd00571a6f641b0,0x8f9e47f721e5c78e669b872fc45c20cf2ac8739db91f9d4e689fa039d144e8ed19a0f0940fa26d4678fc39dee00ee739c00e7739c041c0e01600040fc024020,0x1000fa01deef7bdeef613e13d960f424901024003409e8068d027ba813c81309f09e81212480813a3409d18730e7dcf733db97243d987b47bd31da3e7b47bc91,0xf3f9fdce772ff17fb97f9ce7397d7fbb9fcfe5f5f5f5f986403687d07fdeef4c03b3eec27e4003cf7bd84feef7b09fcc60c60f504d6300000093a1d902409003,0xd1a3a36ba07d186268c313c7fdce73b99fce739ce773fe739dceee4fbbdddeee779dddc05c05cf5c5f817773fb9fdc05ddeee7771ff73fe739c69e3ceef7bdee,0x23746e717c680918ba0c35039873e9bd0e7decc3e07c7bd9923e7b47bd87cd8c7f4786210420734ec293c5f98b9319b011ef59688f64b247d13f4073a289d1d,0x2befe742fcd7f9c5f5f8095f025f8312bf0625ff4def33ccf33ccbf39025bd9925f547096f6632f3ce16fe8e5469d4f0347e82e50699a7285d0ba0d2319f8da3,0x1cb796e7f61ce8dcf7dde8f698b796f7bdbf9873e3fe3fe77937e724409ecc9029ed027b0f98173804fce00b9717f34f229405fa8b9619ede736813259204bf23,0x1a3f8173434cd3342e85d069f1839d034c6e8d919f48c5d061a81cc39f4de873ef6619ca1c9ecc9ca7b727b0f9b1e5dcb6704761cd3d0a5117ee3b9efbb65c3b,0xe27857a33570337fc33758339e1fb9fb18e79cdf145189e1570ce89e0fce89cf14514501cc39f73dccf3d98672c4b7b324b9ed2dec3e792fa5874736349a7b1,0x19baf01e1578873fd6cf0e47d61e3adc9eb8981ee1e1ddddc7cddf1d8c63189bcf13ecc4207379e1e4887379e0ba43e789cdfb3c3f73f631cf39ce6f8e9494ed,0x2bc843c0787b3243c07867bf0c80f0f48430c87f87efdcd0f0af185647710e1c40c37c1b1226dc07857c21ab9188ffc4375a3103c2bc615913fdc190fd7d6f8,0x25253b703f0adc4a5d70948fc0427bb6bedaf181fdc3c7f63bdc518dac7d03c7e0a7c10212523c7b86f80f0e442778441b8c636e2623131187ee1e037f32f11,0xedc5fdc9bfc4c0fe7b63bbbb878fe63ee399381f81f81fdc70fc0f1f810818fe1f87942f1c47f0fc0f1f89f0fc0fe9e18c7e0dee291fd87b63b87948f1fd863,0x87864b270c3856c3db0b2d1288958d4fc311fe8ba3189889131b70ad8623b0189b70b3db18dc22cb6e12ff7fdc22d7fdc25fcdc6e11fdff6e2478dc25fe477f,0x1442311bc94489122d4ea5653c2b61ed85963ce269b444acff0c9c325fe36adb70e906889da461688bfc3fdb87eff0cf7fb56db816d444ed59fe03376e1e60ed,0x94cc47d29e88e6522329119488ca4465223291194f7a23445288a5114a22945d29ea229eed45d45d11f599894a26c25103644c6898d175176845d11d023d1a2,0x621b511feda7f4fe63f66831232471923a91bf8c7f519238c9a4718fe9fd48e323264c964655460366363358c1b77bdee5965d119a53d1186523c46c653d118f,0x10e74513a0f0940fa3b46689b519cb2c8d36634d9aa699fcd4fe99311fd3af188fe9fd3fa7f4fe8d88fe83893224c8932a24c9953224c88fdfcca89512aaaa8d,0x2b4ff706b3f5dfdc35a7eff23bf86b5fe6bfabbfcfdfe7c398730f68f7b3247cf68f7b0f9f73dccf3d98fcf721e5d90e669fc730005d88cc7e7539ce739a27e8,0xb86f0962097b06b3f5b6870960d667bf84b061baceeb4cb74dcb3ab99dfac6ab7eac359677596ee59c30c30dc35946086a2c4380421bbd10c3595cd32b59dd6,0x6735102a0452d0a5319b4b19b03145def5133a165e28a7d1068b6b443e845e0945422f04a29d08a68ba8b4742225128a8444a2510f1eb06b06ec90dd63d021c2,0x144c987d928878f0e61cf2cb24b4280894c7a6f431ec7d1eb7856e0f7bb517513a0173c3b5ce0ad219f5eb0f661a238a27086018a20c31e8a1f87e1f443c7ce73,0x21b041a34d3699d8b3018c87e32a9f554f9f8caa7d48e32213523a884c6464fc607186c6553e7e32a9f53f554f8c0d0588f77e30f8f0d120013fc2f20510618f,0xd25b1c044a826c3e6ba31aa68d78026d2df15ba2fcddb4fe9d08b9f1dae744334d0d890d43f0fc3f4d785ad887554d55341d061d074a245410a5b14a821b4c1,0x223d1bc9793b5bc91f3d1d0f27b3793d1188f46f25e4e8de4e8f2cb242e34c987d934ef05dd8bfa4023549ff1aaa699efea9a53e2a804377e30f8747a4430ea9,0x3d9f67def4080808466f7a23ece6231e23e88c78f988fbd9f660d8d341b3091ef447d11b501e8f63631fd9f7b01c7af587b3e88c47d792d84bc906d43c9e88e8,0xd42640c4207d249dca1052b0c03145c88d44cc46844844c9448844a2452481f492774fa2e446a24225122448ba2337bd1187d06cc63cd631ec7d1e23e88c78f,0x1e924eeebc9e7922311bc9793a3793a3a84b819232641f232641f2482124109248a507a723c81927dd249d965dd376c9d936ba210e4903e924ee34de0c3441a2,0x163924ef4e4ec93eef49d938080bbbd11f447d903ef7a493bbbde88f9898f7b27646be3d06d2480dba493bbbdef7bbd1188d9a8f68793d9289346f25e4c92036,0x1ebc9d91fa4939fbd70dea1323c81903779247e924e70c30c3737bd36879f928903779f9240dfa4939e8a1e8ed13f44fd13fd36463907c9d907c8c7231c8f504d,0xcb246fe58fdfc8e58fe63f9923964b2472c9a58fe64c91cb259239648e73903936863e47b06c9907c9220c10c7c81c83e40c370de7207375b60dfae6c9d9037,0x26cc69b33f9a67f34cfcd9a63f98fe64c7efdeb8bf9931fbf7f31fcc7f306fe662039d2ce935c17efdfbf6142fdfcc7f31a88bf98d34d3667f3263f9648e5923,0x1079a201bb803b861861b9a69a6cfcf8032819f0de7c27c03779f000ddc30de7e7e7e7e7e7e7e7c080809fcc64bf7f31e58bf7f31080bf7efdfcc67bf7efcd,0x2c0f861cfcf873e6cfb03f3ec0fcfb03fb56d83041828344303d42186029ea8c4370c370dc300c3734d0074a2686e681a01b86e0683b861bb151006c421b9b71,0x5edc0fb25ec412f60cf508618840dec6b24d7b3d842066bd413430cd3437b32592f60c420840c350a295c6028bbf10d8109a6b3217b4fb267decf60d81f9f9f,0x3b66290199eb8cc998a0cc98d805888f27f27b5d199438a59180c2f0066daacc664c66c3b658444cc98444cb259c9f2c27c9961472c9a593264b258444cb0889,0x10e654a5c1a0b73dab51eed9f0b3d1de5bcb73fb0e746e7beef47b4c5bcb7bdef6ed99305b063f31b919931d98cca885508ccf50793e667b3e62e7199b663a41,0x198173996ce38edfcca94ba3416e7b5c03ce338169de5bcb723dbf9d1b9ef9c5fda62de5bdef61cc39f4de873ef661d53955354e53e22727b423e6c79772dd53b,0x2e3dc3777e7e79bcdddf9fa6f024f27800331ef377ee7a28a2879cde8a28a26eac06744e829ee737e77e7f30e7c7fc7fcef26fe489c9ee8c91394e489c9ee08f,0x3b377bdef7a3df77bc09eef6d39ded548b4e04804a09a77b69ced316f27ee77777cce6fdcfdee7ad399bce73ecea90e6f377e221cde6ebb85768ce739bf673,0x2b847bddef7ddad31eb4e5ef8f5a7219ad397e02d21e7bdecfad397ce2d33cef7b35a727f42d3965bde5d69c9fc8b1e4d39cb269ee5934e72c9a753965bc09,0x16949edd393fc16e9cb2def26e96e9c9fd8b74e4d3934e5bc09de04ef7bdef0277813b5503813813b69da62de5b4043b34de9bdce7293fad397c23d69cae21,0x390f6e4ffc76e53db93fe11f3cb7bcb39772dcfec39d1b9ef7bdefbbced316f2da031da4f49e7b05f10a4f4c2298052f8a4f697c02d3bad5c42b845698b4bde1,0xd6f3baccd6677dacacb2372add56f2cb2ee5965bdd6eb2de55959956f75baadef7bdef7badd6f7bacacdef7bd8730e7bcef332a73416e7dcf733cf66edb3bded,0x504ca7a085af68276b3759a341104d1a09a39d0824d04ed65668d04410344a0878aaaaabbdade77ba36b741d4eb7badd6ddeea74a447bbdeea7bdd66b2b759ba,0xd66eb1f38f7bd99bd9f7bd4e43ded61bded67673aced676b1ef8f6759decfb32d6c6788d633c4c678b2aced6647898cf1319e2ecfa78a038f58c7ccf156561e2,0x775dacadd6efb59bacdd6fbbaced676b2c8dcab2deeb7596f755bcb2cbb96595656655bdd6f7badd6f7baadef7bdeeb2b37bdef7dac37bdac0fa5acd34b5efbd,0xeeb74d3baeeadeeab7be34decbb75bacbab2eaa7ab9f55dd974031eee7f73fb7bdd6eb7baeeadd56fb7bedef7bee7f3fb746d6e83aaaaadeeabbda5223beef7d,0x7b9fdddeef773fb9fdb413bdbed1a08827716b413468268fba827209595882773f9fdb5c26b7ba9d6e99fbdd6eb754ff74a5876a547a75badcfabbab7da7efbb,0x1e9bdbef7b7cfa87a5afb8b5f7a7dde9f77bbbdc9d07bdef6b3b59de0fbded676b1f08f7bbded6731f65ddecb98f98fa0309ac7ddcf]) (by decide +kernel)) (f8 n44d8_4 (Y n44h 438 2048 [0xb87374ea2187d737bbc1bf5fbbce6f4debe213437e9bd70de040f2780a21c3ef93b86e1bbbf3f386e1bbbf3f6de7fb7c1bbcff706f44fd13ef450f47689fe77e,0xeda775dd5bdd56f7c69bd976eb7597565d54f573eabbb2e8083ddcfee7f6f7badd6f75dd5baadf6f7dbdef7dcfe7f4e6fb7704f6f83774083dc1b861b86f3,0x7a18f63e8f5c83d4283d7f62fe456a0cfb01c7b3a27e80e8dae81f478268f04ce8a274768d1efadab7badd6e83dd2961da951eaeeada6b1daea1df77badd3e41,0x4d7f82fe84334d0e7e1f9faa78754f9f9faa7873f1099f884873f3e1cf9b3f54f0d0708f80a30f8f0d028c0410c7c3f0f8f0e61ce04a5891ea205011408f4d,0xc082b1354a18187e1f80221a061aa6a9aa435482a944380a30f8619ed10c3aa435123808a084d87cd7fa354866c0613435ca26a151]) (by decide +kernel)))))
  have e8:260 = n44d8.length:=by decide +kernel
  have f9:=S n44cfg (nx:=n44x8) q8 e8 rfl
  have q9:L n44T 9 n44d9:=(f9 n44d9 (G 1056 n44g (Y n44j 438 2048 [0x598bf68998bf68998bf598bf59e4d99ccd8866c2fd17bc6df9bf29dbefcdf92e9ebefcdf92f41c66cba6df3a82f4301b2e1b6282f45445c5face88bd13317e97,0x275076eb6b511d44b507512baaed1511cae9c6efce37de7512bac2baaeb1f44fd12c1bfffa25839880628afcd15f9bf3445cde79baf2e703cdef974f27984c2,0x138de70fe21c2f8941d007401cb6eb6290bb75b5a176eb70bb639658e85c48985d00764e171cf22a164ebeb50727bf5a83a8a88ea16a0ea16a0e4b9e7507261f,0x14b7e96bce6f9ccf373e32abf4c5e753ce77df91be4536886a29bf221969bad4542d42d4472d41c713d6396a2015da16da88038bf4401cb2c72c72ba76c707ce,0x9c9f391e757ce7f8c72bcc9cbf90926493926ca9bcce21a6c734d2690a6c937e4537e457f8743daa2a21a88cdc78c9bbe3a066a74124e40d8ca53c36747e4a06,0xd05e860365c36c505ed627abcba44f001e7f67445d58d10019800bd12bad1d0f6a8a8ddc3546ec55d695d90e9faba49357641892721d2f906e9247234aeabbcc,0x13c1e5cfbf9c7a7cbbcac3ca5de561e52ecc00cc00cc000066000033c9b3399b10cd80017003300330017a2ff6fc97509e7b7e88bdca7c7cf5fd0719b2e9bfce,0x7fd391e7c3ffdff4e3dfe71e1f38f679dfebcac1f3f7958795e560f97bcac1cc4031feffa6ebcb9fbf3ddffe973cde797cf279fef3f1e7c7cf5f9eaf2e78fce,0xbcaf29fff795e5795e5795e500000000000000000000000000000000000000003fd36de7ebffdb94ff79f8f3ebe773cfb79def795e5795e53d1e00000000000,0x31d07285f8e88ef69d11d141d44741d44741c95bcea0e4c7e75071da71d11d451d077fa727cfefffbfe9c1f3f9ffe9e2f3bfe7e7cfa7ffaf2bca803de5ff5e5,0xbe500fd11d11d076d440206fa2023a20102ff48ce4f9d8e407e723bfe7207f405e74489007401d0b8ed385db83485cf93b4ccd0742e244c2e803b270b8ea2,0x1f2261f913bacee6d9b0bf45e8963365d437ad445d387c666cba7cf8ccd97bb4ccda4d4e8336c06cba95f0d99b6282f4505fc8967445e89999b2fb8d8cd07204f,0xa4b47b848e179c853d239087a4724847ce58289610b78512c46144b0857fa307436162e84fcbc6783cba17f425e5e8336719b4a82ec261331466b3334671b3,0x69775213ba909a258dc7a4a1fd6a24a8a06f69a20f49a9d05fda50da4a5bc36887e96849277a4df439e86fd077a4ab3d32fa24f43be66d2484eed12545ba909,0xa01fa23441e95032c5fda5447e5fda518bfb4a88be41a961d2ac6efd0ffac31e2f3c3e897d0f78d4210f8686be8a52fe97f69774537561a6ee8dbb0fd3b9bdd,0x685686cdf2f943256864ad0c95a192b0b956c98d55e850b45450aa88fa28954c9f450aa7dfa28568a0ea1ed0ad0f6856ed3a15a192b44ad12b42ab0dcc496496,0x5e86c652fe1b471ef681ae5b951dfaa0adab443512a0ad8caf072bd197abc5075075075075143d469f43da287a8cfe87a73d80be365b278fce46bee9d066ce,0xf47b1df0de7aad1e6f3cbe793d1dfaa8dfc6563551b7ab7cbe4a57993551958d53454c6aaf4285a268dcf8ca27daa21ad628dfc6a2341de3271f8e819a9d0232,0x25e86282e66e82ecf212cf212cf212cf212cf2130b99d07336219b0bf45e88ba31fa3212cd58d144ce82fcc6a8ddc3546ec5a1193d475e2327a308c9ea39f906,0x683a8a0ea286125fd0c5143092be860e6201882e2e91bcba36f3d3e5d267a45f2f41d417a12479cc2615151417515f45117487f4505d3f7d1417a283a8628,0x27505da9d12adb01b2ea63c3694bd8a0b800007abcbb394cf996b19aced623338d99ccd8866c2fd17a22f6b16744ced625e0b8e5fa47f82ea283924fd0721af,0x334ee6731f2f9666c5a956d84a9f2adb034ab6c253f9198c46c345d2879746fe31eaf2e957d28fa4ff4f27984c2a26afc97517ed5117056d1bf8d41c66cba74f,0x344940cd1c99fd187d3ce55be99bd98847e2507503219fa10c79cac3e84e7e7503487401d3654de6710d3639a7510c83fe8d7e79aac68a29b40d349133649b93,0x1bb4d2a24aed30b0f75531aabd0a1799cc7cbe681a839347d11abb4543540ca47d467d0d510c909a06a2839aa24535f4483512299f919923e6819a9d1448a7fe8,0x4e48e48e48e48e33666d259c897aa7bdc897b1b912f54eff47a1b7b4241b4a87a743be365b27dfce563ee9d142b42a66d2a1247b66f97c1455654d158e895,0x155267a45f0c550c5e862a8637cb955b96895b955a256e50b72ab72ab72ab72aa63557b72ab72ab72ab72aab47b8a248e3f9ca37d2a239077a4823ce507e9272f,0x218bd545e18bd0dbda150dab43d0c4317aa87c317a18bd0c5ec015381e6f7d5a7ab008023bf056d5477ea9fef3f1e7c7cf5fa55f4a3e93fd1afaa85fd097ab1f,0x7d3b9bdda5ddf69eefb4e8953afe75bd47fab4500801cff503f003e3e003d7f00387ea03e008a7d147a27f44df42aa0fd54d7e9abe84d3e87bd017a7ff4cdf00,0x181752aa3fe94b4b0e95637dea0bd647de8f7ccda4a0fd24b3e963e33f3e7b3d597a7ff8e887452c0ba05d4bba29bab516efb4d2a24bda7e99a6ec7bbed387ed3,0x1a256f1aade355bc6ab78d54c6aaf4285a248edfaca43d2a25968f714511a4713d6527e92c883d2129220f4a88d347d11ad02ea554ff02ea50dd2d0906d2a2963,0x17b42a1b5687b44aebd5755d7b532a993d549f5327b5327b5327b4544ad12b7e6fcd12bb44a9fbf3ddead3d54a1eaa13f55237ab7c7b44ade355a256f1a16895,0x229bab6e9a6ec7bb0fd3b9bdda5dd7916ebc8afc8bf6fca09f415e6e7d551feaa77f4f1f44aeabb448b7d177d0aa8df5684d9f44aeabb4487fd01fa82f4cfe1b,0x34aaabd5d0172bb4b180ba9552ff4a5a5874a903d20f99b4946fa497bd2ffacaeabab467f3cf7fab5f501f1d0853e1a49fa29405c02ea5a2dd791254493c8bd3,0x655fe3ea54a6a56d2aff255fe4abfc957f92aff28a1641bf19b8f49487a49e7e357568d497ee28a892a24a85a8a8592409f1a93f4a30dd2d0906d2a2955d595d,0x55d5755d575f4da6da6a9bdb4da6d39bb69a42f6afc9b7f51fea3bd307be95d575f47f7cf87ab6f503ed232f9ba47f6d36d36d36d3a26aff25514abfc7d5fe4a,0x799732e65ccb99732e65ccb99732e65cc8e87fc89aa2a26a89a3a1ed512bad230f6a8d9487ed434aeb5b292fd9f5376836d3536d3a1b4d54faa8f0db69d0fa,0x2d4d049c5f54be82516786c36a6fd117a05f547ea67d049bff549e8251e786c3695fd1cf9fff3e5eae3d50fa53f467e857d4efa4afe65ccb99732e641b0df32,0x2803cf9fab9f545e953d1a7a16f53de92fe8837442f1442f145442f145442f1442f1442f1442f1442f1442f01b3b5e767d54f86d04a093a5ea9bd04b531227,0x1b96e5b96e5b96e56a7244eaea0bf419e1b553e1b541f4474fd5d5755da245fe1b0da9cf576895d555eaed1223f40dea9fd4d7a3ff0d86d2efd12baaed123af,0xc0115fa2af3bbeacfd57faaef44be81fd597aadf8006218ab9f0c60018862188621886218ab8f0c4310c4310c431b96e5b96e5b96e5b96e5b96e5b96e5b96e5,0x600763d5bfc0200757d5b7c00ff7800fc7c00e37ab5f])) (by decide +kernel))
  have e9:22 = n44d9.length:=by decide +kernel
  have f10:=S n44cfg (nx:=n44x9) q9 e9 rfl
  have q10:L n44T 10 n44d10:=(f10 n44d10 (U 512 56 [0xe2f0ac22a157285561150a855c9150a8542a150aac3b6e35877fbadcf2f89c1df6f387c0150a8542a0d068341a0d068341a0d068341a0d068341a0d068341a,0x2c3b8e4586c3b7e3d877bbb]) (by decide +kernel))
  exact AF n44B q10 (by decide +kernel)
def U0:=0x11dd00551cdc
theorem B0:baseOK U0 n44R [(0,4,5),(1,0,2),(2,0,4),(3,6,14),(4,0,16),(5,0,32)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0:LowN true n44R U0 11 :=
  Br (show Ag true n44R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],false) from mkMap (m:=0xca8643) n44B n44L (by decide +kernel))

def raw:Nat:=18446724432818529059
def wit:Circuit:=⟨[⟨.or,[4,2]⟩,⟨.or,[4,1]⟩,⟨.or,[6,5]⟩,⟨.and,[7,3]⟩,⟨.and,[9,8]⟩,⟨.not,[8]⟩,⟨.or,[11,0]⟩,⟨.or,[5,0]⟩,⟨.not,[1]⟩,⟨.and,[14,12]⟩,⟨.and,[13,4]⟩,⟨.or,[15,10]⟩,⟨.or,[17,16]⟩],18⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,CJ legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):13 ≤ t:=by
  by_contra! hlt
  exact BG (T:=raw) (Tp:=U0) (V:=13) (p0:=0) (p1:=4) (p2:=5) (p3:=7)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_130520__k13

theorem PEqualNP.Outside.V_meta_130520__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446724432818529059 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446724432818529059 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130520__k13.upper, PEqualNP.Outside.V_meta_130520__k13.lower⟩
