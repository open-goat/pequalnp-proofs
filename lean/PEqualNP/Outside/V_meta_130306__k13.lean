import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130306__k13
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
theorem Cc {u d} (h:allowed u d):allowed u (flipOp d) ∧ flipOp (flipOp d) = d:=by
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
private lemma BK {u target k S} (h:Live u target k S):∀ a ∈ S,proper a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma Ch {u target k S} (h:Live u target k S):S.card ≤ k + 1:=by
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
theorem Cj (a:Sig):nrm false a = a:=rfl
theorem nrm_bit (a:Sig):bit 0 (nrm true a) = false:=by
  cases h:bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a:Sig} (h:bit 0 a = false):nrm u a = a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a:Sig):neg (neg a) = a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a:Sig):nrm true (neg a) = nrm true a:=by
  cases h:bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem CT {a:Sig} (h:proper (neg a)):proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem CU {u} {a:Sig} (h:proper (nrm u a)):proper a:=by
  unfold nrm at h
  split at h
  · exact CT h
  · exact h
def prime (d:Bool) (a b:Sig):=if d then a ||| b else a &&& b
theorem Ai (i) (d:Bool) (a b:Sig):bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem Ck (d:Bool) (a b:Sig) :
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
theorem BM (a:Sig):nrm true a ≠ one:=by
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
    simp only [Cj] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=Ck d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨BM a,BM b⟩)
theorem Ae {u w} {v:Sig} (h:v = zero ∨ v = one):Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=CU hp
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
    · have hp:=BK h z hm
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
theorem Ba {R} {a b:Wire R} (op) (h:Constant a) (g:Constant b):Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem Bc {R u} (op) {a b:Wire R} {bank}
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
theorem CM {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
    (ha:AD u bank a) (hb:AD u bank b) :
    ∃ q next,Reach u roots q next ∧ AD u next (combine op a b) ∧
      (∀ v,AD u bank v → AD u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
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
theorem Bb {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:AD u bank a) (hb:AD u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ AD u bank x ∧ AD u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases AI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,AT hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,AT hu ha,hb,cost_inv a,rfl⟩
theorem CF {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:AD u bank a) (hb:AD u bank b) :
    ∃ q next,Reach u roots q next ∧ AD u next (comb d a b) ∧
      (∀ v,AD u bank v → AD u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=Bb hd ha hb
  rw [e,← cx,← cy]
  exact CM roots op hp hx hy
theorem mem_kept {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ kept k a xs):x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem BJ {R u} {goal:Wire R} (nc:¬Constant goal) {s ws}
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
    obtain ⟨r,T,hT,hz,inc,le⟩:=CF roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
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
theorem Cm (f:Wire Row):table (inv f) = neg (table f):=by
  rw [← Af (neg (table f)),obs_neg,Bi]
theorem CJ (d:Bool) (f g:Wire Row):table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [AU,Ai,AU,AU]; cases d <;> rfl
theorem Ac {u} {bank:List (Wire Row)} {a} (h:AD u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply Ae
    cases b
    · exact Or.inl (bit_ext fun i=>(AU _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(AU _ i).trans (bit_one i).symm)
  · have:=Cm a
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
    rw [List.map_cons,List.map_cons,CJ] at sub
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
theorem CV {u} {roots:List Sig} {p bank T} (hp:proper T) (nT:AN T = true) (nR:roots.all AN = true)
    (h:Reach u (roots.map observe) p bank) (hit:AD u bank (observe T)) :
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
theorem BB {u T k S} (h:Live u T k S) (roots:List Sig) (a:Sig)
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
def BQ (T:Sig) (roots:List Sig) (a:Sig):Prop :=
  ∃ r s:Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem Ay {u roots T L} (hp:proper T) (nT:AN T = true) (nR:roots.all AN = true)
    (essential:∀ a ∈ roots,BQ T roots a)
    (noRun:AG u T L roots.toFinset):Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=CV hp nT nR h ha
  have he:roots.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact BB run roots a hs r s hd iso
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
  (∀ a ∈ rootsW R,BQ (W T) (rootsW R) a) ∧ proper (W T)
theorem Ah {T R E} (h:baseOK T R E = true):BaseP T R:=by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess:∀ a ∈ rootsW R,BQ (W T) (rootsW R) a:=by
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
  exact Ay b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb:∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws:List Sig) (a b:Sig) (d:Nat) (ka kb:Bool):List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem Bu {l:List Sig} (h:l.Nodup) (a:Sig) : (l.erase a).toFinset = l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem Cb {u} {T:Sig} {cap:Nat} {ws:List Sig} (hn:ws.Nodup) (out:T ∉ ws)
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
    have hz:=BK tail _ (Finset.mem_insert_self _ _)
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
    have sc:=Ch tail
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
theorem CP (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem CQ {rest:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem Cg {rest:List Nat} {a b z:Nat} {ka kb:Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length:=by
    rw [Be,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,CP]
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
theorem CY {l:List Nat} (h:asc l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,AG u (W T) k (s.map W).toFinset
theorem CL (u T k):LevelN u T k []:=fun _ h=>by cases h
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
theorem AE {u R T E K W'} (hB:baseOK T R E = true) (hI:LevelN u T K W')
    (h:W'.contains (R.map xN) = true):LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def AF {R S:Type} (rows:S → R) (a:Wire R):Wire S:=fun r=>a (rows r)
theorem Bj {R S:Type} (rows:S → R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (AF rows) = kept k (AF rows a) (ws.map (AF rows)):=by cases k <;> rfl
theorem At {R S:Type} (rows:S → R) (d) (a b:Wire R) :
    AF rows (comb d a b) = comb d (AF rows a) (AF rows b):=by unfold comb; split_ifs <;> rfl
theorem Bs {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
    Run u (AF rows goal) s (ws.map (AF rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,Bj,At] at ih ⊢; exact Run.two op hd ka kb ih
theorem BI {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
    (nc:¬Constant (AF rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (AF rows)))
    (hl:∀ q bs,Reach u roots q bs → AD u bs (AF rows goal) → L ≤ q) :
    L + mass (ws.map (AF rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=BJ nc (Bs rows h) roots hp hs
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
  have hn:RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,At]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=Bb (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>AM _ (hP v hv),?_,fun v hv=>AM _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f:Row → Row} {bank P} (hP:PS u f bank P) (i:Nat):AD u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem Ci {u} {f:Row → Row} {roots} (cs:List (Nat × Nat × Nat)) {bank p P} (hr:Reach u roots p bank)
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
theorem Aw {u} {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) {bank P} (hP:PS u f bank P) :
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
        obtain ⟨ih1,ih2⟩:=Aw dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add]; exact ih2
    · simp only [hc,Bool.cond_true] at h
      obtain ⟨ih1,ih2⟩:=Aw dom hP vs (Nat.add acc 1) s0 h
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
theorem Ca {u R T c k rest a b o ka kb} (hc:CutP u R T c) (ho:opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h:cutEval u k rest a b (nb o a b) ka kb c = true) :
    AG u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold cutEval at h
  cases hr0:cutRest u c.1 c.2.2.2 rest 0 with
  | none=>rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1,hs0⟩:=Aw dom hP rest 0 s0 hr0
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
    have bound:=BI f (list_run run _ nd rfl) nc r1 supp lo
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
  obtain ⟨bank,b1,b2⟩:=Ci q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using Bo dom b2,lo⟩
def rename (f:Row → Row) (a:Sig):=table fun r=>bit (f r) a
theorem AP (f:Row → Row) (a:Sig) (r:Row):bit r (rename f a) = bit (f r) a:=AU _ _
theorem CW (f:Row → Row) (d:Nat) (a b:Sig):rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [AP,bit_bin]
theorem CX (f:Row → Row) (onto:Function.Surjective f):Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [AP,AP,hr] at he
  exact he
theorem BD (f:Row → Row):rename f zero = zero ∧ rename f one = one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (AP f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (AP f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem CG {u T k S} (h:Live u T k S) (f:Row → Row) (onto:Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=CX f onto
  obtain ⟨fz,fo⟩:=BD f
  have pp (v) (p:proper v):proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,CW] at fresh ih ⊢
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
theorem BE:∀ (i:Fin 5) (r:Row),CD i.val r ∧ sig i.val (sig i.val r) = r:=by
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
  rcases (BE ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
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
    rw [AP,AP,(BE ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem CS {u T k} (l:List Nat) (hT:symOK T l = true) (s:List Nat)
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
      have onto:Function.Surjective (sig i):=fun r=>⟨sig i r,(BE ⟨i,hi⟩ r).2⟩
      have r2:=CG run (sig i) onto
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
theorem BR (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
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
  have he:=BR b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem BO {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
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
theorem BP {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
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
theorem Az (N:Nat):∀ (m x:Nat),x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [mkRep,Nat.zero_mul,Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=Az N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * mkRep N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (mkRep N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem BA (N:Nat):∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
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
      exact BA N m x hx i' j (by omega) hj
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
theorem BN (w:Nat):∀ (Q:List Nat) j (hj:j < Q.length),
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
      exact BN w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj)
theorem BT {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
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
theorem Bd {tree:Index α} {i:Nat} {x:α} (h:get16 tree i = some x) :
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
def cutTail:Index CutV → Nat → List CutV
  | .nil,_=>[]
  | .node (.inl cs) _ _,i=>cs.drop i
  | .node (.inr mid) l r,i=>bif Nat.blt i mid then cutTail l i else cutTail r (Nat.sub i mid)
theorem CE {ct:Index CutV} {i:Nat} {c:CutV} (h:c ∈ cutTail ct i) :
    c ∈ ct.flatten:=by
  induction ct generalizing i with
  | nil=>exact h
  | node tag l r hl hr =>
    cases tag with
    | inl cs=>exact List.mem_of_mem_drop h
    | inr mid =>
      simp only [cutTail] at h
      cases hb:Nat.blt i mid with
      | false =>
        rw [hb,Bool.cond_false] at h
        exact List.mem_append_right _ (hr h)
      | true =>
        rw [hb,Bool.cond_true] at h
        exact List.mem_append_left _ (hl h)
def cutAny (u:Bool) (k:Nat) (rest:List Nat)
    (a b z:Nat) (ka kb:Bool):Nat → List CutV → Bool
  | fuel + 1,c :: cs =>
    cutEval u k rest a b z ka kb c || cutAny u k rest a b z ka kb fuel cs
  | _,_=>false
theorem CZ {u R T k rest a b o ka kb} {cs:List CutV}
    (hct:∀ c ∈ cs,CutP u R T c) (ho:opOK u o = true)
    (hn : (kidW rest a b (nb o a b) ka kb).Nodup) (fuel:Nat)
    (h:cutAny u k rest a b (nb o a b) ka kb fuel cs = true) :
    AG u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
  induction fuel generalizing cs with
  | zero=>exact False.elim (Bool.false_ne_true h)
  | succ f ih =>
    cases cs with
    | nil=>exact False.elim (Bool.false_ne_true h)
    | cons c ct =>
      change (cutEval u k rest a b (nb o a b) ka kb c ||
        cutAny u k rest a b (nb o a b) ka kb f ct) = true at h
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · exact Ca (hct c (List.mem_cons_self ..)) ho hn h
      · exact ih (fun x hx=>hct x (List.mem_cons_of_mem _ hx)) h
def goodIx:Index α → Bool
  | .nil=>true
  | .node (.inl _) _ _=>true
  | .node (.inr mid) l r=>Nat.beq (Index.flatten l).length mid && goodIx l && goodIx r
theorem nth_get (l:List α) (i:Nat):nth l i = l[i]? := by
  induction l generalizing i with
  | nil=>rfl
  | cons x xs ih=>cases i <;> simp [nth,ih]
theorem CN {t:Index α} (h:goodIx t = true) (i:Nat) :
    get16 t i = t.flatten[i]? := by
  induction t generalizing i with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>exact nth_get xs i
    | inr mid =>
      simp only [goodIx,Bool.and_eq_true] at h
      have hw:=Nat.eq_of_beq_eq_true h.1.1
      simp only [get16,Index.flatten,List.getElem?_append,hw]
      by_cases hi:i < mid
      · simp [hi,show Nat.blt i mid = true from Nat.blt_eq.mpr hi,hl h.1.2]
      · simp [hi,show Nat.blt i mid = false from Bool.eq_false_iff.mpr (fun q=>hi (Nat.blt_eq.mp q)),hr h.2]
def mkCutIx (z:Index SliceD) (c:Nat × List (Nat × Nat × Nat)):CutV :=
  let s:=(get16 z c.1).getD (0,0,[],false)
  (s.1,s.2.1,c.2.length,(mkPool true (initPool s.1 s.2.2.1) c.2).map (cutNorm true s.1))
theorem CR (z:Index SliceD) (hz:goodIx z = true) (c:Nat × List (Nat × Nat × Nat)) :
    mkCutIx z c = mkCut true z.flatten c:=by
  unfold mkCutIx mkCut
  rw [CN hz,List.getD_eq_getElem?_getD]
def cutIx (z:Index SliceD):Index (Nat × List (Nat × Nat × Nat)) → Index CutV
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (mkCutIx z))
  | .node (.inr k) l r=>Index.branch k (cutIx z l) (cutIx z r)
theorem AB (z b) (hz:goodIx z = true) :
    (cutIx z b).flatten = b.flatten.map (mkCut true z.flatten):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs =>
      simp only [cutIx,Index.leaf,Index.flatten]
      exact congrArg (fun f=>xs.map f) (funext (CR z hz))
    | inr k=>simp only [cutIx,Index.branch,Index.flatten,hl,hr,List.map_append]
def hintOK (u:Bool) (k n0 n1 nl:Nat) (cuts:Index CutV) (_kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (rest:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then cutAny u k rest a b z ka kb 4 (cutTail cuts i)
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
theorem CO {u R T t k next o rest a b ja jb i} {ct:Index CutV} {nx:Index (List Nat)} (ht:TabsP u R T t)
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
        apply CS l hsym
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
          exact hgen _ (Cg nk)
        have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le hsub hcard]
        exact hn s (hnx ▸ Bd hn1)
  · rw [h1,Bool.cond_true] at hi
    exact CZ (fun c h=>ht.1 c (hct ▸ CE h)) ho4 nk _ hi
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
  have hvw:vw < 2 ^ (M * N):=Az N M (packVraw w (Q.map (Nat.pow 2))) (Ar w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw':vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall]; exact BO
    · simp only [vw',hu,Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=packU_tb N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [BA N M (packVraw w (Q.map (Nat.pow 2))) (Ar w Q) i j hi hj,BN w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv':vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,BP hvw hlt_idx,etv]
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
    · exact Nat.and_lt_two_pow _ BO
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [tb_land,BP hv_lt hlt_idx,eu,ev] at hm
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
      · exact CO ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact BT ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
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
    rcases CQ hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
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
theorem CH {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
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
    obtain ⟨nd,ndW⟩:=CY ha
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
    apply Cb ndW hTm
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
      exact CH ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
      have hfl:=Cc hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem Ax {u R T E t k next} {ct:Index CutV} {nx:Index (List Nat)} (hB:baseOK T R E = true) (ht:TabsP u R T t)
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
      · exact Ax hB ht hct hnx hn ss hs' hl st hst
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
theorem BH {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms} {nx:Index (List Nat)}
    (hs:List Nat) (hC:DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI:LevelN u T k next) (hnl:nl = next.length) (hnx : (Index.flatten nx) = next)
    (h:Am u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact Ax hB ht ecuts hnx hI Wpart hs h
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
theorem Cl (r:Row):PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he:sample r = fun i:Fin 6=>r.val.testBit i.val:=funext (CB r)
  rw [he]; exact ti_row r
theorem theTable (T:Nat):∀ r:Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,Cl]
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
theorem CI (x:Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i; rw [Bt]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem CK {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates AH).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x:=by
  have heq' : (execute C.gates AH).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← CI x]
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
    · intro ha; obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact BB run AH a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u:Bool} {T L:Nat} {E} (hB:baseOK T [0,1,2,3,4,5] E = true) (low:LowN u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k AH.toFinset:=by
  intro k small run
  have nd:AH.Nodup:=(Ah hB).2.2.1
  have steps:=list_run run AH nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=BJ (Aa (Ah hB).2.2.2.2.2) steps (AH.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem Cd (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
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
      exact Cd g (hgs g (List.mem_cons_self ..)) a b hle hj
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
private lemma BG (gs:List Gate) (h:gs.countP isNot = 1) :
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
private lemma Av (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
private lemma Au (p q:Nat) (hle:p &&& q = p) :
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
theorem BF {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (plainOf T) Tp = true)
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
        AY C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (Au p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1:C.gates.countP isNot = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=BG C.gates h1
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
        AY pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (Au p0 p1 h01)
      have hpre12:∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        AY pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (Au p1 p2 h12)
      have hpre23:∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        AY pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (Au p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW]; rw [Av,Av]; simp only [x,List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW]; rw [Av,Av]; simp only [x,List.length_ofFn]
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
def Ce (base width:Nat) (words:List Nat):List Nat :=
  words.flatMap (hintWord base width)
def mapCode (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def mapValue (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else tbF (xN (Nat.sub (Nat.div c 2) 1)) r ^^ tbF c 0
def mapRow (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if mapValue (mapCode m i) r then Nat.pow 2 i else 0)) 0) 64

def BL (R:List Nat) (T:Nat) (R':List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=mapCode m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>tbF (xN i) (mapRow m r) == mapValue c r)) &&
  (List.range 64).all (fun r=>let q:=mapRow m r; tbF d q && ((tbF T q ^^ fl) == tbF G r))
theorem mkMap {R T R' E' G d k vs m fl} (b:baseOK G R' E' = true) (lo:LowN true R' G k)
    (h:BL R T R' G d vs m fl = true):Ag true R T (d,k,vs,fl):=by
  have bp:=Ah b
  simp only [BL,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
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

def U (b n:Nat) (ws:List Nat):List Nat:=Ce b n ws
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
abbrev Z:=CL true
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
  BH hs hc hp hn ((BY nx).trans hx) h
abbrev Code:=BinaryTree (Option Nat)
abbrev V (value:Nat):Code := .node (some value) .nil .nil
abbrev J (left right:Code):Code := .node none left right
def BS:Nat → Nat → List Nat → List Code → Code
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let rest:=Nat.shiftRight w 1
    bif Nat.beq (Nat.land w 1) 0 then
      match xs with
      | x :: more=>BS fuel rest more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>BS fuel rest xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):Code :=
  BS len shape (U b n ws) []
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
    else match Bx pairs.2 (Nat.sub h base) with
      | some v=>[Nat.div v pairs.1,Nat.mod v pairs.1]
      | none=>[]
def BU (stop:Nat):List Nat → List Nat → List (List Nat)
  | [],_=>[]
  | x :: xs,acc =>
    if Nat.beq x stop then acc.reverse :: BU stop xs []
    else BU stop xs (x :: acc)
def MX (stop len b n:Nat) (ws:List Nat):Index (List Nat) :=
  toC16 (BU stop ((U b n ws).take len) [])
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
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))

def Wd:PackedIx:=WX 789 18446744073709551616 32 [0x33ff000033ff000033cccc0033cccc0033333300000000003300cc003300cc003300330000000000330000003300000022002200220022000f00cc000f00cc000f0000000f0000000ccccc000ccccc000c000c000c000c000a000a000a000a0000fff00000fff00000ffd00000ffd00000ffcc0000ffcc0000ffaa0000ffaa0000ff000000ff000000fcfc0000fcfc0000f0f00000f0f00000eeee0000eeee0000cccc0000cccc0000cc000000cc000000aaaa0000aaaa0000888800008888000055550000000000005544000055440000550000005500000050500000505000003300000033000000222200002222000000cc000000cc000000aa000000aa,0xea00ea00ea00ea00dd00cc00dd00cc00cfcccc00cfcccc00cf00cc00cf00cc00cf000000cf000000ccffcc00ccffcc00cccccc00cccccc00ccaaee00ccaaee00cc44cc00cc44cc00cc44cc00cc00cc00cc00ee00cc00ee00cc00cc00cc00cc00cc000000cc000000c400c400c400c400c000cc00c000cc00bb00aa00bb00aa00bb000000bb000000af00aa00af00aa00ae00ae00ae00ae00aaccee00aaccee00aa00aa00aa00aa00880088008800880055ffaa0055ffaa00555555000000000055005500000000005500440055004400550000005500000050005000500050004f0044004f0044004500440045004400444444004444440044004400440044,0xa2a0a2a0a2a0a2a0a0e0a0e0a0e0a0e0a0a0a0a0a0a0a0a080808080808080806060606060606060545004405450044050544440505444403ff000003ff00000303cccc0303cccc0300ff000300ff000300030003000300020202020202020200ffff0000ffff0000ffcccc00ffcccc00ff00f000ff00f000ff00ee00ff00ee00ff00cc00ff00cc00ff00aa00ff00aa00ff004400ff004400ff000000ff000000fcfcfc00fcfcfc00fc00fc00fc00fc00fc000000fc000000fa00fa00fa00fa00f800f800f800f800f400f400f400f400f0f0f000f0f0f000f000f000f000f000f0000000f0000000eeeeee00eeeeee00ee00ee00ee00ee00ec00ec00ec00ec,0xf0f0c000f0f0c000f0f0a0a0f0f0a0a0f0f05000f0f05000f0f000c0f0f000c0f0f00000f0f00000f0c0f0c0f0c0f0c0f0c0f000f0c0f000f0acc880f0acc880f0a0f0a0f0a0f0a0f080f080f080f080f040f040f040f040f03ff000f03ff000f030f000f030f000f0300000f0300000f00ff000f00ff000f00cfcc0f00cfcc0f00cc000f00cc000f003f000f003f000f000f0c0f000f0c0f000f000f000f000f0000000f0000000e0e0e0e0e0e0e0e0e0a0e0a0e0a0e0a0ccc0ccc0ccc0ccc0ccc00cc0ccc00cc0cae0cae0cae0cae0c4c0c4c0c4c0c4c0c0c0c0c0c0c0c0c0c00cccc0c00cccc0afa0afa0afa0afa0ace0ace0ace0ace0aaa0aaa0aaa0aaa,0x22a222a222a222a22222aa222222aa222222222222222222121212121212121211ff111100ff000011ff000011ff0000115511550000000011115555000000001111111100000000111100001111000011001100110011000fff0ccc0fff0ccc0fff00000fff00000ffa0ffa0ffa0ffa0ff00ff00ff00ff00fef00ee0fef00ee0fcfcccc0fcfcccc0fcf0fcc0fcf0fcc0fcf0ace0fcf0ace0fcf00cc0fcf00cc0fcf00000fcf00000fcc0fcc0fcc0fcc0fcc00cc0fcc00cc0faf00aa0faf00aa0faa0faa0faa0faa0f4f00440f4f00440f0fffaa0f0fffaa0f0fff000f0fff000f0fcccc0f0fcccc0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0c0c0f0f0c0c,0x3333f0f03333f0f03333cccc3333cccc33333333000000003333332233333322333333003333330033333030333330303333222233332222333311003333110033330000333300003330fff03330fff033303330333033303323ffaa3323ffaa3322ffaa3322ffaa33223322332233223303ff003303ff003300ffcc3300ffcc3300ff003300ff003300cc003300cc0033007700330077003300330033003300330000003300000032fa32fa32fa32fa323232323232323230ff000030ff000030f030f030f030f030ba30ba30ba30ba30303030303030303000ff003000ff002a2a2a2a2a2a2a2a22f222f222f222f222ee22ee22ee22ee22aa22aa22aa22aa,0x4f444f444f444f444e4e4e4e4e4e4e4e4c4c4c4c4c4c4c4c4848484848484848454544444545444444ff444444ff444444ff444400ff000044ff000044ff000044f444f444f444f444ee44ee44ee44ee44cc44cc44cc44cc44cc00cc44cc00cc44554444445544444444ff444444ff4444444444444444444444444400000000444400004444000040cc44cc00cc00cc40404444404044443f2a3f2a3f2a3f2a3f0fff003f0fff003c3c3c3c3c3c3c3c33ff330033ff330033ff30f033ff30f033ff22aa33ff22aa33ff00cc33ff00cc33ff000033ff000033f033f033f033f033ccff0033ccff0033cc33cc33cc33cc33770000337700003333ff003333ff00,0x55550000000000005550555055505550554455445544554455445500554455005544444455444444554400005544000055115511000000005511550055115500551111110000000055055500550555005500ddcc5500ddcc5500555500000000550055445500554455005500550055005500550000000000550000005500000050ff000050ff000050f050f050f050f050dc55dd00cc00cc50dc50dc50dc50dc50d050d050d050d0505455550044444450545555004400445050ffff000000005050555500000000505050505050505050501111000000005010555500004444501055110000000050005500500055004f4f44444f4f44444f4f44440f0f0000,0x7733550077335500773300007733000077227722772277227272727272727272707070707070707066666666666666665fdf55dd0fcf00cc5f5f5f5f0f0f0a0a5f5f55550f0f00005f505f505f505f505f4c5f4c5f4c5f4c5f0f55005f0f55005f0f55000f0f00005f005f005f005f005d0c5d0c5d0c5d0c5a5a5a5a5a5a5a5a55f055f055f055f055df55dd00cf00cc55dddddd00cccccc55dd00cc00cc00cc555a555a555a555a55555555054500445555555505050000555555550044444455555555004400445555555500004444555555550000000055555500555555005555505055555050555544445555444455551111000000005555000055550000,0xaa00aa00aa00aa00a8a8a8a8a8a8a8a8a2a2a2a2a2a2a2a2a0f0a0f0a0f0a0f0a0eca0eca0eca0eca0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a020aaaaa020aaaa8fcf88cc8fcf88cc8f88cfcc8f88cfcc8f888f888f888f888e8e8e8e8e8e8e8e8ccc88cc8ccc88cc8c8c8c8c8c8c8c8c8c8c8888cccccccc8acf88cc8acf88cc8a8a8a8a8a8a8a8a88f888f888f888f888cc88cccccccccc88cc88cc88cc88cc88c888c888c888c888aa88aa88aa88aa8888cccccccccccc8888cccc8888cccc88888888888888888822882288228822828282828282828277777700777777007777333300000000777077707770777077447744774477447733773300000000,0xaaffa0f0aaffa0f0aaff88ccaaff88ccaaff0000ffff0000aaff0000aaff0000aafaaafaaafaaafaaaefaaeeaaefaaeeaaefaaaaaaefaaaaaaeeeeeeaaeeeeeeaaeeaaeeaaeeaaeeaaeeaaaaaaeeaaaaaabbaaaaaabbaaaaaabb0000aabb0000aaafaaaaaaafaaaaaaaf0000aaaf0000aaaeaaaeaaaeaaaeaaaaffeeaaaaffeeaaaaffaaaaaaffaaaaaaeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaaa22aaaaaa22aaaaaa00aaaaaa00aaaa8888aaaa8888aaaa2222aaaa2222aaaa00aaaaaa00aaaaa2aaa2aaa2aaa2aaa0aaa0aaa0aaa0aa88ffccaa88ffccaa88aa88aa88aa88aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00ff00ff00ff00aa00ff00aa00ff00,0xbbeebbeebbeebbeebbbbbb00bbbbbb00bbbbaaaabbbbaaaabbbb0000ffff0000bbbb0000bbbb0000bbb0bbb0bbb0bbb0bbaaffaabbaaffaabbaabbaabbaabbaabb00ff00bb00ff00bb00bb00ff00ff00bb00bb00bb00bb00b2b2b2b2b2b2b2b2b0b0b0b0b0b0b0b0afefaaeeafefaaeeafefaaaaafefaaaaafafeeeeafafeeeeafafaaaaafafaaaaafaf0000afaf0000afabaaaaafabaaaaafaaeeaaafaaeeaaafaaafaaafaaafaaafa0afa0afa0afa0af8caf8caf8caf8caf00eeccaf00eeccaf00af00af00af00af00aa00ff00ff00af00aa00af00aa00aeaeaeaeaeaeaeaeae0cae0cae0cae0caaffaafaaaffaafaaaffaaeeaaffaaeeaaffaaaaaaffaaaa,0xcccc00cccccc00cccccc0044cccc0044cccc0000cccc0000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0cc8ccc88cc8ccc88cc88ffaacc88ffaacc88cccccc88cccccc88cc88cccccccccc88cc88cc88cc88cc880000cc880000cc55cc00cc55cc00cc44cc44cc44cc44cc44cc00cc44cc00cc33cccccc33cccccc33cc00cc33cc00cc0fcc00cc0fcc00cc0ccc0ccc0ccc0ccc0ccc00cc0ccc00cc08cc08cc08cc08cc00ff00cc00ff00cc00cccccc00cccccc00cc44cc00cc44cc00cc00cc00cc00cc000000cc000000c8c8c8c8c8c8c8c8c888c888c888c888c4c4c4c4c4c4c4c4c0eac0eac0eac0eac0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c000cc00c000cc00,0xccffcc88ccffcc88ccffcc00ccffcc00ccff88aaccff88aaccff00ccccff00ccccff0000ccff0000ccfcccfcccfcccfccceecceecceecceeccddccddccccccccccddccccccddccccccddcc88ccddcc88ccddcc00ccddcc00ccdd0055cccc0000ccdd0000ccdd0000cccfcccccccfcccccccfcc00cccfcc00cccf0000cccf0000ccccffeeccccffeeccccffccccccffccccccff00ccccff00cccceeeecccceeeeccccddddccccccccccccddccccccddcccccccceecccccceecccccccccccccccccccccccc00000000cccccc88cccccc88cccccc44cccccc44cccccc00cccccc00cccc8888cccccccccccc8888cccc8888cccc4444cccc4444cccc4400cccc4400,0xdddddd00dddddd00ddddccccddddccccddddccccccccccccdddd8888dddd8888ddd0ddd0ddd0ddd0ddccddccddccddccddccddccccccccccddccccccddccccccddcc5500ddcc5500ddcc5500cccc0000ddcc0000ddcc0000dd55cc00cc00cc00dcdcdcdcdcdcdcdcdc50dc50dc50dc50d5c0d5c0d5c0d5c0d0d0d0d0d0d0d0d0cfcfcfcccfcfcfcccfcfcccccfcfcccccfcf0000cfcf0000cfcccfcccfcccfcccfcc0f00cfcc0f00cfcc0000cfcc0000cf8fcc88cf8fcc88cf8acc88cf8acc88cf0fcc00cf0fcc00cf00cccccf00cccccf00cc00cf00cc00cecececececececece0ace0ace0ace0accffcceeccffcceeccffccccccffccccccffccaaccffccaa,0xf000ffccf000ffccf000ff00f000ff00f000f500f000f500f000f0f0f000f0f0f000f000f000f000f0003300f0003300efaaeeaaefaaeeaaefaa0000efaa0000eeffeeeeeeffeeeeeeffaaaaeeffaaaaeeff0000eeff0000eeeeeeeeeeeeeeeeeeeeee00eeeeee00eeeeaaaaeeeeaaaaeeee00eeeeee00eeeeee0000ffff0000eeee0000eeee0000eee0eee0eee0eee0eecceecceecceecceeaaffaaeeaaffaaeeaaeeeeeeaaeeeeeeaaeeaaeeaaeeaaeeaa0000eeaa0000ee0eee0eee0eee0eee00eeeeee00eeeeee00ee00ff00ff00ee00ee00ee00ee00ecececececececececa0eca0eca0eca0eaeaeaeaeaeaeaeaeac0eac0eac0eac0e0e0e0e0e0e0e0e0,0xf0f0f5f5f0f0f0f0f0f0f5f500000000f0f0f0f0f0f0f0f0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0333300000000f0f03030f0f03030f0f03000f0f03000f0f000f0f0f000f0f0f00030f0f00030f0f00000f0f00000f0c0ff00f0c0ff00f0c0f0c0f0c0f0c0f0a0ffaaf0a0ffaaf0a0f0a0f0a0f0a0f0a03322f0a03322f050f050f050f050f040ff44f040ff44f0330000f0330000f030ffff0000ccccf030ffff00000000f030ff33a020aa22f030ff3300000000f030f030f030f030f030f000f030f000f030b030f030b030f030333300000000f0303030f0303030f0300000f0300000f010ff1100000000,0xf500f500f500f500f4f4f4f4f4f4f4f4f444ff44f444ff44f444f444f444f444f3ff333300000000f3f0f3f0f3f0f3f0f3a2f3a2f3a2f3a2f2f2f2f2f2f2f2f2f0fff0f4f0fff0f4f0fff0f0f0fff0f0f0fff0ccf0fff0ccf0fff000f0fff000f0ffc0ccf0ffc0ccf0ffa0aaf0ffa0aaf0ff00ccf0ff00ccf0ff0000f0ff0000f0fcffff00ccccccf0fcffff00cc00ccf0fcffff00000000f0fcfcfcf0fcfcfcf0fcf0fcf0fcf0fcf0fc00ccf0fc00ccf0fc0000f0fc0000f0faf0faf0faf0faf0f50000f0f50000f0f4f0f4f0f4f0f4f0f0ffff00000000f0f0fffaf0f0fffaf0f0fff0f0f0fff0f0f0ff00f0f0ff00f0f0fcfcf0f0fcfcf0f0fafaf0f0fafa,0xfc00fcfcfc00fcfcfc00fc00fc00fc00faffeaeefaffeaeefaffaaaafaffaaaafafafafafafafafafafaeaeafafaeaeafafabbbbaaaaaaaafafabbbb00000000fafaaaaafafaaaaafaf8faf8faf8faf8faf2faf2faf2faf2faf0faf0faf0faf0faeafaeafaeafaeafac8fac8fac8fac8fabaffbbaaaaaaaafabafabafabafabafaaaffaafaaaffaafaaafaaafaaafaaafa50fa50fa50fa50fa32fa32fa32fa32fa0afa0afa0afa0afa02fa02fa02fa02fa00fa00fa00fa00f8f8f8f8f8f8f8f8f888f888f888f888f800f800f800f800f6f6f6f6f6f6f6f6f5f0f5f0f5f0f5f0f5f0f5f0f0f0f0f0f5f00000f0f00000f5c4f5c4f5c4f5c4f5a0f5a0f5a0f5a0,0xff030000ff030000ff02ff02ff02ff02ff00fffcff00fffcff00fff0ff00fff0ff00ffeeff00ffeeff00ffccff00ffccff00ffaaff00ffaaff00ff55ff00ff00ff00ff22ff00ff22ff00ff00ff00ff00ff00ff0000000000ff00f000ff00f000ff00ee00ff00ee00ff00ccccff00ccccff00cc00ff00cc00ff00aa00ff00ff00ff00aa00ff00aa00ff004400ff004400ff003300ff003300ff001100ff001100ff000000ff000000feaafeaafeaafeaafcfcfcfcfcfcfcfcfcfcfc00fcfcfc00fcfcf0f0fcfcf0f0fcfcccccfcfcccccfcfc333300000000fcfc00fcfcfc00fcfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcccff00fcccff00fcccfcccfcccfccc,0xff444444ff000000ff440000ff440000ff40ff44ff40ff44ff33ffff00000000ff33ff3300000000ff33ff30ff33ff30ff33ff22ff33ff22ff33ff00ff33ff00ff33f030ff33f030ff33ccccff33ccccff33cc00ff33cc00ff33bb3300000000ff33aa22ff33aa22ff33333300000000ff330000ff330000ff30ff30ff30ff30ff300000ff300000ff22ff22ff22ff22ff11ff11ff00ff00ff11ff1100000000ff11ff00ff11ff00ff111111ff000000ff11111100000000ff110000ff110000ff0fffccff0fffccff0fff0aff0fff0aff0fff00ff0fff00ff0ff000ff0ff000ff0f3300ff0f3300ff0eff0eff0eff0eff0cff0cff0cff0cff0aff0aff0aff0a,0xffbb0000ffbb0000ffba0000ffba0000ffb0ffb0ffb0ffb0ffafffaaffafffaaffaaffeeffaaffeeffaaffaaffaaffaaffaafaaaffaafaaaffaaf0a0ffaaf0a0ffaaeeaaffaaeeaaffaacc88ffaacc88ffaabbaaffaabbaaffaaaaaaffaaaaaaffaa3322ffaa3322ffaa0000ffff0000ffaa0000ffaa0000ffa0ffa0ffa0ffa0ff8aff8aff8aff8aff88ffccff88ffccff88ff88ff88ff88ff88cc88ff88cc88ff70ff70ff70ff70ff55ff00ff55ff00ff55ff00ff00ff00ff55cc44ff55cc44ff55aa00ff55aa00ff50ff50ff50ff50ff4fff44ff4fff44ff45ff44ff45ff44ff44ff44ff44ff44ff44ff44ff00ff00ff44ff00ff44ff00ff444444ff444444,0xfff0f0f0fff0f0f0fff0aaa0fff0aaa0fff05550fff05550fff03330fff03330fff00f00fff00f00fff00000fff00000ffeeffeeffeeffeeffeeffaaffeeffaaffeeff00ffeeff00ffeeeeeeffeeeeeeffeeaaaaffeeaaaaffee0000ffee0000ffd0ffd0ffd0ffd0ffcfff00ffcfff00ffccffccffccffccffccff88ffccff88ffccff44ffccff44ffccff00ffccff00ffcceeccffcceeccffccccccffccccccffcccc00ffcccc00ffccbb00ffccbb00ffccaa88ffccaa88ffcc5544ffcc5544ffcc3300ffcc3300ffcc00ccffcc00ccffcc0044ffcc0044ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffbbffbb00000000ffbbbbbbaaaaaaaaffbbbbbb00000000,0xffffaa22ffffaa22ffffaa00ffffaa00ffff8888ffff8888ffff5500ffff5500ffff4444ffff4444ffff33ff00cc00ccffff33ff00000000ffff333300000000ffff3300ffff3300ffff2222ffff2222ffff111100000000ffff0f00ffff0f00ffff00f0ffff00f0ffff00eeffff00eeffff00ccffff00ccffff00aaffff00aaffff0044ffff0044ffff0022ffff0022ffff0000ffff0000fffcfffcfffcfffcfffcffccfffcffccfffcff00fffcff00fffc00ccfffc00ccfffafffafffafffafffaaaaafffaaaaafff8fff8fff8fff8fff4fff4fff4fff4fff3333300000000fff0ffff00000000fff0fff0fff0fff0fff0ffc0fff0ffc0fff0ff00fff0ff00,0xffffffffaaaaaaaaffffffff0fcf00ccffffffff0fcf0000ffffffff0f0f0000ffffffff00ccccccffffffff00cc00ccffffffff0000ccccffffffff00000000fffffff0fffffff0ffffffeeffffffeeffffffccffffffccffffffaaffffffaaffffff00ffffff00fffffafafffffafafffffaaafffffaaafffff0f0fffff0f0fffff000fffff000ffffeeeeffffeeeeffffccccffffccccffffcc00ffffcc00ffffaaaaffffaaaa]
def n0T:=0x2e2e2e2e2e2e2e2e
def n0R:List Nat:=[0,1,2]
def n0E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n0B:Bp n0T n0R n0E:=by decide +kernel
def n0zi:=(@Index.leaf SliceD [])
def n0Z:List SliceD:=n0zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok:AA n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIx n0zi n0C
def n0t:Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp:TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg:Cf n0R n0T n0E n0t 0 4 4 n0X:=AC n0B n0tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n0w:Code:=K 7 0x64 1024 409 [0xc961d6a14d]
def n0d2:=F Wd 789 (Y n0w 805 1024 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L:Lo n0R n0T 3:=by
  have f2:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 1) rfl rfl
  have q2:L n0T 2 n0d2:=(f2 n0d2 (U 2 512 []) (by decide +kernel))
  exact AE n0B q2 (by decide +kernel)
def n1T:=0x24e024e024e024e
def n1R:List Nat:=[0,1,2,3]
def n1E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n1B:Bp n1T n1R n1E:=by decide +kernel
def n1z0:List SliceD:=[(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n1zi:=(@Index.leaf SliceD n1z0)
def n1Z:List SliceD:=n1zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok:AA n1R n1T n1Z :=
  (show AA n1R n1T n1z0 from zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x624) n0B n0L (by decide +kernel)) (zNil)))
def n1C:=(BC (JC 16 2 0x80))
def n1X:=cutIx n1zi n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp:TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg:Cf n1R n1T n1E n1t 2 5 11 n1X:=AC n1B n1tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n1w:Code:=K 11 0x724 1024 409 [0x537259d834875a8]
def n1d3:=F Wd 789 (Y n1w 805 1024 [0x639])
def n1x3:=(B n1d3)
def n1d4:=F Wd 789 (Y n1w 805 1024 [0x6c7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L:Lo n1R n1T 5:=by
  have f3:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 2) rfl rfl
  have q3:L n1T 3 n1d3:=(f3 n1d3 (U 2 512 []) (by decide +kernel))
  have e3:1 = n1d3.length:=by decide +kernel
  have f4:=S n1cfg (nx:=n1x3) q3 e3 rfl
  have q4:L n1T 4 n1d4:=(f4 n1d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact AE n1B q4 (by decide +kernel)
def n2T:=0x1818181818181818
def n2R:List Nat:=[0,1,2]
def n2E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n2B:Bp n2T n2R n2E:=by decide +kernel
def n2zi:=(@Index.leaf SliceD [])
def n2Z:List SliceD:=n2zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok:AA n2R n2T n2Z :=
  zNil
def n2C:=(BC [])
def n2X:=cutIx n2zi n2C
def n2t:Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp:TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg:Cf n2R n2T n2E n2t 0 2 6 n2X:=AC n2B n2tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n2w:Code:=K 41 0x1cb9327c4c8 1024 409 [0x1a8c554d8e1e45cd3e4e4e62a4a528c9dc59f449c5dc971796e1d]
def n2d2:=F Wd 789 (Y n2w 805 1024 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n2x2:=(B n2d2)
def n2d3:=F Wd 789 (Y n2w 805 1024 [0x11122deb3dc59e999e82cf5e67ba])
def n2x3:=(B n2d3)
def n2d4:=F Wd 789 (Y n2w 805 1024 [0x13d])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L:Lo n2R n2T 5:=by
  have f2:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 1) rfl rfl
  have q2:L n2T 2 n2d2:=(f2 n2d2 (U 2 512 []) (by decide +kernel))
  have e2:8 = n2d2.length:=by decide +kernel
  have f3:=S n2cfg (nx:=n2x2) q2 e2 rfl
  have q3:L n2T 3 n2d3:=(f3 n2d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3:7 = n2d3.length:=by decide +kernel
  have f4:=S n2cfg (nx:=n2x3) q3 e3 rfl
  have q4:L n2T 4 n2d4:=(f4 n2d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact AE n2B q4 (by decide +kernel)
def n3T:=0x3ca03ca03ca03ca
def n3R:List Nat:=[0,1,2,3]
def n3E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem n3B:Bp n3T n3R n3E:=by decide +kernel
def n3z0:List SliceD:=[(0x5555,5,[1,2,3],false)]
def n3zi:=(@Index.leaf SliceD n3z0)
def n3Z:List SliceD:=n3zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok:AA n3R n3T n3Z :=
  (show AA n3R n3T n3z0 from zCons (mkMap (m:=0x6420) n2B n2L (by decide +kernel)) (zNil))
def n3C:=(BC (JC 16 1 0x0))
def n3X:=cutIx n3zi n3C
def n3t:Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp:TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg:Cf n3R n3T n3E n3t 1 6 10 n3X:=AC n3B n3tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n3w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n3d5:=F Wd 789 (Y n3w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L:Lo n3R n3T 6:=by
  have f5:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 4) rfl rfl
  have q5:L n3T 5 n3d5:=(f5 n3d5 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n3B q5 (by decide +kernel)
def n4T:=0x2ee02ee02ee02ee
def n4R:List Nat:=[0,1,2,3]
def n4E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n4B:Bp n4T n4R n4E:=by decide +kernel
def n4zi:=(@Index.leaf SliceD [])
def n4Z:List SliceD:=n4zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok:AA n4R n4T n4Z :=
  zNil
def n4C:=(BC [])
def n4X:=cutIx n4zi n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp:TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg:Cf n4R n4T n4E n4t 0 7 9 n4X:=AC n4B n4tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n4w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n4d3:=F Wd 789 (Y n4w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L:Lo n4R n4T 4:=by
  have f3:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 2) rfl rfl
  have q3:L n4T 3 n4d3:=(f3 n4d3 (U 2 512 []) (by decide +kernel))
  exact AE n4B q3 (by decide +kernel)
def n5T:=0x2ce02ce02ce02ce
def n5R:List Nat:=[0,1,2,3]
def n5E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n5B:Bp n5T n5R n5E:=by decide +kernel
def n5z0:List SliceD:=[(0xaaaa,3,[2,1,3],false)]
def n5zi:=(@Index.leaf SliceD n5z0)
def n5Z:List SliceD:=n5zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok:AA n5R n5T n5Z :=
  (show AA n5R n5T n5z0 from zCons (mkMap (m:=0x6341) n0B n0L (by decide +kernel)) (zNil))
def n5C:=(BC (JC 16 1 0x0))
def n5X:=cutIx n5zi n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg:Cf n5R n5T n5E n5t 1 6 10 n5X:=AC n5B n5tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n5w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n5d3:=F Wd 789 (Y n5w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 4:=by
  have f3:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 2) rfl rfl
  have q3:L n5T 3 n5d3:=(f3 n5d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n5B q3 (by decide +kernel)
def n6T:=0x188018801880188
def n6R:List Nat:=[0,1,2,3]
def n6E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n6B:Bp n6T n6R n6E:=by decide +kernel
def n6z0:List SliceD:=[(0xf0f,5,[0,1,3],false)]
def n6zi:=(@Index.leaf SliceD n6z0)
def n6Z:List SliceD:=n6zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok:AA n6R n6T n6Z :=
  (show AA n6R n6T n6z0 from zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zNil))
def n6C:=(BC (JC 16 5 0x2212112012310))
def n6X:=cutIx n6zi n6C
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg:Cf n6R n6T n6E n6t 5 3 13 n6X:=AC n6B n6tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n6w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n6d5:=F Wd 789 (Y n6w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 6:=by
  have f5:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 4) rfl rfl
  have q5:L n6T 5 n6d5:=(f5 n6d5 (U 8 170 [0x100]) (by decide +kernel))
  exact AE n6B q5 (by decide +kernel)
def n7T:=0x2fe02fe02fe02fe
def n7R:List Nat:=[0,1,2,3]
def n7E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n7B:Bp n7T n7R n7E:=by decide +kernel
def n7z0:List SliceD:=[(0x3333,3,[0,2,3],false)]
def n7zi:=(@Index.leaf SliceD n7z0)
def n7Z:List SliceD:=n7zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok:AA n7R n7T n7Z :=
  (show AA n7R n7T n7z0 from zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zNil))
def n7C:=(BC (JC 16 1 0x0))
def n7X:=cutIx n7zi n7C
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp:TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg:Cf n7R n7T n7E n7t 1 8 8 n7X:=AC n7B n7tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n7w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n7d3:=F Wd 789 (Y n7w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L:Lo n7R n7T 4:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3:L n7T 3 n7d3:=(f3 n7d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n7B q3 (by decide +kernel)
def n8T:=0xaee0aee0aee0aee
def n8R:List Nat:=[0,1,2,3]
def n8E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n8B:Bp n8T n8R n8E:=by decide +kernel
def n8zi:=(@Index.leaf SliceD [])
def n8Z:List SliceD:=n8zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok:AA n8R n8T n8Z :=
  zNil
def n8C:=(BC [])
def n8X:=cutIx n8zi n8C
def n8t:Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp:TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg:Cf n8R n8T n8E n8t 0 8 8 n8X:=AC n8B n8tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n8w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n8d3:=F Wd 789 (Y n8w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 4:=by
  have f3:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 2) rfl rfl
  have q3:L n8T 3 n8d3:=(f3 n8d3 (U 2 512 []) (by decide +kernel))
  exact AE n8B q3 (by decide +kernel)
def n9T:=0x1fae0e001fae0e
def n9R:List Nat:=[0,1,2,3,4]
def n9E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,5,13),(4,0,16)]
theorem n9B:Bp n9T n9R n9E:=by decide +kernel
def n9z0:List SliceD:=[(0x55555555,5,[1,4,2,3],false),(0x22222222,3,[2,3,4],false),(0x33333333,6,[2,4,0,3],false),(0xcccccccc,4,[4,3,0,2],false),(0xf0f0f0f0,6,[0,3,1,4],false),(0xff00ff,4,[4,0,1,2],false),(0xffff,4,[2,1,3,0],true),(0x5050505,3,[1,4,3],false)]
def n9z1:List SliceD:=[(0x550055,3,[4,1,2],false)]
def n9zi:=(@Index.branch SliceD 8 (@Index.leaf SliceD n9z0) (@Index.leaf SliceD n9z1))
def n9Z:List SliceD:=n9zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:AA n9R n9T n9Z :=
  (zAppend (show AA n9R n9T n9z0 from zCons (mkMap (m:=0x48620) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64301) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x48307) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x35817) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x84162) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x20864) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6258) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x46020) n0B n0L (by decide +kernel)) (zNil))))))))) (show AA n9R n9T n9z1 from zCons (mkMap (m:=0x20640) n0B n0L (by decide +kernel)) (zNil)))
def n9C:=(IC 16 (BC (JC 32 16 0xc43354a15aa4871478b5c5a62811678b345962c918219820)) (IC 15 (BC (JC 64 15 0x18e18c418a1d062ae87418d850622341899a165848e121859e1648586181061)) (BC (JC 128 5 0x4070c1154a8))))
def n9X:=cutIx n9zi n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[[]],[1,2,3,9,10,11,13,15,16,17,18,19,20],[0,4,5,6,7,8,12,14,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg:Cf n9R n9T n9E n9t 36 13 19 n9X:=AC n9B n9tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n9w:Code:=K 67 0x75a29bc993931e4c8 1024 409 [0xbb54dc6725c6b169d9f46a21dc5ef2b32baad2aaa226b7bd00138451040fc6308c02fc9bde03c84c03315]
def n9h:Code:=K 29 0x1e4f81b0 64 682 [0x248df00b70f1e1403898502]
def n9d4:=F Wd 789 (Y n9w 805 1024 [0x367beb99a43ace55d363dd2c4])
def n9x4:=(B n9d4)
def n9d5:=F Wd 789 (Y n9w 805 1024 [0xb9ee91f55c23dab87e7ba47ee9e43f6741d9f3eaa85ccc363dd2a0f9fb86e90f74dc83d1b243dd37887ba6c4])
def n9x5:=(B n9d5)
def n9d6:=F Wd 789 (Y n9w 805 1024 [0xfba47e1373e7cd50bd1586c7b86d90f70da83dc3720f70da2])
def n9x6:=(B n9d6)
def n9d7:=F Wd 789 (Y n9w 805 1024 [0x3ee1b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 8:=by
  have f4:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 3) rfl rfl
  have q4:L n9T 4 n9d4:=(f4 n9d4 (U 32 102 [0xfffe210b02]) (by decide +kernel))
  have e4:5 = n9d4.length:=by decide +kernel
  have f5:=S n9cfg (nx:=n9x4) q4 e4 rfl
  have q5:L n9T 5 n9d5:=(f5 n9d5 (Y n9h 36 64 [0x9f427f1ddd4a00000034f4d127bbf75a0d35ad347fdbbbbb027f000ba3ccd4ad81cdfe9e8777a4bf37eb49e1a]) (by decide +kernel))
  have e5:16 = n9d5.length:=by decide +kernel
  have f6:=S n9cfg (nx:=n9x5) q5 e5 rfl
  have q6:L n9T 6 n9d6:=(f6 n9d6 (Y n9h 36 64 [0x49276db6c7ef3bbbdd9bbe5eeeeeeeaa0666676b67dbd24000b002af05bb7eeec8889ad6b5b6b6aa4467a7f55ca4445b6da055bb56b5dddf5aaa94a535adda0b,0xbb2fbae493779333cfcceaf3333d12493b6bb555b5b2222db068d6c3cce9f28f0afc7772490772aa999984867e0ae2999111373aee007602aade77737737d9,0x19fdf0f7249249764f76ff]) (by decide +kernel))
  have e6:9 = n9d6.length:=by decide +kernel
  have f7:=S n9cfg (nx:=n9x6) q6 e6 rfl
  have q7:L n9T 7 n9d7:=(f7 n9d7 (Y n9h 36 64 [0x32fc9f5fd1e492493b6db6db6d3f9d5e7379d3e6493b6b3f6]) (by decide +kernel))
  exact AE n9B q7 (by decide +kernel)
def n10T:=0x2e002e002e002e
def n10R:List Nat:=[0,1,2,3]
def n10E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n10B:Bp n10T n10R n10E:=by decide +kernel
def n10zi:=(@Index.leaf SliceD [])
def n10Z:List SliceD:=n10zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok:AA n10R n10T n10Z :=
  zNil
def n10C:=(BC [])
def n10X:=cutIx n10zi n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp:TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg:Cf n10R n10T n10E n10t 0 4 12 n10X:=AC n10B n10tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n10w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n10d3:=F Wd 789 (Y n10w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L:Lo n10R n10T 4:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3:L n10T 3 n10d3:=(f3 n10d3 (U 2 512 []) (by decide +kernel))
  exact AE n10B q3 (by decide +kernel)
def n11T:=0xa333a000a333a
def n11R:List Nat:=[0,1,2,3,4]
def n11E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,4,20)]
theorem n11B:Bp n11T n11R n11E:=by decide +kernel
def n11z0:List SliceD:=[(0x33333333,4,[0,2,3,4],false)]
def n11zi:=(@Index.leaf SliceD n11z0)
def n11Z:List SliceD:=n11zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:AA n11R n11T n11Z :=
  (show AA n11R n11T n11z0 from zCons (mkMap (m:=0x86402) n7B n7L (by decide +kernel)) (zNil))
def n11C:=(BC (JC 16 1 0x0))
def n11X:=cutIx n11zi n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[1,3,4,5,8,9,12,13,17,19],[0,2,6,7,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 1 10 22 n11X:=AC n11B n11tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n11w:Code:=K 11 0x724 1024 409 [0x9da1d6a14dc96ed]
def n11d4:=F Wd 789 (Y n11w 805 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 5:=by
  have f4:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 3) rfl rfl
  have q4:L n11T 4 n11d4:=(f4 n11d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n11B q4 (by decide +kernel)
def n12T:=0x8e8e8e8e8e8e8e8e
def n12R:List Nat:=[0,1,2]
def n12E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n12B:Bp n12T n12R n12E:=by decide +kernel
def n12zi:=(@Index.leaf SliceD [])
def n12Z:List SliceD:=n12zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok:AA n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIx n12zi n12C
def n12t:Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp:TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg:Cf n12R n12T n12E n12t 0 4 4 n12X:=AC n12B n12tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n12w:Code:=K 7 0x64 1024 409 [0xc961d6a14d]
def n12d3:=F Wd 789 (Y n12w 805 1024 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L:Lo n12R n12T 4:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3:L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  exact AE n12B q3 (by decide +kernel)
def n13T:=0x8ee08ee08ee08ee
def n13R:List Nat:=[0,1,2,3]
def n13E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n13B:Bp n13T n13R n13E:=by decide +kernel
def n13z0:List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n13zi:=(@Index.leaf SliceD n13z0)
def n13Z:List SliceD:=n13zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok:AA n13R n13T n13Z :=
  (show AA n13R n13T n13z0 from zCons (mkMap (m:=0x6042) n12B n12L (by decide +kernel)) (zNil))
def n13C:=(BC (JC 16 1 0x0))
def n13X:=cutIx n13zi n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 1 7 9 n13X:=AC n13B n13tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n13w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n13d4:=F Wd 789 (Y n13w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 5:=by
  have f4:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 3) rfl rfl
  have q4:L n13T 4 n13d4:=(f4 n13d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n13B q4 (by decide +kernel)
def n14T:=0x8aeeee008aeeee
def n14R:List Nat:=[0,1,2,3,4]
def n14E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,17,21),(3,17,25),(4,2,18)]
theorem n14B:Bp n14T n14R n14E:=by decide +kernel
def n14z0:List SliceD:=[(0xf0f0f0f0,5,[0,1,3,4],false)]
def n14zi:=(@Index.leaf SliceD n14z0)
def n14Z:List SliceD:=n14zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok:AA n14R n14T n14Z :=
  (show AA n14R n14T n14z0 from zCons (mkMap (m:=0x86142) n13B n13L (by decide +kernel)) (zNil))
def n14C:=(BC (JC 16 1 0x0))
def n14X:=cutIx n14zi n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[1,2,3,5,6,7,9,10,11,13,14,15,17,19,23],[0,4,8,12,16,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp:TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg:Cf n14R n14T n14E n14t 1 15 17 n14X:=AC n14B n14tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n14w:Code:=K 11 0x724 1024 409 [0x9da1d6a14dc96ed]
def n14d5:=F Wd 789 (Y n14w 805 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L:Lo n14R n14T 6:=by
  have f5:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 4) rfl rfl
  have q5:L n14T 5 n14d5:=(f5 n14d5 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n14B q5 (by decide +kernel)
def n15T:=0x3ea03ea03ea03ea
def n15R:List Nat:=[0,1,2,3]
def n15E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n15B:Bp n15T n15R n15E:=by decide +kernel
def n15z0:List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n15zi:=(@Index.leaf SliceD n15z0)
def n15Z:List SliceD:=n15zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok:AA n15R n15T n15Z :=
  (show AA n15R n15T n15z0 from zCons (mkMap (m:=0x6420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zNil)))
def n15C:=(BC (JC 16 2 0x80))
def n15X:=cutIx n15zi n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp:TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg:Cf n15R n15T n15E n15t 2 7 9 n15X:=AC n15B n15tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n15w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n15d5:=F Wd 789 (Y n15w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L:Lo n15R n15T 6:=by
  have f5:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 4) rfl rfl
  have q5:L n15T 5 n15d5:=(f5 n15d5 (U 2 512 [0x1]) (by decide +kernel))
  exact AE n15B q5 (by decide +kernel)
def n16T:=0xffaee000ffaee
def n16R:List Nat:=[0,1,2,3,4]
def n16E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,2,10),(4,0,16)]
theorem n16B:Bp n16T n16R n16E:=by decide +kernel
def n16z0:List SliceD:=[(0x55555555,6,[1,2,3,4],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,4,[3,2,0,4],true),(0xf0f0f0f,4,[0,4,1,3],true),(0xff00ff,4,[0,4,1,2],true),(0xffff,4,[1,3,2,0],true),(0x11111111,5,[2,3,4],false),(0x550055,3,[1,4,2],false)]
def n16z1:List SliceD:=[(0x5555,3,[1,3,2],true),(0x3030303,3,[0,4,3],false),(0x330033,3,[0,4,2],false)]
def n16zi:=(@Index.branch SliceD 8 (@Index.leaf SliceD n16z0) (@Index.leaf SliceD n16z1))
def n16Z:List SliceD:=n16zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok:AA n16R n16T n16Z :=
  (zAppend (show AA n16R n16T n16z0 from zCons (mkMap (m:=0x86420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x92416) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x49063) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x40963) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x4638) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x64200) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x40620) n0B n0L (by decide +kernel)) (zNil))))))))) (show AA n16R n16T n16z1 from zCons (mkMap (m:=0x4630) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x40602) n0B n0L (by decide +kernel)) (zNil)))))
def n16C:=(IC 32 (IC 16 (BC (JC 16 16 0x876924416616816716414714616b18b6126916514516114110)) (BC (JC 16 16 0x621866828a64289622421816a28147241472846928f41289642856828d42281692454126a1))) (IC 16 (BC (JC 16 16 0x6494696b96a967965944947969945986198d472826926166266612)) (IC 16 (BC (JC 64 16 0xc288184205aca81672a2d94a81642a0510a62262590a846929a09876929989)) (BC (JC 128 4 0xa122038)))))
def n16X:=cutIx n16zi n16C
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[[]],[1,2,3,5,6,7,9,11,12,13,14,15,16,17,18,19],[0,4,8,10,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp:TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg:Cf n16R n16T n16E n16t 68 16 16 n16X:=AC n16B n16tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n16w:Code:=K 129 0x1df64e4c9e4c64f264e2637321eb11f04 1024 409 [0x2ed13f06baee1a125d96a358ce1c73daa568942086e1403c01b07b7edb9f26095dcc5bd6158081130130440593a1b84f19b8b00c570ac17036b86c113179dad1c680f036e0c9702875fb1ef08c614d6a316]
def n16h:Code:=K 49 0x1e7581f135870 128 585 [0x48b0c3884d023d88c0a08190ddc07e80e3c20a20be]
def n16d3:=F Wd 789 (Y n16w 805 1024 [0x1e7bb5bca0ef7a6fc1ebb49bd2d078b4fb])
def n16x3:=(B n16d3)
def n16d4:=F Wd 789 (Y n16w 805 1024 [0x1496de8ff9075e8bfc165e3a103f91e4ae8f946de8f941ca35839d17af89f7bd27d8aef2935bd19500629057a3e5074d272f7a4fbcede9f913b47ca56f75794cb,0x4a35eff15abd6bd3f075e994de7b2f5ec7178ef17fa365e4bb41d733767f18b0e9a550e9b671ecc26f293dbd1f30ede8f980eb99bb3f89794ed157bca5c3cd37,0x11f4fc05bd566176cfa8f901f21b0372dd87f1f581b94b5a3e53af47ca55d1f2a3bddef9403e73b01f3171bfc55af4d9f])
def n16x4:=(B n16d4)
def n16d5:=F Wd 789 (Y n16w 805 1024 [0x1de5420a36d35dca4fbdfe29257bcc208b6d1f2a00df3fe28ad798415de5420af7949cbd1f2a00dca2f4d426768f95006f9ff145e99844ed1f2a197a3e540096,0x375e76f9f1d9fcde7e85b67e3659cc6d667311d915cbb98b84d72ee59ca8455e9b948405b7f8a2f3f211e6f50838db47ca80fe61b94573a67217081cc23c95,0xb53761ba6c72e6bf3e9f99eccb129b99c6c5e666b1790da0372a1ab07f141606e57c0e539d60e53ac394e0d8394aa0d7a6cf9b2573a6ce399865aec12d75e96,0x3ab9987ca3fe2b709b5ce5c5bb9a8fb07d367ad2c4bcfacbca5a01f2be46f2a2d7bca8d5ef4fc5eb9f573372e])
def n16x5:=(B n16d5)
def n16d6:=F Wd 789 (Y n16w 805 1024 [0x8f951a6ecfe281cb9afcfa659ccd7645e5059795f21379508f3795092bbca8495ef2a1057795099dbca844e])
def n16x6:=(B n16d6)
def n16d7:=F Wd 789 (Y n16w 805 1024 [0x3ca84])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L:Lo n16R n16T 8:=by
  have f3:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 2) rfl rfl
  have q3:L n16T 3 n16d3:=(f3 n16d3 (U 2 512 []) (by decide +kernel))
  have e3:6 = n16d3.length:=by decide +kernel
  have f4:=S n16cfg (nx:=n16x3) q3 e3 rfl
  have q4:L n16T 4 n16d4:=(f4 n16d4 (U 128 73 [0x80a348a8084988c2247611a39021122c6911c810]) (by decide +kernel))
  have e4:60 = n16d4.length:=by decide +kernel
  have f5:=S n16cfg (nx:=n16x4) q4 e4 rfl
  have q5:L n16T 5 n16d5:=(f5 n16d5 (Y n16h 68 128 [0x39dd1566a355c4d36d9bd7f063b3d9ace57455adf9ad2d7bd5d04c2b9fb900cc0142a6bcc2ca65a631a42f4975a714f3cfd98ef358d4a8c9e86338988adfaab,0xbebfa367d2515449f437a5b3eb436fb3245f657ec8913dc92279efaea5f5c7eb6daf36b7d697d534dafe2d970a888828519d75fba6acd36ab6ebb6edb0f8759,0x755544557b6aaac3adff4d54da3d2ff967381d7f853531d22221b4ef6fbb6ed85add1110d8d3399dbecdbb6f6d4000cc079e79e7b620544801bd4a23cf3cf59e,0xd49d17f6a266f8a8888066f72888921d898d19da98c6373fbce73863697ad56763ce73e2634f6eb997d4f6e395948d8bf0d6dc8ed4c03302aa96026f488889b,0x1cacacaca444a4fd62289f977715ff45f8ffc57eb25f8bdbaeff797de6bfd6f3c97f8dbf32d1fd000aaa330001bf2a255d1b2919990df86aaaa]) (by decide +kernel))
  have e5:83 = n16d5.length:=by decide +kernel
  have f6:=S n16cfg (nx:=n16x5) q5 e5 rfl
  have q6:L n16T 6 n16d6:=(f6 n16d6 (Y n16h 68 256 [0x9911f6a2f6a0b949739ce04da97919f7df6ee73bc18c63253da5a67c4c79c598046ce977df7dbabd9bf39cf044448cfc90fc8ed925b596464d2901f7df3dad6f,0x58c63c2c0ee739d14b879ad2b0aca6466c5b4cd71363975739ce06dc999f9b18c63bac37739de0c003b545116b5acc65820d0977df7dbb3d875ad6b89563c93d,0x489c56c48ac00ede9efbeddf52ec00e739cef8d49ce7397d2333204de9389c6c796aa98c63be24c7b45b6b5be312b5ad60402c2be80c60511ce73888c3526b0c,0x15ad6b5c82b584e5c1094b92448cba2666464f06bbbbbbc4300bfc7bfffffffffe00359999a9a64e686b40067f7df3bfa7f002d6b5adf1c9dad6b000965201793,0x1d68cb89a8310c027fff28ffffffffffffffff99800c1b1ac8b124e0b2acc92d2e4bbbbc3b0cbbbc2af04ad6b5ae495ac895d3704c004093d7458c631908b205,0x2eef2cbbbbbcaaeeeef28bbbbbbbbbaaaacea1dd3f212d85430bad3da1218442daa2c1af2fffffffffcabffffffffffa4d4d0ee8ca89c126f6ccc0a3b02bd26,0x7fd111593511319251111915024b2085d5498f62d]) (by decide +kernel))
  have e6:15 = n16d6.length:=by decide +kernel
  have f7:=S n16cfg (nx:=n16x6) q6 e6 rfl
  have q7:L n16T 7 n16d7:=(f7 n16d7 (Y n16h 68 128 [0xc762b3d98c96233996c86333594bbbd15dddde82eeeeeffff49ffffffffffffffff]) (by decide +kernel))
  exact AE n16B q7 (by decide +kernel)
def n17T:=0x8fe08fe08fe08fe
def n17R:List Nat:=[0,1,2,3]
def n17E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n17B:Bp n17T n17R n17E:=by decide +kernel
def n17z0:List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n17zi:=(@Index.leaf SliceD n17z0)
def n17Z:List SliceD:=n17zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:AA n17R n17T n17Z :=
  (show AA n17R n17T n17z0 from zCons (mkMap (m:=0x6042) n12B n12L (by decide +kernel)) (zNil))
def n17C:=(BC (JC 16 1 0x0))
def n17X:=cutIx n17zi n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[[],[0]],[1,2,3,4,5,6,7,11],[0,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 1 8 8 n17X:=AC n17B n17tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n17w:Code:=K 43 0x7b0b9327c90 1024 409 [0x53527c9717875a8aea3a8e228769b950d3f4a8ac2742bc59f4c5676]
def n17d3:=F Wd 789 (Y n17w 805 1024 [0x478d868d864e52709be876143bf219b7])
def n17x3:=(B n17d3)
def n17d4:=F Wd 789 (Y n17w 805 1024 [0x7919c66be877c143bfba1df790efdc877ce])
def n17x4:=(B n17d4)
def n17d5:=F Wd 789 (Y n17w 805 1024 [0x11df])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 6:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3:L n17T 3 n17d3:=(f3 n17d3 (U 2 512 []) (by decide +kernel))
  have e3:8 = n17d3.length:=by decide +kernel
  have f4:=S n17cfg (nx:=n17x3) q3 e3 rfl
  have q4:L n17T 4 n17d4:=(f4 n17d4 (U 32 102 [0x84061400501167]) (by decide +kernel))
  have e4:7 = n17d4.length:=by decide +kernel
  have f5:=S n17cfg (nx:=n17x4) q4 e4 rfl
  have q5:L n17T 5 n17d5:=(f5 n17d5 (U 16 128 [0x38ec000000a1750000009264]) (by decide +kernel))
  exact AE n17B q5 (by decide +kernel)
def n18T:=0xa4cee000a4cee
def n18R:List Nat:=[0,1,2,3,4]
def n18E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9),(4,2,18)]
theorem n18B:Bp n18T n18R n18E:=by decide +kernel
def n18z0:List SliceD:=[(0xaaaaaaaa,5,[2,4,1,3],false),(0xcccccccc,6,[2,3,0,4],false),(0x88888888,4,[3,4,2],true)]
def n18zi:=(@Index.leaf SliceD n18z0)
def n18Z:List SliceD:=n18zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok:AA n18R n18T n18Z :=
  (show AA n18R n18T n18z0 from zCons (mkMap (m:=0x58371) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x85317) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x42711) n12B n12L (by decide +kernel)) (zNil))))
def n18C:=(BC (JC 32 3 0x4100))
def n18X:=cutIx n18zi n18C
def n18t:Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,2,3,5,6,7,10,11,14,17,19],[0,4,8,9,12,13,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp:TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg:Cf n18R n18T n18E n18t 3 11 21 n18X:=AC n18B n18tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n18w:Code:=K 11 0x724 1024 409 [0x9da1d6a14dc96ed]
def n18d6:=F Wd 789 (Y n18w 805 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L:Lo n18R n18T 7:=by
  have f6:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 5) rfl rfl
  have q6:L n18T 6 n18d6:=(f6 n18d6 (U 4 256 [0x5555555aaaaaa0000000000]) (by decide +kernel))
  exact AE n18B q6 (by decide +kernel)
def n19T:=0x2aeeee002aeeee
def n19R:List Nat:=[0,1,2,3,4]
def n19E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,19,23),(3,17,25),(4,2,18)]
theorem n19B:Bp n19T n19R n19E:=by decide +kernel
def n19z0:List SliceD:=[(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[4,1,2,0],true)]
def n19zi:=(@Index.leaf SliceD n19z0)
def n19Z:List SliceD:=n19zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok:AA n19R n19T n19Z :=
  (show AA n19R n19T n19z0 from zCons (mkMap (m:=0x86042) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x20758) n4B n4L (by decide +kernel)) (zNil))))
def n19C:=(BC (JC 32 3 0x4100))
def n19X:=cutIx n19zi n19C
def n19t:Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,17,19,21],[0,4,8,12,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp:TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg:Cf n19R n19T n19E n19t 3 15 17 n19X:=AC n19B n19tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n19w:Code:=K 17 0x1ca70 1024 409 [0x21d6a14dc56761302bc96ed]
def n19d4:=F Wd 789 (Y n19w 805 1024 [0x4eef49dd6])
def n19x4:=(B n19d4)
def n19d5:=F Wd 789 (Y n19w 805 1024 [0x83dd])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L:Lo n19R n19T 6:=by
  have f4:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 3) rfl rfl
  have q4:L n19T 4 n19d4:=(f4 n19d4 (U 2 512 []) (by decide +kernel))
  have e4:2 = n19d4.length:=by decide +kernel
  have f5:=S n19cfg (nx:=n19x4) q4 e4 rfl
  have q5:L n19T 5 n19d5:=(f5 n19d5 (U 8 170 [0x888048688]) (by decide +kernel))
  exact AE n19B q5 (by decide +kernel)
def n20T:=0xaccee000accee
def n20R:List Nat:=[0,1,2,3,4]
def n20E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,17,21),(3,1,9),(4,2,18)]
theorem n20B:Bp n20T n20R n20E:=by decide +kernel
def n20z0:List SliceD:=[(0xaaaaaaaa,4,[3,1,2,4],false)]
def n20zi:=(@Index.leaf SliceD n20z0)
def n20Z:List SliceD:=n20zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok:AA n20R n20T n20Z :=
  (show AA n20R n20T n20z0 from zCons (mkMap (m:=0x83641) n8B n8L (by decide +kernel)) (zNil))
def n20C:=(BC (JC 16 1 0x0))
def n20X:=cutIx n20zi n20C
def n20t:Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[1,2,3,5,6,7,10,11,14,15,17,19],[0,4,8,9,12,13,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp:TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg:Cf n20R n20T n20E n20t 1 12 20 n20X:=AC n20B n20tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n20w:Code:=K 11 0x724 1024 409 [0x9da1d6a14dc96ed]
def n20d4:=F Wd 789 (Y n20w 805 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L:Lo n20R n20T 5:=by
  have f4:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 3) rfl rfl
  have q4:L n20T 4 n20d4:=(f4 n20d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n20B q4 (by decide +kernel)
def n21T:=0xef0ee000ef0ee
def n21R:List Nat:=[0,1,2,3,4]
def n21E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,5,21)]
theorem n21B:Bp n21T n21R n21E:=by decide +kernel
def n21z0:List SliceD:=[(0x55555555,5,[2,3,4,1],false),(0x22222222,3,[3,2,4],false)]
def n21zi:=(@Index.leaf SliceD n21z0)
def n21Z:List SliceD:=n21zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok:AA n21R n21T n21Z :=
  (show AA n21R n21T n21z0 from zCons (mkMap (m:=0x65290) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x63401) n0B n0L (by decide +kernel)) (zNil)))
def n21C:=(BC (JC 16 2 0x80))
def n21X:=cutIx n21zi n21C
def n21t:Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[1,2,3,5,6,7,12,13,14,15,17,18,19],[0,4,8,9,10,11,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp:TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg:Cf n21R n21T n21E n21t 2 13 19 n21X:=AC n21B n21tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n21w:Code:=K 11 0x724 1024 409 [0x9da1d6a14dc96ed]
def n21d5:=F Wd 789 (Y n21w 805 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L:Lo n21R n21T 6:=by
  have f5:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 4) rfl rfl
  have q5:L n21T 5 n21d5:=(f5 n21d5 (U 2 512 [0x3]) (by decide +kernel))
  exact AE n21B q5 (by decide +kernel)
def n22T:=0xa30fa000a30fa
def n22R:List Nat:=[0,1,2,3,4]
def n22E:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,1,9),(4,4,20)]
theorem n22B:Bp n22T n22R n22E:=by decide +kernel
def n22z0:List SliceD:=[(0xaaaaaaaa,4,[4,2,1,3],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,4,3],false),(0x330033,3,[0,2,4],false),(0xffff,4,[2,0,1,3],false)]
def n22zi:=(@Index.leaf SliceD n22z0)
def n22Z:List SliceD:=n22zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok:AA n22R n22T n22Z :=
  (show AA n22R n22T n22z0 from zCons (mkMap (m:=0x38561) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x68412) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x60402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x8264) n8B n8L (by decide +kernel)) (zNil))))))
def n22C:=(BC (JC 64 5 0x20610200))
def n22X:=cutIx n22zi n22C
def n22t:Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[[]],[1,3,4,5,6,7,12,13,17,19],[0,2,8,9,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp:TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg:Cf n22R n22T n22E n22t 5 10 22 n22X:=AC n22B n22tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n22w:Code:=K 17 0x1ca64 1024 409 [0x2766a21dc9715bb54d1740d]
def n22d3:=F Wd 789 (Y n22w 805 1024 [0x1ee0])
def n22x3:=(B n22d3)
def n22d4:=F Wd 789 (Y n22w 805 1024 [0x77ae0fad0])
def n22x4:=(B n22d4)
def n22d5:=F Wd 789 (Y n22w 805 1024 [0xef5a])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L:Lo n22R n22T 6:=by
  have f3:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 2) rfl rfl
  have q3:L n22T 3 n22d3:=(f3 n22d3 (U 2 512 []) (by decide +kernel))
  have e3:1 = n22d3.length:=by decide +kernel
  have f4:=S n22cfg (nx:=n22x3) q3 e3 rfl
  have q4:L n22T 4 n22d4:=(f4 n22d4 (U 8 170 [0x2d]) (by decide +kernel))
  have e4:2 = n22d4.length:=by decide +kernel
  have f5:=S n22cfg (nx:=n22x4) q4 e4 rfl
  have q5:L n22T 5 n22d5:=(f5 n22d5 (U 8 170 [0xb0a453630]) (by decide +kernel))
  exact AE n22B q5 (by decide +kernel)
def n23T:=0x2e77fe002e77fe
def n23R:List Nat:=[0,1,2,3,4]
def n23E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,4,20)]
theorem n23B:Bp n23T n23R n23E:=by decide +kernel
def n23z0:List SliceD:=[(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,5,[1,4,2,3],true),(0x33333333,4,[0,3,2,4],true),(0xcccccccc,4,[3,0,2,4],false),(0xf0f0f0f,6,[4,0,1,3],true),(0xf0f0f0f0,6,[1,3,0,4],false),(0xff00ff,5,[1,2,0,4],true),(0xffff,6,[1,3,2,0],true)]
def n23z1:List SliceD:=[(0xffff0000,4,[0,1,2,3],false),(0x5050505,3,[1,3,4],false),(0xa0a0a0a0,4,[3,4,1],true),(0x550055,3,[1,2,4],false),(0x3030303,3,[0,3,4],false),(0xf0f,5,[1,3,0],true),(0xff0000,3,[0,1,2],false)]
def n23zi:=(@Index.branch SliceD 8 (@Index.leaf SliceD n23z0) (@Index.leaf SliceD n23z1))
def n23Z:List SliceD:=n23zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok:AA n23R n23T n23Z :=
  (zAppend (show AA n23R n23T n23z0 from zCons (mkMap (m:=0x86420) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x49721) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x94603) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x83615) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x29064) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x85137) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x90436) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4629) n6B n6L (by decide +kernel)) (zNil))))))))) (show AA n23R n23T n23z1 from zCons (mkMap (m:=0x18642) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x42171) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x60420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64002) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4027) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x10642) n0B n0L (by decide +kernel)) (zNil)))))))))
def n23C:=(IC 45 (IC 13 (BC (JC 64 13 0x112169851a18184201a4a4225a496a24845040)) (IC 16 (BC (JC 64 16 0x89678a15aa2866b8996161850616b85a2164848e1866a891e143859a14585aa1)) (BC (JC 64 16 0x61a48a921a6883698a299a289668915122856b8a05aa281668a0512221859e16386299e2)))) (IC 31 (IC 15 (BC (JC 64 15 0x19f947e5179e1071c20d96a8761aa288ea20a48e966a6288aa62a5969)) (BC (JC 64 16 0x8166e9159fa61e6348ba65e6388fa8e22e88f920e593962e59b963e583921e48b9))) (IC 16 (BC (JC 64 16 0x6160ea0d17a458e22ec8483a6745ea059fa6445ea158fa6061e9148ba4564e90798d23ea158ba69e6099ba)) (BC (JC 128 13 0x706a22d447a5074a1e9d182c509102099dd44b1ba)))))
def n23X:=cutIx n23zi n23C
def n23t:Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,12,13,14,17,18,19,21],[0,11,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp:TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg:Cf n23R n23T n23E n23t 105 17 15 n23X:=AC n23B n23tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n23w:Code:=K 129 0x1de3591ae4c9f24c992ec74c9c986ac98 1024 409 [0x2edc6f19b8b08aeadcb4ecfaa31ab4702a8e959ea79954d6308b92844f13819bf6f16893f2ec4150d272742b9db18684447d034bfaf6bc28e881ac691492b00f02c0964d4d87715c5f006e55734725c59a8]
def n23h:Code:=K 73 0x1fcf0238fb644370a64 128 585 [0x628096c1d2aa448871843806d218dc0d9dad09866f637886a2d88348df05834e8]
def n23j:Code:=K 113 0x1fb154e1b458a9e6b0e393d9065a4 512 455 [0x919323e3c9006442548d1101b15300445b25048d8be63311a6263803820051893094b01d8b90052680ac90bc48189700c671a9423d198b186291d90c8a371c]
def n23g:Nat × PackedIx:=PX 128 20 16384 146 [0xbd78100000b009c3801611381c38c1844080e1f0820000489c78db36d1a3060040b0e1]
def n23d3:=F Wd 789 ((U 1024 51 [0xb4da850c12]).take 4)
def n23x3:=(B n23d3)
def n23d4:=F Wd 789 (Y n23w 805 1024 [0x3ee45a3af722d9aec9dd0abb715cbb61584ede7c94ede61235d2b976f31875f05ff13e09364275ee8523aed8d94f958103])
def n23x4:=(B n23d4)
def n23d5:=F Wd 789 (Y n23w 805 1024 [0xdc13dc3469ee1b29acba65ea7b7cf6f3e7d27b9eda212ed80914ed8434f7044d3d009653b607a40eb17b81c75f0111926bb6040f135ee4413dc0469db00689,0x1434f40ac88ebdc0438caf7010d72a9fba5dba212764ee97b914bb79f3c93c0529fba5dbbcfb898c34f70c8d3dc209a7b87e34c5ee97ba141f4d7b8085995ea7c,0x191d7a04a2caf701f8ebdc09ecac5f3b92d25d8cbbf30bbef3dd2f73b9813b61469ee4b320ebb7cfabc05e3af9e0371d7a2127e4ef3ea2029e8c359ad7f014f70,0x4b3197ddfcee97b8c84f7085875ee0292657cee97b80a4395ee08ee57b823595e8c33af2bdc113af70134b2baa6e09ee0a4627b825580abe0309d76e814f7082,0x1452edde7d948a427b9a5c4f9dd2f719976e8e4a7ceed1a76ef3eca46ca7cee976e8094f705fb06bdc14ccaf7190a5e57b10e0164d76ecbdc4e5acba65e22effc,0xe10abe763e5c9ee6a7135f6f397b7739f95d91a7d8e325e77ce6eec77ed0c77e2b77ec9c77ec8c77c2b77e99c77e93cba5ee7cf25ee7c725ee77f25ebb792edd,0x1c5d53725a4bb1fb8ca62f72215eaee1b35acba6598fbbf9d])
def n23x5:=(B n23d5)
def n23d6:=F Wd 789 (Y n23w 805 1024 [0x8a7b80b253dc060d3dc3d29ee020789af5774bdc64276ef3eca79f9ddcfb85225ee1b229ee1069ee03d29ee00689af7010232bdc0402caf7010072bdc0400c,0xe0869ee0093d02b29ee03d2075ee0215657b809c75cbf9dc0411caf7010432bdc640a7b808224d7b8081995f3ba5dbbcfb10e734cbf997eaeee7dc644bdc14ec,0x3ee9fbc5ecc7ef97f32fd5ddcfb8c897b84214f7097b80e1a7b850d3e03494f773ee03069e8159e9ac5ee09dbe7b779d7ee9fbd4fbe5fceee7dc884bdc02453d,0x1e75fb34fbf773eba18053dc1469ee0869ee079627b80283af70178ebdc06e3af9bbf5779f4c814f40a1a7a04127a060d66bdc04475ee10929fba5dbbcfcddeb,0xfcee02875afdc0504caa7ee0281657cee027ee57b809ab95afdd3e5fcee020ab5fbf70191d7b808275ee0259657b8082a4d7b80941958bdc13e774bb779f638c,0x1152f2a9fbf70152b2bdc05935ee02a46572fe77015132bdc13dc070ebdc64276c0a8ebdd2f7014b32bdc13dc052acaf5774bdc6427cee976ef3afdd3f763f7cb,0x2eff26efaa5dfa4ddf24ee96bf71997b9edc97b9dac97b914bdcd764bdc2909afdfb87253dc3469ee1b29ee0cfe27b832d89ee0129f3dcfb8c862306b5fbf70,0x7dc178caf708554fe7727b9dac4d65d3edf3dbcecb0ac2f01c2ed25d8cbbf30bbef0bbdf0b3496632f53ddebf78bdfcddebf74f97f3ab77eadc])
def n23x6:=(B n23d6)
def n23d7:=F Wd 789 (Y n23w 805 1024 [0x7b765acba65e2eefe6efd5dd2f71909ee0c460d7b80a8ebdc050ebdc04f2caf701055ee0349af70183af40acd7b80f4d7b8081d7b80926bdc07135ee0289])
def n23x7:=(B n23d7)
def n23d8:=F Wd 789 (Y n23w 805 1024 [0x1f701])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L:Lo n23R n23T 9:=by
  have f3:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 2) rfl rfl
  have q3:L n23T 3 n23d3:=(f3 n23d3 (U 2 512 []) (by decide +kernel))
  have e3:1 = n23d3.length:=by decide +kernel
  have f4:=S n23cfg (nx:=n23x3) q3 e3 rfl
  have q4:L n23T 4 n23d4:=(f4 n23d4 (U 128 73 [0x1a73b6]) (by decide +kernel))
  have e4:14 = n23d4.length:=by decide +kernel
  have f5:=S n23cfg (nx:=n23x4) q4 e4 rfl
  have q5:L n23T 5 n23d5:=(f5 n23d5 (Y n23h 105 128 [0x1020409d5d551cbb9d7dd23bf48daaee8dee896b9991597684754eb159cf9bca35fcbcdae115ce6d5b9b492013735ad55495bc75a620deb17ca4da49b7aa36d1,0xa014545df77e0b7ba36040b7060b6d6ee9d394d55b6d26b6fe9bdf1810204081554936bb26d8be76d2cdb5ad64924d6b5ab36db6dad81e5ef6ddca4926c081,0x2df4f27923da5ceb9d601f8c49b6db6da0efbdeef8034c0db7ce74ff27e51e9bd3f96db49b579579cac0e338c3e7ce6a87b9e1384]) (by decide +kernel))
  have e5:127 = n23d5.length:=by decide +kernel
  have f6:=S n23cfg (nx:=n23x5) q5 e5 rfl
  have q6:L n23T 6 n23d6:=(f6 n23d6 (G 275 n23g (Y n23j 105 512 [0x64d35146664d76293327aa9313f99805f33f85fecff97d7fdf32ffe692d8a9dc2ff67fcb25ff7cbc378420ece000bebf85d014c8a485fecff96c8a1ffcddbe99,0xed11e66587519550fcaff7efbff7999af5fec2bfb26febebe9034ee1f96d24b246c9a1cfd7dc1b0ae12993c5267bc5f3ff70f70a30df7c5284d0d576900446d4,0x3b522fbbc0464331af2e397abdf0096440bef08199988acbef89b2c6921d6afb577a47da91499a0dd2665c7511ecf9aabbbc191eddd007d6914934d994476dd,0x18a4a9ae47bc1d999482a5b3d22efbc90620f85598deaacc9545751fcc3655636ad5ab675664cfa1d58c4c599998baebb1312f29d59103c5e61ff05b96d24528f,0x9c0fd697ba49bacf90fff49af694c85fecfec3fef996cb67957ab32f9854b67a45deabd5fc52bf2f2dacc3a286e932152d9e9161c1264db66bed9d6266d7b53d,0x1431daba483260df1d2ba433339dfe09f49caa293e24d08ef824cfbece1767c9ecae3055571c6e4c9c2a1d75d78e2486892a865d75cb37d4a0144520ca635924b,0x139cace5501e877a88f3d0e750e9526639243cd24bc9be9dac9e6668884710e42581519750c79b0470fa8f160695c3f3bd48a4523275e3113647cfc2ebae5870,0x1f0524ff67266703d080fd51017c8bb5414371030d266baebc722586648dc61b9295c1a2ebae5e666cea3dde8f94fc1bab92ece72448d94f1496ce734d39ce7,0xba0281a1e98cb3adfb33130051656009fa87f58d0034250a16a061861a0ea05b86b5a1ace86186184072c68502bb4802c685d338933213860338030c3000052d,0x137d9cc723bf3e687b2bba884a7722aa070c0210400105431c3ea5cd7150fba5c570d40d09feb42c056f5d816e1deb5ae0a6bef40126fbef89615d75cb32d2fe1,0x38c236d485da3aecf81aac44e11f5d1ad139e7a60b99d101a2a851766100fd42482e0a16fd0c79c202d2ac6873327a44dbefc10b5175a69898975f1a68c87b3,0xc11fb9ee8f8f8f8e4768ebb9b8b46e344070baebaebaebcc86187b8e24ceb499e10411c2b837447233da4ecf88d7af5eb2e7690d2638932ba4cf0820b1e3515,0x298a14994502b6c87b726eccf9517db856577b312f55e2c1496b999bf3d47d7a10666cea4ad8562339e78700c4472218793306682090a7ccb0a2904d08284cd0,0x1d9b36642bdcc9977befbe67f0b7e7febafff749f6db27feffba3da67f9ffafff794cd4527fd3d59770cccffde095a5990f83e44ed4fe09eec8b0a64ee4e52b8,0x53f4f7a6aec6eae7a8f71e444253f7c9338ef4cccca29e8794442533511098e23329039099a1333edb23ffeffbee246cd99fc2fd97764cdb5bfe55614688ff,0x14733f30bdb3f8bcfe3c8f6af206f8f1d6749e68df05ed9fc5ba0f97327a1304c6b24c85ed9fc5ba68413af6a6ae57599c90ff1ad1318b3861ec81a651ec03fd,0x14ed9908afbc5f7df33f9616bd7ff70e182baaa0f41ec27c6c3183f87f8d68ccdbdf9fdd697f0c35c28a3a15fdace0dfe74e07955a35256fe415f0e2f28efa26,0x18f535c1235a3380efcf7608699f3a24f8adb3301ed1f5c9603d96cb38072d985595c1803642860938afa86c373d0f272a93289d1c89c84cc12b0b5bf8ababd2f,0x185fc5f99911c59315d113dafe2fccc88e2d37053142e888d689bc879f0585d10ac6edf23e66347b7c6e637923fc5e8f6f9338f1e3c71ea6b824cb7c99c78f1e3,0x65ba2decce3c78f1eb0feb2a18d649a017fb3fe5ce0201b679bbbcdcd666daaaba606ce76262c62d9ce739ce99a764ac07ee6637fb32b17f671636ce2d106888,0x327d3f53dfd1e4c83f7e7870fcd33846b4ccf7e784c9ec3074b745cd6edf5d5eb448dd6bbb57adb85715ba06b3a186187adba2dacce355dc78d7571eb0feb2a1,0xe5a35a28886fcfefdd92e8964b7830fca5be08002fb50d031d3d7538f1febda8f2667bf3c387f983a66fbe71e3c23933fefcf71f4c26730291c99ff7e7c704c,0x7a40b5a84f3e0f75c03a0074406c3b99d674816ad09670807aae3a1fc3ff5d74be180d7de6479131b7e7a480a0a12b0b2993c6b4cccf3e09990d8177100c1b96,0xe5a4d75c94ded735e7e4f60864791987e8eff8bbfc633bd04a3655ea3af232f937fc5e6640cbbe78362deba0d8f430d19a333f32ce000c6ac9907bc0b129fac,0x90213e0f9486aa7477dcad4e67d4859f98d5cbda68d2f44c6dff16af4c87e65de7b8d2f44de43f8b25848de4478f88888125597634bd1a106ff8b0783d117d96,0x663592679099bbc024b2ef1acbebebfb39ce93bb3c9610222223581e0f499e8590213e5c8608e7b32b4b332a8a999993d5beadab3d12c053a828eb5599993d0b,0xc3e1f8df00be0659999bad0f87c3f3d4bc1546016498e45516e5f31efab352d28a56cfcc4a6eae4fdbefbe200411afc30099de824fba6850a5025ad045e74d0,0xc7bdf89dae5aaccceb758b9efcaf062226e4e572b2b22ac5ab7e0f82ae9d118e4dd72b331beeb166f6376ea3394c9595a51562f2fcbfcac7051cdf9999bad0f,0x1321eccd04076b39cf5fbc0bcc1d5bf0f4ddba34a5d6eb179d6055d63a932e95dfaad3d6eb166f52f07a51f777e8c9eae6aacac97d2dd687c3e1f9d75102fcbef,0x384b678f36cf1e495e246f21fd1f1111111133e7ab6d936e4a525c62d9b72bb10f3678d34d34a8a5ee64f3928fe1fc8203c5534d4723bf3e6dca5cd0f678d353,0xab17f6787ccc687afe2f9bc87f43e2222222025371525b39d297678f24170d2530b7e87678f74444444407d7fa71c308e06f279592a])) (by decide +kernel))
  have e6:170 = n23d6.length:=by decide +kernel
  have f7:=S n23cfg (nx:=n23x6) q6 e6 rfl
  have q7:L n23T 7 n23d7:=(f7 n23d7 (Y n23h 105 512 [0x4d9025294a5294a5304e91417e03f06e872820a504fb639db8db1a7689b9ba0e37c69d626ec7506981ef0284a530534fa39c4f0ed87086b81e30e30d901ce7,0x5294a5294a5298503146139ce7f8739c1e27f4143f4fffffff84e739c1de1f608545461e9e61f274e7f8141aa07c40a1294c2ba7d2027f86139cee387a9863dc,0x17b75447c44c6f389088a8d559d555294a5294a52aaaaa0e739d5555bea2a2df39cedb6dbea2a2d091a1633aa5294bdeadf4c9f4aaaaec8aaaf28aadc51e672a8,0x2de89f89e9bb1199591411153a76958750a853464852f12d1284e778948768b8918e14a139b63531335db656e6e851b33723a34e734c6c0a24e1cfb6861492,0x6154cc85550fc389e2755714f3154e4554c51c5fffffff871374534c55171451613e7e1ea6e26a286276771c4d53b038a587feff8a98a38ffebfafefeaaff6fc,0x5a526b8d8245e43b56898df31ab5ef5d47a47d2fa27bf6cd08b88d4a5294a52754cc59c54a5275464594557c57458c5847bdef3ef7bdef7bdef7e2aa898e309f,0x376755582c555556f7aafab9f4aaaaff8aad98d88af5e2532aaae2d7b1a7a7b5747afe27dcf32f8dd371351812ede924fc6f8d83335bc6dae63cdcf5b4db65c4,0x2c99d61ceb227525076db2366db6db2da6db6c7db41a67efd524fa8924925b6684db6c00224405f555555f2201154e4555555fde6ebe4406db6bfbcef2bec397,0x524f7ed9771711801fa49beaa926fbf01faaab4937f6d976db6db6cb79b6c755583c5555d9efdb63eb6d9b71b536da1f1e936db66fd091951fa49257c49417fd,0x13e95555971555eb15552515b8b69cc717a7b5847b5227e3d694eb4eceb5633e37a493f16e6d1d1b5e66bdb9fb2e235ad36c713646c223461dab4546fb8d5af7a,0xae9f4aaaaa48bd7e036db5fde7795feb744ee6c28f2ab003f5054155556e454b05f80fd55560a505fb73f55555cb05ba0e5cc6b76669d5442607eff6cf7ac14d,0xed8fb656cdb2a496da186e7c97f9ba865dd11250e5dcd8eb36db6d9bb36db6db6d9ad36003f7e02faaaaaafbf01faaaaaba62fffffd7ceaab0a8aaaaa1ef55f,0xdeed58cf9b21a6d889122dfd08a49449249249249651247244fb1fb08b126db675c6aa28fc8a9248ed124924924bb6db6db35e6f942c7b4f94924b189287641c,0x37c71c56033154c52451cc5e7de7cfbdeaef7aace3e190fbee8287e91097c5555555314715d315e7eefc4e520131ccc88997d770c704548c7e4579f3ef644604,0x1384a47ec0be7cfafb265eed298f96936db2e4a5294a5294a5294a5294a524df62cdb6cee99f80fc29a40204937f6db639f6c989b6db6d98336d8f744443c85c,0x52b1fd157d45457d9517b1ed1a70ff0e16b02885c0a1294a5294a5294a5294a5295f86c3ebe739ce73fc39ce7baae29e4425c2f9fbafe66c35cbebb923961ce7,0xa3a4924bc4b44dc8a97f13522a5294a52954a5294a5294a5294a5294a530e8a218d18f0d5042e077c7844a527554480c55f51515fcce86983073473c4a5275,0x4f9f3e7cfa52b0e894a52740c86c39f3e7cfaaaa4322a3a4]) (by decide +kernel))
  have e7:20 = n23d7.length:=by decide +kernel
  have f8:=S n23cfg (nx:=n23x7) q7 e7 rfl
  have q8:L n23T 8 n23d8:=(f8 n23d8 (U 128 73 [0x31ebf78f1e3c78d4ee13f148971abd38e1b7c7512a548971a7cb8e5b3bf412a5489e3bfb73]) (by decide +kernel))
  exact AE n23B q8 (by decide +kernel)
def n24T:=0x1a1a1a1a1a1a1a1a
def n24R:List Nat:=[0,1,2]
def n24E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n24B:Bp n24T n24R n24E:=by decide +kernel
def n24zi:=(@Index.leaf SliceD [])
def n24Z:List SliceD:=n24zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok:AA n24R n24T n24Z :=
  zNil
def n24C:=(BC [])
def n24X:=cutIx n24zi n24C
def n24t:Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp:TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg:Cf n24R n24T n24E n24t 0 3 5 n24X:=AC n24B n24tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n24w:Code:=K 23 0x7c9868 1024 409 [0x789a860573344a5c961dc57167d14d]
def n24d1:=F Wd 789 (Y n24w 805 1024 [0x2ff1c])
def n24x1:=(B n24d1)
def n24d2:=F Wd 789 (Y n24w 805 1024 [0xa54dcc9bc8b])
def n24x2:=(B n24d2)
def n24d3:=F Wd 789 ((U 1024 51 [0x21d6a14d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L:Lo n24R n24T 4:=by
  have f1:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 0) rfl rfl
  have q1:L n24T 1 n24d1:=(f1 n24d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n24d1.length:=by decide +kernel
  have f2:=S n24cfg (nx:=n24x1) q1 e1 rfl
  have q2:L n24T 2 n24d2:=(f2 n24d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = n24d2.length:=by decide +kernel
  have f3:=S n24cfg (nx:=n24x2) q2 e2 rfl
  have q3:L n24T 3 n24d3:=(f3 n24d3 (U 4 256 [0x27]) (by decide +kernel))
  exact AE n24B q3 (by decide +kernel)
def n25T:=0x7b207b207b207b2
def n25R:List Nat:=[0,1,2,3]
def n25E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n25B:Bp n25T n25R n25E:=by decide +kernel
def n25z0:List SliceD:=[(0x5555,4,[3,1,2],false),(0xaaaa,3,[1,2,3],false),(0x3333,4,[3,0,2],true),(0xcccc,5,[0,2,3],false),(0xf0f,3,[3,0,1],false),(0xff,4,[0,2,1],false)]
def n25zi:=(@Index.leaf SliceD n25z0)
def n25Z:List SliceD:=n25zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok:AA n25R n25T n25Z :=
  (show AA n25R n25T n25z0 from zCons (mkMap (m:=0x2640) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x462) n12B n12L (by decide +kernel)) (zNil)))))))
def n25C:=(IC 15 (BC (JC 32 15 0x3491c9851a447146890c51630430a208842d446247091851020)) (IC 16 (BC (JC 32 16 0x43cb3a0e98d174c289a20ca1648b289947cb491690728d923ca2e48738)) (BC (JC 64 12 0xa204746698115a6244699105a40659901a654069a48da6a22688481a))))
def n25X:=cutIx n25zi n25C
def n25t:Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[[]],[1,4,5,7,8,9,10],[0,2,3,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp:TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg:Cf n25R n25T n25E n25t 43 7 9 n25X:=AC n25B n25tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n25w:Code:=K 129 0x1d7724e4c9cc64ab64e26ae5269d91724 1024 409 [0x276535fb8f19c4ac62ab6818fe0f8196b5913f37468605390d2c3ba24e3f8e61921dc5717c6a629260d5cd5724a3e8ae286a316c6188174440ae4d618d1c9719aea80a9aa39215bb8a5b440f22a47749c6c]
def n25h:Code:=K 29 0x1f6a6824 64 682 [0x294cc8df6c49d73ea207ac0]
def n25d3:=F Wd 789 (Y n25w 805 1024 [0xc78a9eae2b6773ec2e09f721793c5c873ef01b993c456bde0a09f7809cc9bad833ad82413e113013c5b09c92e2ce4931a8961512d675ad835ae3a0470220a2,0x78c38924bc893b3b4441e7a4979c29f0aba64f4eec9cf1031e226c])
def n25x3:=(B n25d3)
def n25d4:=F Wd 789 (Y n25w 805 1024 [0x1b43f2aeb43a25c0a894f4b4d64144ba3ac031514fbac3fc9e2ebd1cf17586593eeb0b727a0d8faf166af2f0b0abdc315eee0d28eebaf721d785a0914fb90c14c,0x28a7ba3ec2baf740af702af6e82aeb002464fbac47c9f7588d92485d44b862bcc4bc0cb80c88e84a4ce9c5244cb2234f47d851b8a7744b942caf6eb3a25d02ae,0x1927b632e4fc3bab80cb8a74ecbc8648e7ac0e7dd659cfbac61c9f7018c193eeb17b27628b1e5f0ec4979c7d7ab357b8a75eec9d78197a9ebaf721d7b613629,0x7c3594f928a5d648e492eb21f251e5c53d95e7aebdd02bdc08827dd63b64fbac75c9e83258a0ce9c5d1f6147e10dd78663af6e26027dd634e4f85b09cfbac66c,0x1f75a2d93eeb44727cbc2ee09bcf5a1c8ceeb609f759d993f43ae0e7dd66fe4f85a47b7139f759af93c4b8f2e03624bcf029f7599993eeb2ab27a86dd78563a09,0x1ca3e491fb946c9f764e94775a4e7dd69de4f85855eee0d781d6c73eeb4d727dd6976491f97c3b125e7abdc53af70c409f75a45924f723b93e17239928fad1bc9,0x31e83223a4ce9c5e71f5e3c8faf0e47d74b23eba391f5c3cd48f5b3ae2e6332b8bb8a91e5d4363ef3855ee60f2b80cb8a74eee3af72f595ee5ab2bdcb1e5ca3d,0xe1dcc2e4f8610ca3dca8e4fd0c228f31147818a380c50b12450833911d11c4ae6ca5cb94af72955e5363cbc9992f25e4bc8f92fd9cbc739628ed38a3c8628f53,0xd619499d3628b1e11f28647c04512798893c81912741b5e0d3a242f3d24f614f])
def n25x4:=(B n25d4)
def n25d5:=F Wd 789 (Y n25w 805 1024 [0x10557580af7581d7bad8a8a51849e9e175d7bad8ebdd7075eeb62af75d168e7c2ea47ba3eee3baf702af7581d7bae8abdd7a3914fbac24c947bac15c947bac14c,0xeb00073ee183249eea47b2f79e8fbb8a3eee3baf741d7b8157bac057bac0d8a7d3c2eb1232514251184987d3c2e8fb98ec8fb862ebdd6a1657bae055d6c15eeb,0x1f2f0ba91ecbde7ac14f85ba09f7594f924c3eeb209f0ba3eee3baf75b1d7bae057bae0ebdd60804fb613946127a78597bcf5d7bad275eeb63af75b057bae0ebd,0x1d69e64f85d48f747ddc56c73eda59924f2f0ba91ecbde7ae04fbad1bc9461f75a1cfbb8ed827dd67764f85d48c3b187dd1f77147dcb3e5d7bad32c839f6e2724,0xd90c7da9c514253c2f38faf5647d78b3523dccde513dccb65785dc55e5e163e1742a46127a785dc75ee10d7b8a75eec9d7b862bddc1b947bad46c9f771da4e7d,0x93c23f0ee9e2447423c28a28e88c24a5619499d3628b1419d38f2fa19230f84bca992f872f050cbcc4bc8992e9cba0cbc0cb80d8930fad38f])
def n25x5:=(B n25d5)
def n25d6:=F Wd 789 (Y n25w 805 1024 [0x28a13cbc2c7de7abddc55eee3b9f75a4e7dd6c73eeb813eeb609f75c1cfbac14fbac04fbac0e7dd6c53eeba29f75e8e7dd722])
def n25x6:=(B n25d6)
def n25d7:=F Wd 789 (Y n25w 805 1024 [0x3eeb])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L:Lo n25R n25T 8:=by
  have f3:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 2) rfl rfl
  have q3:L n25T 3 n25d3:=(f3 n25d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3:30 = n25d3.length:=by decide +kernel
  have f4:=S n25cfg (nx:=n25x3) q3 e3 rfl
  have q4:L n25T 4 n25d4:=(f4 n25d4 (Y n25h 43 128 [0x4af214ca1e8dfd97228f370a83134f7f53ddcd9cc8eda2c28f2f98cb616c0b66b6612d97cb2630ae1b4ae5935974ca5b03fa0c3fa044afaf26bdd3cd7b99dcf2,0x25b54676f244ee5790d78904093e93de55eef6b6d39f9ee05d76f3a9c4f6b5a5f0875b77d7d7ef07af8b469cb8a1d45b35b2d85b0b2cf15d9e3842d26903ebaf,0x1ffc927ff73318bae2c7e4ffeca89030a2449fffed8059bdf4ee6ee25ed23c5b78d16db16]) (by decide +kernel))
  have e4:191 = n25d4.length:=by decide +kernel
  have f5:=S n25cfg (nx:=n25x4) q4 e4 rfl
  have q5:L n25T 5 n25d5:=(f5 n25d5 (Y n25h 43 256 [0xd0b63360ff1ad799740677ed2f96b7ebc7bafaf3480846d5f5f5e57d78d73755e8e30c3092efa6df166f817d5ebb9ffe6dfffebb925ebeadb1575b715c1d2b5e,0x1279cdffb68b370b3fbd1e731d4d26f8d337af5ee2db13da5702f6e644da57fd3c545fb557eb84d9588cde7abb2f542b4457fa74f5eb605957994635793923ff,0x8d88928436d9edf6c240bffdb4b9fdbaeff09fb4cb7a34a365dffefbbda65bd0e508ffd126937fe50a6957d3e7a5047e96fb489b4b9b60d063fab84fe4224f,0x1f81266f947d64bff008fa3a0816d0e61826f13206745f9b26dabd771525a895695e27e1faef4242556588bf8da049936db3b8fa3c932479b3a9463f90a049932,0xd72b276be75debb9682ecd45e8fdf5dbccebb6db6db97b3d2ff800000007fe753156f143601345c8616f4a5b87b1431cf06cb8619dcccbc99f2cab381fecb05,0x8105326bbd091527bdde758240bfdd674b7d855ca1874d39b9bd4ed3dc12e4e6db6db7f5b9cafdb6db6db6b54f5d76f56af72226bd488f684816abf77b3cdf6f,0x93c302b440db6b9e69c93fdcbe4900d8c7422f5aaf1907f89339332ab18980b22493111a5dcb77ff879b6edb6d09f927d1fb18771ec7941d0167e792fd3fce02,0x5bfd7724d7aef66dcbe5e00db215dfe00049e7800bfb0993cf07feff9b7fffaee49fca4cdf4c9cd9ed774bf237c0009282db6dbf0283f44fe8c9cdb6ef6496c9,0x142a8a726ddfbecf430e38957a920aeef6d7a7453b1ff92f4a4a7e346272d9abd1451cf0a6654ff395a1f1ff3a76db487c9ffd022b88814bc5b15c8e7967367f,0x1f9a0bffb9eddd9668fe86b64be26a226db4ad8babbeefe6d92db6dd77a123adf088aa6178bffd34cd317c9255026e919ebdfe04db6db6db212db6db42407fa92,0x9b5c97b6dfef7b1713685ebc7df8ed7edfd7fcf9db6db7fffff72f90ffc7f91166db66063f2e6b6c11343364d62feeffb6d3592fc6db4acc5b0b2ee4da4c23f,0x16987db4e53efdf0b6d9738fedb5b618db69388b70feb9b6db4ce3ff924d35dc97b6bd8a89b0f6d417791ab8adab6db6d2651bd1084a1a56236f03bb98c4926a6,0x7fc17cffe3fb3f8d3fe6dfffdaeffebfc03e007c3f8b37776db7f6db7f7ebb7c9f396f9f8faff0b435fffdaafb72f61cdc0587424d2e6db6c56fc31919514f0e,0x117b642fb29b6c00001a95a137bb12b6db6d34b8621096eed3ad8adb6db4845ea9e6b3169b6bc0f5eb756900046c128f40c370b791ff1e60c997cbff7f5ffbfff,0x12e4d342493e48db6db6f5e8bc5ed80036d84fdc9adb649638fce79a38959a26b7885a9da334fb66b6bbdb6d77b69c70000369136db489b25ebd6c8425b6db6db,0x1fe85f7ab5ab6db68f210964b9aa7d3ed7fbfde6d5adb6d2125ad48206f9fbc493695836faf779bdbee600008e86db6db6edb6d21252da985ad4dee221598b07,0x17a425addffffb6db6b9085d55cf4844ba0ec78810313f4b9b935b60049ffb2ffffbd7a00074c0fb7f46fa55855b6da0007444b1ffff7af45e2f210965b9e25f2,0x4fd46df82d277a35b6db6d8e27edb79e73f76cf6fb3ff0524da760dbcdadf756f6db7d9c00011f0005663032658739cf269a49a485a932839eee35b7db6fedbd,0x812c92592782]) (by decide +kernel))
  have e5:142 = n25d5.length:=by decide +kernel
  have f6:=S n25cfg (nx:=n25x5) q5 e5 rfl
  have q6:L n25T 6 n25d6:=(f6 n25d6 (Y n25h 43 256 [0x110a2dbf1121c7d9ac77376db6daef6b2e8ea66f1b4731c4ef6d77b66ab6cfd6d6dcb6c3d6d65f19cc79743d8f3087994c00003480c6002c209b809e80a0380db,0x9b43d4a1e9b0f51805581420004f800a19805b5550053c140700067d34a9226f79adbdef3db7fd0265f24c8f3f9e48b7cfedfbd06b392a489b7512dfbf7efbf,0x1deaf6f659b6d8a4e99a64986dfbd8e6dd9cdd6dbb6c6dc54db578f65f972b5ddddedb6d598c25e96e589365d96aaeef6bb6d5d6d7b6da5b626b6a74792a4a70f,0x7ee6f3b94eb13fc845081da20423718b635b3a4fe05709ddde9a79da2c31fcd935d6db6bbda4c61ba214f86d88eeeee0edb595b62eb6d05690777767d36db6db,0x1a07ddc000639067d9f2b5ddddedb680ff000fd05b6d076daeadaf75b68eb6d1dddda04db6db79eb367bc4c6db642108db849b74536e02adb6eedb76136c57dd6,0x6d955fdedb6bc46546d0b7d468cbeef6db7e595a9f6db6db97add2f859b6d80000307780a680adb700064bf057c79c43e061eb50ff800041c000c0af807381be,0x16db6c7ae43fedb04eb76edb6dcc4dfd4e97bedab4c76f3a59b6d70f1ef936db6dbb6db5dad35b6a6b6d6db6dca52a4a81adb6d2cb56d65bf1d7edb6daeeeeed,0x5ef5eb7c6cdb6c181558b888dd10bfc329925d6b17493348b5452f00e733c94ed53bd2e64690ac7cebb3c644d22e223b4e71768841c0db10bf436db999b6d1a,0x14a91a489b6da54913999bbd2c9deca4e773b75f9e3a799ea0aeb5ad221a66758cdd654aa2829b2777d80679a22d8dac6729d9a4c8f58d313dfbe97364ede756f]) (by decide +kernel))
  have e6:18 = n25d6.length:=by decide +kernel
  have f7:=S n25cfg (nx:=n25x6) q6 e6 rfl
  have q7:L n25T 7 n25d7:=(f7 n25d7 (U 64 85 [0xc2df393ec3f83ef3f7cebef6caeeb5c4f3f4]) (by decide +kernel))
  exact AE n25B q7 (by decide +kernel)
def n26T:=0x25e025e025e025e
def n26R:List Nat:=[0,1,2,3]
def n26E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n26B:Bp n26T n26R n26E:=by decide +kernel
def n26z0:List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true)]
def n26zi:=(@Index.leaf SliceD n26z0)
def n26Z:List SliceD:=n26zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok:AA n26R n26T n26Z :=
  (show AA n26R n26T n26z0 from zCons (mkMap (m:=0x4602) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x247) n24B n24L (by decide +kernel)) (zNil))))
def n26C:=(BC (JC 32 4 0x218c100))
def n26X:=cutIx n26zi n26C
def n26t:Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp:TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg:Cf n26R n26T n26E n26t 4 6 10 n26X:=AC n26B n26tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n26w:Code:=K 21 0x1ce498 1024 409 [0x21d53725c5a5b12b15176696a276]
def n26d3:=F Wd 789 (Y n26w 805 1024 [0x4cc67765])
def n26x3:=(B n26d3)
def n26d4:=F Wd 789 (Y n26w 805 1024 [0x137695e9c9d31])
def n26x4:=(B n26d4)
def n26d5:=F Wd 789 (Y n26w 805 1024 [0x9d3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L:Lo n26R n26T 6:=by
  have f3:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 2) rfl rfl
  have q3:L n26T 3 n26d3:=(f3 n26d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n26d3.length:=by decide +kernel
  have f4:=S n26cfg (nx:=n26x3) q3 e3 rfl
  have q4:L n26T 4 n26d4:=(f4 n26d4 (U 8 170 [0x449034d]) (by decide +kernel))
  have e4:3 = n26d4.length:=by decide +kernel
  have f5:=S n26cfg (nx:=n26x4) q4 e4 rfl
  have q5:L n26T 5 n26d5:=(f5 n26d5 (U 8 170 [0x12440000181492329000]) (by decide +kernel))
  exact AE n26B q5 (by decide +kernel)
def n27T:=0x1e1e1e1e1e1e1e1e
def n27R:List Nat:=[0,1,2]
def n27E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n27B:Bp n27T n27R n27E:=by decide +kernel
def n27zi:=(@Index.leaf SliceD [])
def n27Z:List SliceD:=n27zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok:AA n27R n27T n27Z :=
  zNil
def n27C:=(BC [])
def n27X:=cutIx n27zi n27C
def n27t:Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp:TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg:Cf n27R n27T n27E n27t 0 4 4 n27X:=AC n27B n27tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n27w:Code:=K 13 0x1b18 1024 409 [0x21dc949dc55a8535f4]
def n27d1:=F Wd 789 ((U 1024 51 [0x875f4]).take 2)
def n27x1:=(B n27d1)
def n27d2:=F Wd 789 (Y n27w 805 1024 [0x70e23e5])
def n27x2:=(B n27d2)
def n27d3:=F Wd 789 ((U 1024 51 [0x21d6a14d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L:Lo n27R n27T 4:=by
  have f1:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 0) rfl rfl
  have q1:L n27T 1 n27d1:=(f1 n27d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n27d1.length:=by decide +kernel
  have f2:=S n27cfg (nx:=n27x1) q1 e1 rfl
  have q2:L n27T 2 n27d2:=(f2 n27d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = n27d2.length:=by decide +kernel
  have f3:=S n27cfg (nx:=n27x2) q2 e2 rfl
  have q3:L n27T 3 n27d3:=(f3 n27d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact AE n27B q3 (by decide +kernel)
def n28T:=0x606060606060606
def n28R:List Nat:=[0,1,2]
def n28E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n28B:Bp n28T n28R n28E:=by decide +kernel
def n28zi:=(@Index.leaf SliceD [])
def n28Z:List SliceD:=n28zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok:AA n28R n28T n28Z :=
  zNil
def n28C:=(BC [])
def n28X:=cutIx n28zi n28C
def n28t:Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp:TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg:Cf n28R n28T n28E n28t 0 2 6 n28X:=AC n28B n28tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n28w:Code:=K 17 0x1d264 1024 409 [0x21d96c64c56696a14d17725]
def n28d1:=F Wd 789 (Y n28w 805 1024 [0x26e9c])
def n28x1:=(B n28d1)
def n28d2:=F Wd 789 (Y n28w 805 1024 [0x27abf4])
def n28x2:=(B n28d2)
def n28d3:=F Wd 789 ((U 1024 51 [0x21d6a14d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L:Lo n28R n28T 4:=by
  have f1:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 0) rfl rfl
  have q1:L n28T 1 n28d1:=(f1 n28d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n28d1.length:=by decide +kernel
  have f2:=S n28cfg (nx:=n28x1) q1 e1 rfl
  have q2:L n28T 2 n28d2:=(f2 n28d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = n28d2.length:=by decide +kernel
  have f3:=S n28cfg (nx:=n28x2) q2 e2 rfl
  have q3:L n28T 3 n28d3:=(f3 n28d3 (U 4 256 [0x93]) (by decide +kernel))
  exact AE n28B q3 (by decide +kernel)
def n29T:=0x1a001a001a001a
def n29R:List Nat:=[0,1,2,3]
def n29E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n29B:Bp n29T n29R n29E:=by decide +kernel
def n29z0:List SliceD:=[(0x3333,4,[0,2,3],false)]
def n29zi:=(@Index.leaf SliceD n29z0)
def n29Z:List SliceD:=n29zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok:AA n29R n29T n29Z :=
  (show AA n29R n29T n29z0 from zCons (mkMap (m:=0x6402) n28B n28L (by decide +kernel)) (zNil))
def n29C:=(BC (JC 16 1 0x0))
def n29X:=cutIx n29zi n29C
def n29t:Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp:TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg:Cf n29R n29T n29E n29t 1 3 13 n29X:=AC n29B n29tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n29w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n29d4:=F Wd 789 (Y n29w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L:Lo n29R n29T 5:=by
  have f4:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 3) rfl rfl
  have q4:L n29T 4 n29d4:=(f4 n29d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n29B q4 (by decide +kernel)
def n30T:=0x22e022e022e022e
def n30R:List Nat:=[0,1,2,3]
def n30E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n30B:Bp n30T n30R n30E:=by decide +kernel
def n30z0:List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false)]
def n30zi:=(@Index.leaf SliceD n30z0)
def n30Z:List SliceD:=n30zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok:AA n30R n30T n30Z :=
  (show AA n30R n30T n30z0 from zCons (mkMap (m:=0x4271) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x642) n0B n0L (by decide +kernel)) (zNil))))
def n30C:=(BC (JC 32 3 0x4100))
def n30X:=cutIx n30zi n30C
def n30t:Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp:TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg:Cf n30R n30T n30E n30t 3 5 11 n30X:=AC n30B n30tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n30w:Code:=K 25 0x1f0d1b0 1024 409 [0x4a0d14d9d89dc97186a315b893d9a61d]
def n30d2:=F Wd 789 ((U 1024 51 [0x21d2744a]).take 3)
def n30x2:=(B n30d2)
def n30d3:=F Wd 789 (Y n30w 805 1024 [0xb0ab323705ff99af])
def n30x3:=(B n30d3)
def n30d4:=F Wd 789 (Y n30w 805 1024 [0x1d32b20be61dcc2ef])
def n30x4:=(B n30d4)
def n30d5:=F Wd 789 (Y n30w 805 1024 [0x1617])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L:Lo n30R n30T 6:=by
  have f2:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 1) rfl rfl
  have q2:L n30T 2 n30d2:=(f2 n30d2 (U 2 512 []) (by decide +kernel))
  have e2:1 = n30d2.length:=by decide +kernel
  have f3:=S n30cfg (nx:=n30x2) q2 e2 rfl
  have q3:L n30T 3 n30d3:=(f3 n30d3 (U 4 256 [0xf]) (by decide +kernel))
  have e3:4 = n30d3.length:=by decide +kernel
  have f4:=S n30cfg (nx:=n30x3) q3 e3 rfl
  have q4:L n30T 4 n30d4:=(f4 n30d4 (U 16 128 [0x24253975003a0]) (by decide +kernel))
  have e4:4 = n30d4.length:=by decide +kernel
  have f5:=S n30cfg (nx:=n30x4) q4 e4 rfl
  have q5:L n30T 5 n30d5:=(f5 n30d5 (U 16 128 [0x21622392175100000000040000]) (by decide +kernel))
  exact AE n30B q5 (by decide +kernel)
def n31T:=0x256025602560256
def n31R:List Nat:=[0,1,2,3]
def n31E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n31B:Bp n31T n31R n31E:=by decide +kernel
def n31z0:List SliceD:=[(0xff,4,[1,2,0],false)]
def n31zi:=(@Index.leaf SliceD n31z0)
def n31Z:List SliceD:=n31zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok:AA n31R n31T n31Z :=
  (show AA n31R n31T n31z0 from zCons (mkMap (m:=0x426) n27B n27L (by decide +kernel)) (zNil))
def n31C:=(BC (JC 16 1 0x0))
def n31X:=cutIx n31zi n31C
def n31t:Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp:TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg:Cf n31R n31T n31E n31t 1 5 11 n31X:=AC n31B n31tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n31w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n31d4:=F Wd 789 (Y n31w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L:Lo n31R n31T 5:=by
  have f4:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 3) rfl rfl
  have q4:L n31T 4 n31d4:=(f4 n31d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n31B q4 (by decide +kernel)
def n32T:=0x246024602460246
def n32R:List Nat:=[0,1,2,3]
def n32E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n32B:Bp n32T n32R n32E:=by decide +kernel
def n32z0:List SliceD:=[(0xf0f,4,[0,3,1],false)]
def n32zi:=(@Index.leaf SliceD n32z0)
def n32Z:List SliceD:=n32zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok:AA n32R n32T n32Z :=
  (show AA n32R n32T n32z0 from zCons (mkMap (m:=0x4062) n24B n24L (by decide +kernel)) (zNil))
def n32C:=(BC (JC 16 1 0x0))
def n32X:=cutIx n32zi n32C
def n32t:Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp:TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg:Cf n32R n32T n32E n32t 1 4 12 n32X:=AC n32B n32tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n32w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n32d4:=F Wd 789 (Y n32w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L:Lo n32R n32T 5:=by
  have f4:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 3) rfl rfl
  have q4:L n32T 4 n32d4:=(f4 n32d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n32B q4 (by decide +kernel)
def n33T:=0x25a025a025a025a
def n33R:List Nat:=[0,1,2,3]
def n33E:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem n33B:Bp n33T n33R n33E:=by decide +kernel
def n33z0:List SliceD:=[(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false)]
def n33zi:=(@Index.leaf SliceD n33z0)
def n33Z:List SliceD:=n33zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok:AA n33R n33T n33Z :=
  (show AA n33R n33T n33z0 from zCons (mkMap (m:=0x4602) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n28B n28L (by decide +kernel)) (zNil)))
def n33C:=(BC (JC 16 12 0x4694594294198471441614422316a2322110))
def n33X:=cutIx n33zi n33C
def n33t:Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp:TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg:Cf n33R n33T n33E n33t 12 5 11 n33X:=AC n33B n33tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n33w:Code:=K 57 0x1de4c9c9926e4c8 1024 409 [0x1a8ac25b93a49911fb4fd3c4e5123c86c180481102b8771553718c5ce617725c66e2aea76]
def n33h:Code:=K 9 0x194 16 1024 [0x7c4b]
def n33d3:=F Wd 789 (Y n33w 805 1024 [0x12dde4d6d7be8ddf89f0b37e664bf193d451bf23])
def n33x3:=(B n33d3)
def n33d4:=F Wd 789 (Y n33w 805 1024 [0x189208e8775a2abf897e964bf7325fa992fd512fc4c97e2897e864bf03])
def n33x4:=(B n33d4)
def n33d5:=F Wd 789 (Y n33w 805 1024 [0x97e])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L:Lo n33R n33T 6:=by
  have f3:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 2) rfl rfl
  have q3:L n33T 3 n33d3:=(f3 n33d3 (U 8 170 [0x20]) (by decide +kernel))
  have e3:9 = n33d3.length:=by decide +kernel
  have f4:=S n33cfg (nx:=n33x3) q3 e3 rfl
  have q4:L n33T 4 n33d4:=(f4 n33d4 (Y n33h 12 32 [0x2ebeb28cf35d5277d2b7853b5b6bb67835d]) (by decide +kernel))
  have e4:12 = n33d4.length:=by decide +kernel
  have f5:=S n33cfg (nx:=n33x4) q4 e4 rfl
  have q5:L n33T 5 n33d5:=(f5 n33d5 (U 32 102 [0x1edbd0e000000000e739e2cb4e0eac8e700007]) (by decide +kernel))
  exact AE n33B q5 (by decide +kernel)
def n34T:=0x7ae07ae07ae07ae
def n34R:List Nat:=[0,1,2,3]
def n34E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n34B:Bp n34T n34R n34E:=by decide +kernel
def n34z0:List SliceD:=[(0x3333,3,[0,3,2],false),(0xcccc,3,[2,0,3],false),(0xf0f,5,[1,3,0],true)]
def n34zi:=(@Index.leaf SliceD n34z0)
def n34Z:List SliceD:=n34zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok:AA n34R n34T n34Z :=
  (show AA n34R n34T n34z0 from zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6314) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4027) n2B n2L (by decide +kernel)) (zNil))))
def n34C:=(BC (JC 32 3 0x4100))
def n34X:=cutIx n34zi n34C
def n34t:Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[],[1,2,3,5,7,8,9,10],[0,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp:TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg:Cf n34R n34T n34E n34t 3 8 8 n34X:=AC n34B n34tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n34w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n34d5:=F Wd 789 (Y n34w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L:Lo n34R n34T 6:=by
  have f5:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 4) rfl rfl
  have q5:L n34T 5 n34d5:=(f5 n34d5 (U 4 256 [0xaaaaaaaaaaa14]) (by decide +kernel))
  exact AE n34B q5 (by decide +kernel)
def n35T:=0x3ee03ee03ee03ee
def n35R:List Nat:=[0,1,2,3]
def n35E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n35B:Bp n35T n35R n35E:=by decide +kernel
def n35z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n35zi:=(@Index.leaf SliceD n35z0)
def n35Z:List SliceD:=n35zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok:AA n35R n35T n35Z :=
  (show AA n35R n35T n35z0 from zCons (mkMap (m:=0x6420) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zNil)))
def n35C:=(BC (JC 16 2 0x80))
def n35X:=cutIx n35zi n35C
def n35t:Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp:TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg:Cf n35R n35T n35E n35t 2 8 8 n35X:=AC n35B n35tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n35w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n35d4:=F Wd 789 (Y n35w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L:Lo n35R n35T 5:=by
  have f4:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 3) rfl rfl
  have q4:L n35T 4 n35d4:=(f4 n35d4 (U 2 512 [0x3]) (by decide +kernel))
  exact AE n35B q4 (by decide +kernel)
def n36T:=0x3ce03ce03ce03ce
def n36R:List Nat:=[0,1,2,3]
def n36E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n36B:Bp n36T n36R n36E:=by decide +kernel
def n36z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n36zi:=(@Index.leaf SliceD n36z0)
def n36Z:List SliceD:=n36zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok:AA n36R n36T n36Z :=
  (show AA n36R n36T n36z0 from zCons (mkMap (m:=0x6420) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n0B n0L (by decide +kernel)) (zNil)))
def n36C:=(BC (JC 16 2 0x80))
def n36X:=cutIx n36zi n36C
def n36t:Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp:TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg:Cf n36R n36T n36E n36t 2 7 9 n36X:=AC n36B n36tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n36w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n36d4:=F Wd 789 (Y n36w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L:Lo n36R n36T 5:=by
  have f4:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 3) rfl rfl
  have q4:L n36T 4 n36d4:=(f4 n36d4 (U 2 512 [0x1]) (by decide +kernel))
  exact AE n36B q4 (by decide +kernel)
def n37T:=0x7e607e607e607e6
def n37R:List Nat:=[0,1,2,3]
def n37E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem n37B:Bp n37T n37R n37E:=by decide +kernel
def n37z0:List SliceD:=[(0x5555,3,[1,3,2],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xcccc,3,[0,2,3],false),(0xf0f,4,[1,3,0],true),(0xff,4,[0,2,1],true)]
def n37zi:=(@Index.leaf SliceD n37z0)
def n37Z:List SliceD:=n37zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok:AA n37R n37T n37Z :=
  (show AA n37R n37T n37z0 from zCons (mkMap (m:=0x4620) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6413) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4027) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x463) n24B n24L (by decide +kernel)) (zNil)))))))
def n37C:=(BC (JC 64 8 0x22a6845860610200))
def n37X:=cutIx n37zi n37C
def n37t:Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[[],[0]],[1,2,5,6,7,8,9,10],[0,3,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp:TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg:Cf n37R n37T n37E n37t 8 8 8 n37X:=AC n37B n37tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n37w:Code:=K 63 0x73c6991f93191e48 1024 409 [0x9da1da025bc6127c96e2b46ada3a826a2388a0d11d86a12317c5aba9209dc5477174410adf4c654d]
def n37h:Code:=K 13 0x1d24 16 1024 [0x1234680]
def n37d3:=F Wd 789 (Y n37w 805 1024 [0x3e67441590bd23c5c83cbbd6c])
def n37x3:=(B n37d3)
def n37d4:=F Wd 789 (Y n37w 805 1024 [0x1f5a949149ef6f99bff37be642ee9b65ec6abbac8cbb7b23c5d91b92dd9ddd0b8bb2172ec8b17759dbb378c])
def n37x4:=(B n37d4)
def n37d5:=F Wd 789 (Y n37w 805 1024 [0x2548b76f759ddd085d91aaec81976438bb20c])
def n37x5:=(B n37d5)
def n37d6:=F Wd 789 (Y n37w 805 1024 [0x1ec8])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L:Lo n37R n37T 7:=by
  have f3:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 2) rfl rfl
  have q3:L n37T 3 n37d3:=(f3 n37d3 (U 2 512 []) (by decide +kernel))
  have e3:5 = n37d3.length:=by decide +kernel
  have f4:=S n37cfg (nx:=n37x3) q3 e3 rfl
  have q4:L n37T 4 n37d4:=(f4 n37d4 (U 16 128 [0xa49414c810c1014a406b44608]) (by decide +kernel))
  have e4:19 = n37d4.length:=by decide +kernel
  have f5:=S n37cfg (nx:=n37x4) q4 e4 rfl
  have q5:L n37T 5 n37d5:=(f5 n37d5 (Y n37h 8 64 [0x1e6dfcb72ee40ffb26fff2f46fcab9e75ebf18197bbb13acb4a25aed3af9198a2d1c06e311affb23114563976686d400c8906a5e0fecccb48013111fd148b3309,0x6d24d24ecef9c042e7dfdf6d3feffe1]) (by decide +kernel))
  have e5:8 = n37d5.length:=by decide +kernel
  have f6:=S n37cfg (nx:=n37x5) q5 e5 rfl
  have q6:L n37T 6 n37d6:=(f6 n37d6 (U 32 102 [0x311e6342c6246a4321c6225a49298b]) (by decide +kernel))
  exact AE n37B q6 (by decide +kernel)
def n38T:=0x1aa01aa01aa01aa
def n38R:List Nat:=[0,1,2,3]
def n38E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n38B:Bp n38T n38R n38E:=by decide +kernel
def n38z0:List SliceD:=[(0x3333,4,[0,2,3],false)]
def n38zi:=(@Index.leaf SliceD n38z0)
def n38Z:List SliceD:=n38zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok:AA n38R n38T n38Z :=
  (show AA n38R n38T n38z0 from zCons (mkMap (m:=0x6402) n24B n24L (by decide +kernel)) (zNil))
def n38C:=(BC (JC 16 1 0x0))
def n38X:=cutIx n38zi n38C
def n38t:Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp:TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg:Cf n38R n38T n38E n38t 1 5 11 n38X:=AC n38B n38tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n38w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n38d4:=F Wd 789 (Y n38w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L:Lo n38R n38T 5:=by
  have f4:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 3) rfl rfl
  have q4:L n38T 4 n38d4:=(f4 n38d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n38B q4 (by decide +kernel)
def n39T:=0x6000600060006
def n39R:List Nat:=[0,1,2,3]
def n39E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n39B:Bp n39T n39R n39E:=by decide +kernel
def n39z0:List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n39zi:=(@Index.leaf SliceD n39z0)
def n39Z:List SliceD:=n39zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok:AA n39R n39T n39Z :=
  (show AA n39R n39T n39z0 from zCons (mkMap (m:=0x6042) n28B n28L (by decide +kernel)) (zNil))
def n39C:=(BC (JC 16 1 0x0))
def n39X:=cutIx n39zi n39C
def n39t:Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp:TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg:Cf n39R n39T n39E n39t 1 2 14 n39X:=AC n39B n39tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n39w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n39d4:=F Wd 789 (Y n39w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L:Lo n39R n39T 5:=by
  have f4:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 3) rfl rfl
  have q4:L n39T 4 n39d4:=(f4 n39d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n39B q4 (by decide +kernel)
def n40T:=0x8e008e008e008e
def n40R:List Nat:=[0,1,2,3]
def n40E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n40B:Bp n40T n40R n40E:=by decide +kernel
def n40z0:List SliceD:=[(0xff,4,[0,1,2],false)]
def n40zi:=(@Index.leaf SliceD n40z0)
def n40Z:List SliceD:=n40zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok:AA n40R n40T n40Z :=
  (show AA n40R n40T n40z0 from zCons (mkMap (m:=0x642) n12B n12L (by decide +kernel)) (zNil))
def n40C:=(BC (JC 16 1 0x0))
def n40X:=cutIx n40zi n40C
def n40t:Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[],[1,2,3,7],[0,4,5,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp:TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg:Cf n40R n40T n40E n40t 1 4 12 n40X:=AC n40B n40tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n40w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n40d4:=F Wd 789 (Y n40w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L:Lo n40R n40T 5:=by
  have f4:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 3) rfl rfl
  have q4:L n40T 4 n40d4:=(f4 n40d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n40B q4 (by decide +kernel)
def n41T:=0x26e026e026e026e
def n41R:List Nat:=[0,1,2,3]
def n41E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
theorem n41B:Bp n41T n41R n41E:=by decide +kernel
def n41z0:List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n41zi:=(@Index.leaf SliceD n41z0)
def n41Z:List SliceD:=n41zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok:AA n41R n41T n41Z :=
  (show AA n41R n41T n41z0 from zCons (mkMap (m:=0x4271) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x563) n24B n24L (by decide +kernel)) (zNil)))))
def n41C:=(BC (JC 32 11 0x1165132419c22c50628d1428c100))
def n41X:=cutIx n41zi n41C
def n41t:Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp:TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg:Cf n41R n41T n41E n41t 11 6 10 n41X:=AC n41B n41tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n41w:Code:=K 89 0x1df0e2626ec8b9327e4c990 1024 409 [0x2763744449f1710325c61e40af19175396a21d53434b0eada428eb449d905ba6e59363981511424bca528c9f1e85f0a819ac21150d15c5b15]
def n41h:Code:=K 11 0x744 16 1024 [0x176b02]
def n41d2:=F Wd 789 (Y n41w 805 1024 [0x1e324072eb])
def n41x2:=(B n41d2)
def n41d3:=F Wd 789 (Y n41w 805 1024 [0xfe2b87b3063dc30734f02bb7e58d396f8fee43dcb80dc970fac2cb938e5d0326ea7d0b])
def n41x3:=(B n41d3)
def n41d4:=F Wd 789 (Y n41w 805 1024 [0x2159eceafcbb8639bbf02b9cec73727b87f639baf02b9c9d5f3469cd7720af76e057b930a3727b869ce769ce927b934373df439b24f53437742c7374e0e6e1c,0xed67b335ace6b31ae5b567d637ccb6f9626f9a2a9cd224e6e161cdd0439ba60e6e02])
def n41x4:=(B n41d4)
def n41d5:=F Wd 789 (Y n41w 805 1024 [0x2ae6a7350b0eaf9b8639b9d8e6e7c1cdd21ee4c7373d8e6ee87370b])
def n41x5:=(B n41d5)
def n41d6:=F Wd 789 (Y n41w 805 1024 [0x1e6e])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L:Lo n41R n41T 7:=by
  have f2:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 1) rfl rfl
  have q2:L n41T 2 n41d2:=(f2 n41d2 (U 2 512 []) (by decide +kernel))
  have e2:2 = n41d2.length:=by decide +kernel
  have f3:=S n41cfg (nx:=n41x2) q2 e2 rfl
  have q3:L n41T 3 n41d3:=(f3 n41d3 (U 16 128 [0xccbb]) (by decide +kernel))
  have e3:15 = n41d3.length:=by decide +kernel
  have f4:=S n41cfg (nx:=n41x3) q3 e3 rfl
  have q4:L n41T 4 n41d4:=(f4 n41d4 (Y n41h 11 32 [0xffc3b91cdff17c1bfcb97ecc7c3cab77f1ed951fc9b124b956edad5934682685f28e66b86a62d56831b5b6140b58dc]) (by decide +kernel))
  have e4:40 = n41d4.length:=by decide +kernel
  have f5:=S n41cfg (nx:=n41x4) q4 e4 rfl
  have q5:L n41T 5 n41d5:=(f5 n41d5 (Y n41h 11 64 [0x9035d25b4f6a6965aa61b2db9be1ea61b4559b8e6aaa80002202d06f873ff3bea7c8d741bbb55b035b4551494db55e1eee568c4d6eab392a3dab87a12da531bb,0x362e9cb1b5f776ab766716d32b31adafa7e05fc9ff81e71bda8c6dd54d3557e27baf85e01cfc3f3d4cb5fc5ffbcfadf74d7da986acc706f87a98781f9efdeffc,0x155]) (by decide +kernel))
  have e5:11 = n41d5.length:=by decide +kernel
  have f6:=S n41cfg (nx:=n41x5) q5 e5 rfl
  have q6:L n41T 6 n41d6:=(f6 n41d6 (U 32 102 [0x4d11ceca9e021500b01c0e1027203c11]) (by decide +kernel))
  exact AE n41B q6 (by decide +kernel)
def n42T:=0x8ae08ae08ae08ae
def n42R:List Nat:=[0,1,2,3]
def n42E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n42B:Bp n42T n42R n42E:=by decide +kernel
def n42z0:List SliceD:=[(0xcccc,4,[2,3,0],true)]
def n42zi:=(@Index.leaf SliceD n42z0)
def n42Z:List SliceD:=n42zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok:AA n42R n42T n42Z :=
  (show AA n42R n42T n42z0 from zCons (mkMap (m:=0x4216) n12B n12L (by decide +kernel)) (zNil))
def n42C:=(BC (JC 16 1 0x0))
def n42X:=cutIx n42zi n42C
def n42t:Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[],[1,2,3,5,7,11],[0,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp:TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg:Cf n42R n42T n42E n42t 1 6 10 n42X:=AC n42B n42tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n42w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n42d4:=F Wd 789 (Y n42w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L:Lo n42R n42T 5:=by
  have f4:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 3) rfl rfl
  have q4:L n42T 4 n42d4:=(f4 n42d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n42B q4 (by decide +kernel)
def n43T:=0x6ee06ee06ee06ee
def n43R:List Nat:=[0,1,2,3]
def n43E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
theorem n43B:Bp n43T n43R n43E:=by decide +kernel
def n43z0:List SliceD:=[(0xff00,4,[0,1,2],false)]
def n43zi:=(@Index.leaf SliceD n43z0)
def n43Z:List SliceD:=n43zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok:AA n43R n43T n43Z :=
  (show AA n43R n43T n43z0 from zCons (mkMap (m:=0x1642) n28B n28L (by decide +kernel)) (zNil))
def n43C:=(BC (JC 16 1 0x0))
def n43X:=cutIx n43zi n43C
def n43t:Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[],[1,2,3,5,6,7,9,10],[0,4,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp:TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg:Cf n43R n43T n43E n43t 1 8 8 n43X:=AC n43B n43tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n43w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n43d4:=F Wd 789 (Y n43w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L:Lo n43R n43T 5:=by
  have f4:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 3) rfl rfl
  have q4:L n43T 4 n43d4:=(f4 n43d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n43B q4 (by decide +kernel)
def n44T:=0x66e066e066e066e
def n44R:List Nat:=[0,1,2,3]
def n44E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
theorem n44B:Bp n44T n44R n44E:=by decide +kernel
def n44z0:List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xcccc,4,[2,3,0],true),(0xf0f,4,[0,3,1],true),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true),(0xff00,4,[0,1,2],false)]
def n44zi:=(@Index.leaf SliceD n44z0)
def n44Z:List SliceD:=n44zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok:AA n44R n44T n44Z :=
  (show AA n44R n44T n44z0 from zCons (mkMap (m:=0x4271) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x4217) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x5063) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x563) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n28B n28L (by decide +kernel)) (zNil)))))))
def n44C:=(BC (JC 64 6 0xa20610200))
def n44X:=cutIx n44zi n44C
def n44t:Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[[]],[1,2,3,5,6,9,10],[0,4,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp:TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg:Cf n44R n44T n44E n44t 6 7 9 n44X:=AC n44B n44tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n44w:Code:=K 11 0x724 1024 409 [0x6a14dc95279da1d]
def n44d5:=F Wd 789 (Y n44w 805 1024 [0x31d9])
def n44x5:=(B n44d5)
def n44d6:=F Wd 789 (Y n44w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L:Lo n44R n44T 7:=by
  have f5:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 4) rfl rfl
  have q5:L n44T 5 n44d5:=(f5 n44d5 (U 8 170 [0x20096c4da009]) (by decide +kernel))
  have e5:1 = n44d5.length:=by decide +kernel
  have f6:=S n44cfg (nx:=n44x5) q5 e5 rfl
  have q6:L n44T 6 n44d6:=(f6 n44d6 (U 8 170 [0x75a34c2ca1440c2046]) (by decide +kernel))
  exact AE n44B q6 (by decide +kernel)
def n45T:=0x7f007f007f007f0
def n45R:List Nat:=[0,1,2,3]
def n45E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n45B:Bp n45T n45R n45E:=by decide +kernel
def n45z0:List SliceD:=[(0xaaaa,4,[2,1,3],false)]
def n45zi:=(@Index.leaf SliceD n45z0)
def n45Z:List SliceD:=n45zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok:AA n45R n45T n45Z :=
  (show AA n45R n45T n45z0 from zCons (mkMap (m:=0x6241) n24B n24L (by decide +kernel)) (zNil))
def n45C:=(BC (JC 16 1 0x0))
def n45X:=cutIx n45zi n45C
def n45t:Tabs:=((Index.flatten n45C).map (mkCut true n45Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp:TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg:Cf n45R n45T n45E n45t 1 7 9 n45X:=AC n45B n45tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n45w:Code:=K 9 0x1c4 1024 409 [0x1a8537259da1d]
def n45d4:=F Wd 789 (Y n45w 805 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45L:Lo n45R n45T 5:=by
  have f4:=S n45cfg (nx:=B []) (nl:=0) (Z n45T 3) rfl rfl
  have q4:L n45T 4 n45d4:=(f4 n45d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n45B q4 (by decide +kernel)
def n46T:=0x1ea01ea01ea01ea
def n46R:List Nat:=[0,1,2,3]
def n46E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n46B:Bp n46T n46R n46E:=by decide +kernel
def n46z0:List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
def n46zi:=(@Index.leaf SliceD n46z0)
def n46Z:List SliceD:=n46zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46Z_ok:AA n46R n46T n46Z :=
  (show AA n46R n46T n46z0 from zCons (mkMap (m:=0x6420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n24B n24L (by decide +kernel)) (zNil))))
def n46C:=(BC (JC 32 11 0x23c608896144523a50ce822470a0848420))
def n46X:=cutIx n46zi n46C
def n46t:Tabs:=((Index.flatten n46C).map (mkCut true n46Z),[],[[],[1]],[1,3,5,6,7,8],[0,2,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46tp:TabsP true n46R n46T n46t :=
  mkTabsP (cutsGood n46Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46cfg:Cf n46R n46T n46E n46t 11 6 10 n46X:=AC n46B n46tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n46w:Code:=K 45 0x1ec627c99388 1024 409 [0x14d1b325c62e2b4715875a8c66ec9aa5e94dcc66c7a1544ac5f169a676]
def n46h:Code:=K 9 0x198 16 1024 [0x594b]
def n46d3:=F Wd 789 (Y n46w 805 1024 [0x159b48ba9])
def n46x3:=(B n46d3)
def n46d4:=F Wd 789 (Y n46w 805 1024 [0x3b04a783875515632d966f35fc1ca7c63d87f7329fe8ca7da])
def n46x4:=(B n46d4)
def n46d5:=F Wd 789 (Y n46w 805 1024 [0xac382a7cca7f7])
def n46x5:=(B n46d5)
def n46d6:=F Wd 789 (Y n46w 805 1024 [0x129f])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46L:Lo n46R n46T 7:=by
  have f3:=S n46cfg (nx:=B []) (nl:=0) (Z n46T 2) rfl rfl
  have q3:L n46T 3 n46d3:=(f3 n46d3 (U 16 128 [0x95]) (by decide +kernel))
  have e3:2 = n46d3.length:=by decide +kernel
  have f4:=S n46cfg (nx:=n46x3) q3 e3 rfl
  have q4:L n46T 4 n46d4:=(f4 n46d4 (U 16 128 [0x55595950b559e94444555]) (by decide +kernel))
  have e4:11 = n46d4.length:=by decide +kernel
  have f5:=S n46cfg (nx:=n46x4) q4 e4 rfl
  have q5:L n46T 5 n46d5:=(f5 n46d5 (Y n46h 11 64 [0xa9e201c650ce1981605580ffff302c504cca8ac06d957ffff634cbffb6344c121ff]) (by decide +kernel))
  have e5:3 = n46d5.length:=by decide +kernel
  have f6:=S n46cfg (nx:=n46x5) q5 e5 rfl
  have q6:L n46T 6 n46d6:=(f6 n46d6 (Y n46h 11 32 [0x159a0670b472c1fffffffd]) (by decide +kernel))
  exact AE n46B q6 (by decide +kernel)
def n47T:=0x27e027e027e027e
def n47R:List Nat:=[0,1,2,3]
def n47E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n47B:Bp n47T n47R n47E:=by decide +kernel
def n47z0:List SliceD:=[(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xff,5,[1,2,0],true)]
def n47zi:=(@Index.leaf SliceD n47z0)
def n47Z:List SliceD:=n47zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47Z_ok:AA n47R n47T n47Z :=
  (show AA n47R n47T n47z0 from zCons (mkMap (m:=0x4271) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x427) n2B n2L (by decide +kernel)) (zNil)))))
def n47C:=(BC (JC 32 11 0x3511e88087441922ca0651f2439c4100))
def n47X:=cutIx n47zi n47C
def n47t:Tabs:=((Index.flatten n47C).map (mkCut true n47Z),[],[[],[1]],[1,2,3,4,5,6,9],[0,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47tp:TabsP true n47R n47T n47t :=
  mkTabsP (cutsGood n47Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47cfg:Cf n47R n47T n47E n47t 11 7 9 n47X:=AC n47B n47tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n47w:Code:=K 49 0x1d89bc9939254 1024 409 [0x27649c5d9a54d875a8c67179f9e47113e4bd25328a51905428f25c57166044a]
def n47h:Code:=K 11 0x784 16 1024 [0x270b31]
def n47d2:=F Wd 789 (Y n47w 805 1024 [0x1e62a6d60])
def n47x2:=(B n47d2)
def n47d3:=F Wd 789 (Y n47w 805 1024 [0x368eb39de539d8a73dae1c2c1bb8d560])
def n47x3:=(B n47d3)
def n47d4:=F Wd 789 (Y n47w 805 1024 [0xf269d73ab473859ceaaa73a39d654e66ee73ac539eb1cedc7d592e73a9287e8ea0])
def n47x4:=(B n47d4)
def n47d5:=F Wd 789 (Y n47w 805 1024 [0x1e67473a1673aee73ad29ceab])
def n47x5:=(B n47d5)
def n47d6:=F Wd 789 (Y n47w 805 1024 [0x1e75])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47L:Lo n47R n47T 7:=by
  have f2:=S n47cfg (nx:=B []) (nl:=0) (Z n47T 1) rfl rfl
  have q2:L n47T 2 n47d2:=(f2 n47d2 (U 2 512 []) (by decide +kernel))
  have e2:2 = n47d2.length:=by decide +kernel
  have f3:=S n47cfg (nx:=n47x2) q2 e2 rfl
  have q3:L n47T 3 n47d3:=(f3 n47d3 (U 16 128 [0xcbbb]) (by decide +kernel))
  have e3:7 = n47d3.length:=by decide +kernel
  have f4:=S n47cfg (nx:=n47x3) q3 e3 rfl
  have q4:L n47T 4 n47d4:=(f4 n47d4 (U 32 102 [0x134e73c02f09ce2131c17adc10b8401c5a35ce4c]) (by decide +kernel))
  have e4:14 = n47d4.length:=by decide +kernel
  have f5:=S n47cfg (nx:=n47x4) q4 e4 rfl
  have q5:L n47T 5 n47d5:=(f5 n47d5 (Y n47h 11 64 [0x18b631aaa0afff167c66ad550605e527fd67c777ff01a2b28493d60dd4793236c77f01c4777a0226146d851ca0cdb7ecf6a9b0d574ff]) (by decide +kernel))
  have e5:5 = n47d5.length:=by decide +kernel
  have f6:=S n47cfg (nx:=n47x5) q5 e5 rfl
  have q6:L n47T 6 n47d6:=(f6 n47d6 (U 32 102 [0x18c6318c638b1ee18c6302c120400d]) (by decide +kernel))
  exact AE n47B q6 (by decide +kernel)
def n48T:=0x67e067e067e067e
def n48R:List Nat:=[0,1,2,3]
def n48E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem n48B:Bp n48T n48R n48E:=by decide +kernel
def n48z0:List SliceD:=[(0x5555,3,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xcccc,4,[2,3,0],true),(0xf0f,4,[0,3,1],true),(0xff,5,[1,2,0],true),(0xff00,4,[0,1,2],false)]
def n48zi:=(@Index.leaf SliceD n48z0)
def n48Z:List SliceD:=n48zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48Z_ok:AA n48R n48T n48Z :=
  (show AA n48R n48T n48z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4271) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4217) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x5063) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x427) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n28B n28L (by decide +kernel)) (zNil))))))))
def n48C:=(IC 15 (BC (JC 64 15 0x112943a50502a45a5950ea47a5029a082122860610200)) (BC (JC 64 10 0x41c517142c7021a50106a23a5a88ea6a22a9069)))
def n48X:=cutIx n48zi n48C
def n48t:Tabs:=((Index.flatten n48C).map (mkCut true n48Z),[],[[],[0]],[1,2,3,4,5,6,9,10],[0,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48tp:TabsP true n48R n48T n48t :=
  mkTabsP (cutsGood n48Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48cfg:Cf n48R n48T n48E n48t 25 8 8 n48X:=AC n48B n48tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n48w:Code:=K 129 0x1d7925a2d35926fc993931c993c931558 1024 409 [0x276536ad4e52246f1ac671811e4a91aba87527c5ee27d0a5916408e5ee9a6486a1966397a5a53b4d12e470de330a62886116e2b7a1935194450d3e4f52f468a31dc48274641744496f15c5b251a82babed1]
def n48h:Code:=K 21 0x1c9aa8 32 819 [0xeb9200e25be61]
def n48d2:=F Wd 789 (Y n48w 805 1024 [0xfb382660c3])
def n48x2:=(B n48d2)
def n48d3:=F Wd 789 (Y n48w 805 1024 [0x343bae7c8d8f7aa3d5d667b8d9cf3f7ca13e9e0e63e4ce09ee5352e39c39f3022])
def n48x3:=(B n48d3)
def n48d4:=F Wd 789 (Y n48w 805 1024 [0x41fb9ca7bacb53d7d5d29e1d71f5d1b284fd71ee609eebcd4e91ba3ddfa8f735471ad71e1b98f776a3dc92c521bae2eb246501bae2ebce1ce0eb8f71cc7d7022,0x1f71d553857154f0dbca9c2b92a70ae8a9eebdd4e35adce032681ee0a9eeb9d4f08560927e7e3e0dc733dd7673dd91d4f71c99cf73e53dd6da9eebad4f5aae8c,0x24f069f2b423f2ac23f29423f26423e0c6090e3f11b4fa11a7dead1eebd47b8f5738569])
def n48x4:=(B n48d4)
def n48d5:=F Wd 789 (Y n48w 805 1024 [0x301fba09a6029d010a7c9f86c7eb890d4fb98485c7bb31ee34611eeb258a7bac5c84bacca7b8eb8f75e63dd74914e15d1e1ba9f73030b8f75d18f75928f762c0,0x6d24fb8eb9eebaa9eeb2a9eebca9eeb50a13dd6953dd715007badce7ba3dd6153dc63c369269f9d3e4f8375e67baf26701fbae8cf75b9427dd74a7baeca7bae0,0x3eba70826980e4fc2147c18fc7108fc510])
def n48x5:=(B n48d5)
def n48d6:=F Wd 789 (Y n48w 805 1024 [0x924c1f8f8569f71d73dd6e73dd799eeba33dd74a7baf14f75a29eebc0])
def n48x6:=(B n48d6)
def n48d7:=F Wd 789 (Y n48w 805 1024 [0x3eeb])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48L:Lo n48R n48T 8:=by
  have f2:=S n48cfg (nx:=B []) (nl:=0) (Z n48T 1) rfl rfl
  have q2:L n48T 2 n48d2:=(f2 n48d2 (U 2 512 []) (by decide +kernel))
  have e2:2 = n48d2.length:=by decide +kernel
  have f3:=S n48cfg (nx:=n48x2) q2 e2 rfl
  have q3:L n48T 3 n48d3:=(f3 n48d3 (U 32 102 [0xd6b39]) (by decide +kernel))
  have e3:12 = n48d3.length:=by decide +kernel
  have f4:=S n48cfg (nx:=n48x3) q3 e3 rfl
  have q4:L n48T 4 n48d4:=(f4 n48d4 (Y n48h 25 64 [0xe7555a81d38a8ce66130bd60bb3f5ab137476e828e58699fadd8efe3cc1eb54cd7ab95da0dd86e0fc2730ae9ab4cd8a8cd]) (by decide +kernel))
  have e4:56 = n48d4.length:=by decide +kernel
  have f5:=S n48cfg (nx:=n48x4) q4 e4 rfl
  have q5:L n48T 5 n48d5:=(f5 n48d5 (Y n48h 25 256 [0x8fd20000db6db600e86691aa8f418d57446ecbe333aba9965fd96de14c2760196f35ba84bfb6f05d6cbcb3b5d82fbfe30be995bbe526bf592f36005b6495b276,0x16ebffff00d8964b59356c0c32a99a06ffb1ab6c004d4de097f8956b4622a7f9def3696d8db720a455b3b1036ffe3fecd9301f843482e25cff53724bb296d88f5,0x4d6b7a9950a6f6b697c1c0a6f1c97707e3968f2e636a769633bb1f8974aa97da1cf284e2ea74b53788797f8933f56fb6554ae836d84bf90186694dfc3f28bca,0x1c7f65a9bc7e486d9a6ffa9b35e493ffe4924c2c7771277ff930b1e5c49dfff4de21bfe1310d538b1000514001637b8cee36b832a7f291ffe454e6b7db293f9c5,0x8c48a534f7ba21d38a4b7912e43adba35465fe6d76f6f215fdb6ce4fbbffff712e541adb3dd2cdba393ae97f4db67325cdba24997f9bc817fa6f192e9ffffe16,0x49fff249000000194e888946d36ba63a442aaf621fa08fd2ef78a440a4e6d363b5d52551baa176e794a4736d4dd557fffff98db7edb612db2df9792dd75a51b6,0x49]) (by decide +kernel))
  have e5:51 = n48d5.length:=by decide +kernel
  have f6:=S n48cfg (nx:=n48x5) q5 e5 rfl
  have q6:L n48T 6 n48d6:=(f6 n48d6 (Y n48h 25 128 [0x5abb580e353dfba8a8ee2732db6dbaaaa2496eaaa8926953f50d415925be75b7db702b6c6db7554db6cdd354ed3958155419b8f5318cdb2db8b5b7d2bfbb6e9b,0x4dd6761124fffd7fd924ffff795ddffffd4fff88fd6362ffff62fff98c6373fffd7fdffcffe35ffffdb5fe8adb5536acb4525534866e5d4c40094b4c26baa9e,0xffff757812628a7d7b62249318924818d45e64924e5a7ee49554ea415c5af2f2f66c9cdf23184d76ca60fdd5e154f36f6b16951dd1eb5a701ff249fff3c924c2,0x5b6df6db7d6b6db676fdf978506db6c05d400001156015445119548aa9150b26c5c00e54372c8a43d4000002001b29090d89610302bfebeffcffffffffc00000,0xbaaaa6db6cbedb6fb575554705fb48db6e1d7555456d954e4ac6c4ae2b630a001]) (by decide +kernel))
  have e6:11 = n48d6.length:=by decide +kernel
  have f7:=S n48cfg (nx:=n48x6) q6 e6 rfl
  have q7:L n48T 7 n48d7:=(f7 n48d7 (U 64 85 [0x1da8c71e4b47766b2a1d9887a1b85f9dc81e]) (by decide +kernel))
  exact AE n48B q7 (by decide +kernel)
def n49T:=0x5fdc11550fcc0044
def n49R:List Nat:=[0,1,2,3,4,5]
def n49E:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,24,28),(3,2,10),(4,3,19),(5,0,32)]
theorem n49B:Bp n49T n49R n49E:=by decide +kernel
def n49z0:List SliceD:=[(0x5555555555555555,8,[4,2,5,1,3],true),(0xaaaaaaaa,4,[1,3,2,4],false),(0x3333333333333333,5,[3,0,2,4,5],false),(0xcccccccccccccccc,6,[3,0,5,2,4],true),(0xf0f0f0f0f0f0f0f,8,[0,5,3,1,4],true),(0xf0f0f0f0f0f0f0f0,7,[1,5,4,3,0],false),(0xff00ff00ff00ff,6,[0,4,2,5,1],false),(0xff00ff00ff00ff00,5,[5,2,1,0,4],false)]
def n49z1:List SliceD:=[(0xf0f00000f0f,4,[5,1,3,0],false),(0xffff0000ffff0000,6,[0,5,3,2,1],true),(0xffffffff,6,[2,0,3,4,1],false),(0xffffffff00000000,9,[1,3,2,4,0],false),(0x1111111111111111,4,[3,2,4,5],true),(0x505050505050505,6,[5,3,1,4],true),(0x5050505050505050,4,[3,1,4,5],true),(0x5500550055005500,4,[4,2,1,5],true)]
def n49z2:List SliceD:=[(0x50500000505,3,[5,1,3],false),(0x5555000055550000,5,[2,3,5,1],true),(0xaaaa0000,3,[1,3,2],false),(0x5555555500000000,6,[1,3,2,4],true),(0x303030303030303,4,[5,4,0,3],false),(0xc0c0c0c0c0c0c0c0,5,[0,4,5,3],false),(0x3333000033330000,4,[5,2,0,3],false),(0xcccccccc,4,[4,0,2,3],false)]
def n49z3:List SliceD:=[(0x3333333300000000,4,[3,2,4,0],false),(0xcccccccc00000000,5,[0,3,2,4],true),(0xf000f000f000f,4,[0,4,5,1],false),(0xf000f000f000f0,4,[1,5,4,0],false),(0xf0f00000f0f0,4,[5,1,3,0],false),(0xf0f0f0f,4,[1,3,0,4],false),(0xf0f0f0f00000000,6,[0,1,3,4],true),(0xf0f0f0f000000000,6,[3,4,1,0],false)]
def n49z4:List SliceD:=[(0xff00ff00000000,4,[1,4,2,0],true),(0xff00ff0000000000,4,[4,1,2,0],false),(0x55550000,3,[1,3,2],false),(0xffff000000000000,5,[2,3,0,1],true),(0x101010101010101,3,[5,4,3],false),(0x1111000011110000,3,[3,2,5],true),(0x505000005050,3,[5,1,3],false),(0x505050500000000,5,[1,3,4],true)]
def n49z5:List SliceD:=[(0xaaaa000000000000,3,[1,3,2],false),(0x303030300000000,3,[0,4,3],true),(0xc0c0c0c000000000,4,[0,3,4],true),(0x3333000000000000,3,[3,2,0],false),(0xf000f00000000,3,[0,4,1],true),(0x4141414141414141,8,[4,5,2,3],true),(0x4411441144114411,6,[3,2,4,5],false),(0x8421842184218421,5,[4,5,3,2],false)]
def n49z6:List SliceD:=[(0x2211221122112211,5,[3,2,4,5],false),(0x8811881188118811,5,[3,2,4,5],false),(0x8822441188224411,5,[3,4,5,2],false),(0x8282828241414141,6,[2,5,3,4],false),(0x5005500550055005,6,[3,4,5,1],false),(0x909090909090909,5,[5,1,3,4],true),(0x9090909009090909,6,[5,3,4,1],false),(0xa050a050a050a05,5,[5,3,1,4],true)]
def n49z7:List SliceD:=[(0xa0a05050a0a0505,6,[5,3,1,4],true),(0xa0a050500a0a0505,7,[4,5,1,3],true),(0xc00cc00cc00cc00c,5,[0,4,5,3],false),(0xc0c00c0cc0c00c0c,5,[0,4,5,3],false),(0xc030c030c030c03,5,[4,0,5,3],false),(0xc003c003c003c003,5,[3,4,0,5],false),(0xc0c0c0c030303030,5,[0,4,3,5],false),(0x5500005555000055,4,[1,4,2,5],true)]
def n49z8:List SliceD:=[(0x99009900990099,5,[2,1,5,4],false),(0xa500a50000a500a5,7,[1,5,4,2],false),(0xcc0000cccc0000cc,4,[2,4,5,0],true),(0xcc00cc0000cc00cc,5,[0,5,2,4],true),(0xc300c300c300c300,5,[4,5,0,2],false),(0xc30000c3c30000c3,5,[2,4,5,0],true),(0xc300c30000c300c3,7,[2,5,0,4],false),(0xf000f00000f000f,5,[1,5,0,4],false)]
def n49z9:List SliceD:=[(0xf000f00000f000f0,7,[1,5,4,0],false),(0xf0000f0000f0000f,7,[1,5,4,0],false),(0xf000f0000f000f00,4,[0,5,1,4],false),(0xf000f000000f000f,7,[1,5,4,0],false),(0x9999000099990000,6,[5,3,1,2],true),(0xaa550000aa550000,5,[5,3,1,2],true),(0xcccc00000000cccc,5,[0,3,2,5],true),(0xc3c30000c3c30000,5,[0,5,2,3],true)]
def n49z10:List SliceD:=[(0xcc330000cc330000,4,[5,2,0,3],false),(0xf0f000000000f0f0,5,[5,1,3,0],false),(0xf00f0000f00f0000,4,[5,3,0,1],false),(0xf00f00000000f00f,6,[1,3,0,5],false),(0xf0f0000000000f0f,5,[5,1,3,0],false),(0xff0000000000ff,5,[0,5,2,1],false),(0x9999999900000000,7,[4,2,3,1],true),(0xa5a5a5a5,6,[1,3,2,4],false)]
def n49z11:List SliceD:=[(0xaaaa555500000000,6,[2,1,4,3],true),(0xc3c3c3c3,6,[2,0,3,4],false),(0xc3c3c3c300000000,8,[2,3,4,0],false),(0xcc33cc3300000000,6,[3,2,4,0],false),(0xf00ff00f00000000,7,[1,3,4,0],false),(0xf0f00f0f00000000,6,[3,4,1,0],false),(0xff0000ff,4,[1,4,0,2],false)]
def n49zi:=(@Index.branch SliceD 48 (@Index.branch SliceD 24 (@Index.branch SliceD 8 (@Index.leaf SliceD n49z0) (@Index.branch SliceD 8 (@Index.leaf SliceD n49z1) (@Index.leaf SliceD n49z2))) (@Index.branch SliceD 8 (@Index.leaf SliceD n49z3) (@Index.branch SliceD 8 (@Index.leaf SliceD n49z4) (@Index.leaf SliceD n49z5)))) (@Index.branch SliceD 24 (@Index.branch SliceD 8 (@Index.leaf SliceD n49z6) (@Index.branch SliceD 8 (@Index.leaf SliceD n49z7) (@Index.leaf SliceD n49z8))) (@Index.branch SliceD 8 (@Index.leaf SliceD n49z9) (@Index.branch SliceD 8 (@Index.leaf SliceD n49z10) (@Index.leaf SliceD n49z11)))))
def n49Z:List SliceD:=n49zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49Z_ok:AA n49R n49T n49Z :=
  (zAppend (zAppend (zAppend (show AA n49R n49T n49z0 from zCons (mkMap (m:=0x63b480) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x94621) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0xb92604) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x6a2914) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x5a6082) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x47812a) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x9407b3) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x2b1568) n20B n20L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n49R n49T n49z1 from zCons (mkMap (m:=0x206048) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x5179a2) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x973b4) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x19462a) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x873400) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x384060) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x862150) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x831470) n8B n8L (by decide +kernel)) (zNil))))))))) (show AA n49R n49T n49z2 from zCons (mkMap (m:=0x206040) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x615280) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x14621) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x184620) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x249006) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x748113) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x219506) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x28615) n8B n8L (by decide +kernel)) (zNil))))))))))) (zAppend (show AA n49R n49T n49z3 from zCons (mkMap (m:=0x172408) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x184712) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x740093) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x470128) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x206148) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x94026) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x186042) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x143178) n17B n17L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n49R n49T n49z4 from zCons (mkMap (m:=0x150639) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x121658) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x14620) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x115287) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x247000) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x613400) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x206140) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x164020) n2B n2L (by decide +kernel)) (zNil))))))))) (show AA n49R n49T n49z5 from zCons (mkMap (m:=0x114621) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x146002) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x164112) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x112406) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x140062) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x439660) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x972420) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x527878) n29B n29L (by decide +kernel)) (zNil)))))))))))) (zAppend (zAppend (show AA n49R n49T n49z6 from zCons (mkMap (m:=0x972402) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x972422) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x743834) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x496224) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x743390) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x386044) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x274288) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x384064) n36B n36L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n49R n49T n49z7 from zCons (mkMap (m:=0x384068) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x439463) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x748813) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x748413) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x729094) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x943336) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x946193) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x844730) n10B n10L (by decide +kernel)) (zNil))))))))) (show AA n49R n49T n49z8 from zCons (mkMap (m:=0x790244) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x474828) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x655219) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x484712) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x421886) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x655229) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x494226) n44B n44L (by decide +kernel)) (zCons (mkMap (m:=0x494026) n43B n43L (by decide +kernel)) (zNil))))))))))) (zAppend (show AA n49R n49T n49z9 from zCons (mkMap (m:=0x474128) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x474728) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x591563) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x474428) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x314966) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x314964) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x884712) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x418773) n45B n45L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n49R n49T n49z10 from zCons (mkMap (m:=0x219596) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x226148) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x215596) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x994426) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x226248) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x440793) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x136499) n46B n46L (by decide +kernel)) (zCons (mkMap (m:=0x94626) n30B n30L (by decide +kernel)) (zNil))))))))) (show AA n49R n49T n49z11 from zCons (mkMap (m:=0x179247) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x96224) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x174228) n48B n48L (by decide +kernel)) (zCons (mkMap (m:=0x172428) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x174428) n47B n47L (by decide +kernel)) (zCons (mkMap (m:=0x143478) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x44826) n5B n5L (by decide +kernel)) (zNil))))))))))))
def n49C:=(IC 404 (IC 201 (IC 92 (IC 44 (IC 16 (BC (JC 16 16 0x80222ad822aa22222b2603b2222b2602ae802602226218c16012218d10801821)) (IC 15 (BC (JC 32 15 0x35c3ca1dae50f16b8c10451a222ae801d559110eb488445002226015955110e3488562442)) (BC (JC 32 13 0x859a542d5147e91734b17a62cb0650331198fcc6651f38)))) (IC 16 (BC (JC 64 16 0x8f85aa1ad888aa63a2a68e89a61ab8d89a218886321823a1ae888a2e18985ae1)) (IC 16 (BC (JC 64 16 0x69a68e8da22e28b688a1a1698e8aa63e2a66b8a9a0628d6b8a0618b6b8a361b16b8aa6322886b8a2a1)) (BC (JC 64 16 0x81a68e8dae1a26b8189ae362aa8c89aecd9a389698acda62818a8a05a22866b89ae2e2b16889ae222816b8aa2362))))) (IC 45 (IC 16 (BC (JC 64 16 0xb16a89aa262a1688aaa062816a8a05a62896a89a6262698a8a39a628d698a19a2268818ab62e2868e8a063a2)) (IC 13 (BC (JC 64 13 0x102962a61a9a2b62a2af8989a63628d868a3606289868a26062a9818aba062)) (BC (JC 64 16 0x8986a9890aa8aa60a989a6990aaa268aa361aa6ba63a968a5a6942a5aa98da5829)))) (IC 32 (IC 16 (BC (JC 64 16 0x868262ae1a36a8642aa3e98f86aa998aa43a58e98662a9821aa62a642ae1aae36ba88daaae36a61a61a0aa)) (BC (JC 64 16 0x6286aa85a2a4162aa1a3ea4286aa1902a8240a90694086aa3298286aa0698262a9098aa6142aabd06a))) (IC 16 (BC (JC 64 16 0x8162aa169aa8caab50eaab61aa19890abd3a562ae1982a4240aa1a26a4082aab106a88a609021aba861a9818aa)) (BC (JC 64 16 0xae43a9010aa8b86a98a0aa628682aeb206aa688aa950aa864082ad021a0ab8ba699890aba28caa021aaaa63aabe06a)))))) (IC 91 (IC 43 (IC 15 (BC (JC 64 15 0x23b163c70a963aa958aa6240a98982a8542aa1502aad83aa1ab62ebab81aaa206a8140aa0e9)) (IC 15 (BC (JC 128 15 0x1164729824d711ca238b9558472a248e532496393172626491c9910189cb8)) (BC (JC 128 13 0x315922b34ac16a9d86d3035daa267b542c96a8992d21d18ba3419e491c4ca)))) (IC 16 (BC (JC 128 16 0x6bb2c765ac8ad5230da65b2d6cf699acb25920b2c8456885a2d53305a21b2cf6582cc2d9)) (IC 16 (BC (JC 128 16 0x2067b540cb6a06cb0d9a167b4c2456a36cc35923b244c56a899ad35d1325b6ba560b762b086d4759)) (BC (JC 128 16 0xae20b4c8d169ad8ad3591315bae22b50ac96ac592d40915a6867b4d166b88ed33915aa562b4c8d769a08ad10b15a))))) (IC 48 (IC 16 (BC (JC 128 16 0x866bb4c8cf69ae9982db1115aa563b4ce416889aed1130da85a264b7410b6a998ad35b05a6221b4d0c7688992d1035da)) (IC 16 (BC (JC 128 16 0x68a264b70ac1699592d31b45a626bb58cc0d76da08ed11b45a2268b4c4d6456c868992d90b25a2068b442416a39aed58b3da)) (BC (JC 128 16 0xa781b549036a868992db5b25a2267b4d6416889ad8adc7115aa78db5590b6a1482d5891da8167b502c96b2a8992dd150b25b)))) (IC 32 (IC 16 (BC (JC 128 16 0x2166b4c84169a082d56105a6b8eb51a4369ae1ad35d642db6b85b562cd688acd86dd9b0dab321b4ced76a3882d5246da)) (BC (JC 128 16 0x6768b4c8c16b1581aede8b035dbb160b446cf6ac482d10c75a8660b4430d6a15aed42b035dba385b4cecd69a28592dd331da))) (IC 16 (BC (JC 128 16 0x8d23b51b58436e1981aedb5b0435b8622b50acf6a861592dc2d0b25b8563b4d70ac16e148ed4342da81a264b702ce456e05908add8d1325b)) (BC (JC 128 16 0xa2b164b74362c96d91ad9ede13235db6ba164b6c6cf698d92d58b1da6067b4cec1698192d3035b3db64606bb6ca4769a2b086d9010da))))))) (IC 196 (IC 93 (IC 48 (IC 16 (BC (JC 128 16 0x6ad2c5a51b4b46965d289a5174b36947d2c9a59f4e847c383468992db3d1325b)) (IC 16 (BC (JC 128 16 0x60d245a4834a0698e47d4c3a50b4c2b46a8469d512c9aa1da7541356a8247d4d3a62993535e9)) (BC (JC 256 16 0x428965898880787089626a64626a82676a86686a42476a45426a66626a62666a8d476a8f426a)))) (IC 13 (BC (JC 256 13 0x45992399639920992299609921996499689967996b999890)) (IC 16 (BC (JC 256 16 0x85609a69998b659a816b9a856b9a84619a87619a46996b629a81649a629961996699606b9a82649a6599)) (BC (JC 256 16 0x89629a67669a8d229a8c459a86609a8b619a41998e229a8e239a646b9a21209a80659a6b669aa7816b9b89669a6b609a))))) (IC 44 (IC 15 (BC (JC 256 15 0x42a1a063629a666b9a8a229a89229a83659a6b82649b6b649a6b86609b8e459a626b9a8a669a88659a8a629a)) (IC 13 (BC (JC 256 13 0x47c1c0b842b1b046a98146aa6ba9816baa68a944a943a9a8)) (BC (JC 256 16 0x44f164f168f169f16bf146f1f08668f2e8e0d8d044c96bc968c9c8)))) (IC 28 (IC 13 (BC (JC 256 13 0x8769f2816bf28469f267f18865f247f18b65f245f161f18568f265f166f16af1)) (BC (JC 512 15 0x4421100227cb03e58df2ccf9627c90be595f240f98a207d30be48df2f8))) (IC 16 (BC (JC 512 16 0xa45011a728b3962449d11ce506724139229c90ce6713094481963318)) (BC (JC 512 15 0x20215a9aad314c16a63b4b45a506d2c3696bb4b4da6d0816942b4d82b150)))))) (IC 106 (IC 46 (IC 16 (BC (JC 512 16 0x8e8642b5a1b4da90982d4851c816b8960b547205aa258ad4d2836a4240b543215a9a50ed4851e836b416ab546a05aa3d06d514c76a)) (IC 15 (BC (JC 512 15 0x315e6f102897263b8a023dc912e2877147b8a05c6e086856a8e42b52121da90582d50b0c856b)) (BC (JC 512 15 0x10e860d974447a1d0412366b319066c8b1e2710c68f824763c123e058f0380)))) (IC 32 (IC 16 (BC (JC 512 16 0xe423705998b84c4cdc266e0b170781b8d8316c750c3a164d0b06859f42c7a1)) (BC (JC 1024 16 0x86210668258e01458051e01801f87c1e84378485e147785e0761d0))) (IC 14 (BC (JC 1024 14 0x4790512418642909024122429099a419008a418e11a318c2284688620)) (BC (JC 1024 14 0x409651e5996250921088a42664090a09124220905019a4242904899a4286609088a190a43))))) (IC 46 (IC 16 (BC (JC 1024 16 0x69985050a6242459891a6141986390a628c4298982614742989091e626b985150a624798516614298660)) (IC 16 (BC (JC 1024 16 0xa82986722a6a9046a268842a06808a239e88e799e270609a48a699a1a261)) (BC (JC 1024 14 0x62ac5808ab260ac586b16aac516b142ac502b122ac5aeb169ac6b044aa6a8)))) (IC 31 (IC 15 (BC (JC 1024 15 0x106c9b21aec143b06c046ae486b9ae11eb18d47ac882b18960aca01a6b28d40ac88982b2)) (BC (JC 1024 16 0x69b459ad143b46190ed262b450ad122b461502d28246b4ad065b4512d120b451ed18244b4902d1))) (IC 16 (BC (JC 1024 16 0x47b86e045b848ae140b66d823b46288ed28640b49108ad28820b4916d16ab448112d246b44811ed2)) (BC (JC 1024 6 0xbc2e8228d47b8e351ee24722b891c890ae3))))))))
def n49X:=cutIx n49zi n49C
def n49t:Tabs:=((Index.flatten n49C).map (mkCut true n49Z),[],[[]],[2,6,18,19,22,23,24,25,26,27,32,34,36,38,40,44,50,51,52,54,55,56,57,58,59,60,62],[0,1,3,4,5,7,8,9,10,11,12,13,14,15,16,17,20,21,28,29,30,31,33,35,37,39,41,42,43,45,46,47,48,49,53,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49tp:TabsP true n49R n49T n49t :=
  mkTabsP (cutsGood n49Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49cfg:Cf n49R n49T n49E n49t 805 27 37 n49X:=AC n49B n49tp (AB _ _ (by decide +kernel)) (by decide +kernel)
def n49w:Code:=K 129 0x1e8ef928cd24bac19be16364770d47648 1024 409 [0x32553719bb7178621062b05ac6f1ad19db3308a4ada2b2c439f16c61a85bd88af10073abac6b0d9da1d7d117c0b00c6cd1a6e7a84c4c9b6fb20ed1416c6706e2be1fea16a3a466bb38f26588c0d07b89715]
def n49h:Code:=K 513 0x1f27b7a2955c990b17cd171af26321b925fe264e4c9e264e0fcf87405ec0f5cc57a24eb2127ff0da91d81ebc9228ade0c37661b78950f2d3468eda47a21b4ad60 1024 409 [0x23c701c4704196a2a9bc232a3221540b5b2aa8141f5b7ad2afabca8e9ca2a7bb4cda3563920596661d924508c1de50e237a3a5c4312c7b66c91a297f4740af17b86dfa4e7538e3ba3c44a9a58876e2941a46f194bdebda56806418c621846017c5e0d1334c91c06c1a2646e1705b16831460894b98b9102260b010ada5d14031307c5542863837dc5926080c010c643cb91fe9b5a073518785e9132143c0a509c1ec8f1fae27cb5a60756fac6eb06d13c9de3d834d8b081f4e13447282482427e6f4a770fad0956c0bd15140866d7068f49c68b9f8e706313a1960572c6bfe541007d6fc003b158162ecb6a36a9099020db1d4856b0f8a792492e4aab303192abbf60459144172685d0348f8e90b1d13f2e82a448b72969221323615a7e0a400b1b38c1531486faa50532491ddd412981e600849c98a99c844232770bafd2893325]
def n49j:Code:=K 705 0x1fabb5225d839b3c18d94d87f1af2490f970c951ce9c4a9ccfc4a85e1d0fe34ad22d4e1b968b25a87ee58358d742b47586dab93231cb263bd5e4c64645e30f33f8993932789938527ed2328d75247f28e4591b5f4493c9170 4096 341 [0x1cda261c9a7d1b0095a3aa2e2490d8a35a58a550bd054140271219a460df1fe075a442d720b0f4a631c5a62a602c62c222aa732ffa510ec28b27e0e701831328616015ca6725419ca28040a5a23e1580582ec2da236a6e2a409907d008a741aca291c1a2f000a6c0f829e124a6ba5da57a36a4924b3031a4a37a430340642ab2fd20416414405c2681740fca47a302e80a9a65a4a0482dc2962480e908da4c20aa48030a762151000b12ce0c114c1481980dba3ca45a6aa70a5ea5ba50081200a4b2e41be2a5014324a77a3ba75a682471dd208298023a7e237a31325212104a6609d30b2bf128a391c41a0a38a7aa61a4f1a80042a92f023228c24c2112ac2211500b5a6da3220da692ca085a2aa33a542a80501f52de2d22be2bc2a329c28a27ba71a6f1081d909123902c3071e528e25ca4e038a3ea2b10c12c1ed26c2462291fd07402b3172e12df293275213a820e3044a79a341c02a6258a5c21da802e226da40a3da522501bc1942f72bd29528019018c18818418017c1780d10cd0c907006c0682641b817016c1680c50602250b922ea781bfa3f23b0d50da28f1100ad297a7f11401a2d3277089a5600ca2323c019a7b1301f11540a101023803ca253191181e11e904c23da81a7c2140a5a4229f1d1a640f0a4da24a2c1d52fa02701e32331f2b827c2d626031b2b01b413c13813411ca72a4101fa5f28224a079,0xa27a2d1961202421f92f429d30f2b4a59a53]
def n49g:Nat × PackedIx:=PX 1024 96 1048576 102 [0x7e0007d988f01f6601f6620036e081e59807e0866079354db8f2008201f701c4b081f368db065c536e00660db0c03036d989de773b0ec661c0662c2710db71419802088de3707ec2691a4745d1711c584e1336c1fa7e9f21485b09983a4e92048136dc036cda07cdbab2ac71198661c40b02c37cdf800db700db715c40681a82e0ba3e8f9324cb4ed38461166075735cd1d598681a0725c9b92e41f47d010046719c8e6390641992a4a7f9fe8aa2a84a128f63d360d88fa3e000001e479659968ee3b6fdbf368da715c5354d59b66d8360d07c1f1d47566198b0ac282208711c49264980200701c08f23c36cdb705c1]
def n49m:=MX 805 1482 1024 204 [0xc963c8f32536cdbc963c8f23c8f23c8f23cc96008020080200802008032592649926499264992649c95c17072536cdb36cdbc9649926499264992649c964992649c9600802008020080200c94db36cdbc964992649926499272580200803258f23c8f23c8f23cc96499264992649c96008020080200803259264992649c96008020080200c96008020080325701c0701c0701c0701c0c95c0701c0c95c0701c0701c0701c0c963c8f23cc963c8f23c8f23cc95c0701c0701c070325701c0701c070325701c0701c0c963c8f23c8f325705c170725705c1705c1c95c1705c1705c1705c170725705c1705c1705c170725705c1705c170725705c1705c1705c1,0xc963e8fa3e8fa3e8fa3e8fb258360d8360d83725b0ac2b0ac2b0b2507c1f07f25711c4711c4711c4c94751d7251d4751d4751d475c9598663256619866198663259b66d9b72536cdb36cdb36cdb36f258360d837256619866198c960882208823258360d8360dc94751d4751d475c959866198c96c2b0b259b66d9b66dc966d9b66d9b66d9b66d9b72582208c94751d475c966d9b66d9b66d9b66dc96c2b0ac2b0b259b66d9b66d9b7251d4751d475c966d9b66d9b66d9b7258220882325711c4711c471325b0ac2b0b2536cdb36cdb36cdbc95c471325711c4711c4c95c4711c4c9649927258f23c8f23c8f23c8f23cc96008032536cdb36cdb36f25701c0,0x6fdbfc95bf6fdbf6ff25711c4711c4711c471325b0ac2b0ac2b0ac2b0b258ee3b8ee3b8ee3bc940000000003258ee3b8ef2566198661986619866198c963e8fa3e8fb258ee3b8ee3b8ef259b66dc960d8360d8360d8360dc941f07c1f07c1fc960d83725000000000000325b0ac2b0ac2b0ac2c963b8ee3b8ef2536cdb36cdb36cdb36cdbc9598661986619866198c94751d4751d4751d4751d72500000000000000000000c963e8fa3e8fa3ec9400000000000000325000000000000000003258220882208823258360d8360d8360dc941f07c1f07f251d4751d4751d4751d7258fa3e8fa3e8fa3ec959866198661986632507c1fc963e8fa3e8fa3e8fa3e,0x9324c9324cc95966599665996c962a8aa2a8aa2a8ab258aa2a8ab258aa2a8aa2a8ab258ee3bc941f07c1f07c1f07c1f07f259324c9324c9324cc962a8aa2a8ab256fdbf6fdbf6fdbf6ff256599665996c95c4711c4711c4711c4713256599665b25368da368dac94d5354d5357258ee3b8ee3b8ee3b8ee3bc964c9324c9324c9324cc95bf6ff2507c1f07c1f07c1f07f256fdbf6fdbf6fdbfc963e8fa3ec940000000c9608822088220882325368dac95c5717259324c9324c9324c9324cc94d535725b0ac2b0ac2b0ac2b0ac2c960d8360d8360d8360d83725368da36b256fdbf6fdbf6ff258ee3b8ee3b8ee3b8ef25354d53572507c1f07c1f07c1fc95bf,0xc94791e4791e479c962a8aa2a8aa2a8aa2a8ab250100401325b92e4b92e4c94d5354d5354d535725b92e4b92e4b93258e6398e7258aa2ac96398e6398e72584a12c95c5715c571725659966599665996c963d8f7259324c9324cc963d8f63d8f63d8f63dc9404010040100401004c9404010040132501004010040100401004c9404010040100401325360d8c94040100401004c94791e4791e7258fa3ec9400003258f63d8f63d8f63dc94da368da368dac94791e7258aa2a8aa2a8aa2a8ab25354d5354d5357258f63d8f63d8f7251e4791e725715c57172565996c9608822088220882208c963d8f63dc963d8f63d8f7256fdbf6fdbf6fdbf6fdbfc964c,0xc961284a1284a12c95c1705c1705c1704db36f25660751d72594250942509425094325368da368da368da36b2565996659966599665996c959c6719c673250641906725b92e4b92e4b92e4b92e4c965094250942509425094325715c5715c5715c5c96398e6398e6398e7251e4791e4791e479c94d5354d5354d5354d5c959c673258e639c961284a1284b2506419c959c6719cc964a92b2582208822088220882208c964c9324cc95c5715c5715c5c964a92a4ac9596659966599665996c96398e6398e639c96e4b92e4b92e4b92e4c95fe7fb257f9fe7fb25b92e4b932584a1284b25368da368da368dac96e4b92e4b92e4b93258f63d8f63d8f63d8f63d,0x36cdbc95981d475663251f47d1f72584611c96509425094250c9475663251d4756632584a1284a1284a12c95cd737250641906419c94791e4791e4791e479c95c5715c5715c5715c571725354d5354d5354d5354d5c960d8360d8341fc95a0683256719c6719c6732566075c94d8360d8c96118461184725735cd73725681a068325735cd735cdc95c1705c1705c136cdb36f25725c9c95c1705c1704dbc96509425094250943258461184725705c1705c1705c1704dbc96398e6398e6398e639c95c1705c1705c136cdbc96e4b9325705c1705c1704dbc947d1f7257f9fe7f9fec95c5715c5715c5715c5c95c1705c1705c1704dbc964a92a4a92b2501004,0xc94791e4791e4791e4791e725735cd735cd735cdc96d3b4f25735cd735cd73725705c1704dbc94db36cdb36e00c95a0681a068325705c1705c136cdb36f25705c1705c1]
def n49a:Code:=K 1013 0x1ff5ea2644be49270f68b855a63c62ed90ab88fdb927263c98c3e1d42d32c9a7f10e88fe2397d91327247e49a8c5d2a63d64e4b5e4c9c983e4b07ee177c99389c991f93264e4c7263f2462c7e8e0e95c4ae0f72986ce49e564ae23d7261f264c8d8ec3ad07f593c48b13dc527c1ee4c127cfc98c9c98e4c6a993ca952754a8 4096 341 [0xb1caddab0a9ea52a362ca2a8050b0ea4e1d9091211212108a77307a621e5aecad0b19a37a41237038b0da8428e25cb18aa024c10ca3812c1ed2de2d22be2bc2a329c28a27b26c2462291fd07402bb1faf61c0a7323e0e3044a2daa3a6aaf9a470da28f2a62582e2a3f1a421dae9ac33172e12df2932751bc19401eb102f72bd29528019018c18818418017ca3c1780d10cd0c907006c068027af4aeba74a6c2641b817016c1680c5ae8ae4ad3acba882250b9b0ba97a9222e0ada9f110a49a54ae32d320ba7e2e4089114ac8a5100c297130a69a400dfa27a5f0a1238010060af3aefadfa8603003c1f1154abda8b1981c1319250118aacaeda331e1a480d5a95004afaa85a3da391e9a7aa67a422140a504caeaadbab731f0f0b172b827cb21b00aeea571d52faaa9a83a752d6260242b06079a65a3b31b2b01b413c138134b11ae511c1201c5277a8da46a3a282ae0ad1a71a9322aaae1f9b1eadaac7a4a1c90951b0abea7630f2b40bd054aafaaaaa5a7b2711bf26d2190f4b0301a2c22d7140b14a5ca58ab9a8fa962c6a7ca6ea2cac62ffa25aab2f429d28b27e0e7af8a59a5e2540400d823c0ec23bae7adcabaa6f313286b02ad5ad2ac2ac1a72a5516015c158058afeafcaf5abba98a82a2fad620d2392da2ecaccae6236ad9a902a41cd099ab4acaab60081acad8a60a5aa6d1fea260f829e12408523db15b090db,0x24a24b064018b16afdb07acda9a2fd20416405c2ac19607d19cb05a89a53144b08af2a56303a9c034a440e9a431c402c0fcaa2a91a341d12e80a9ae1a66075a64ac9048b1daf02dc296a61a3e08d213b20a2a20a29f2480b1affafbaada9ba78a50215100a352ab268adeaceac0325a45a24ab5aa42ce0c1b13a94a8ca80a7914c148014ae2aa8aa1a8aa7fa6ba63a5da4fa231be200b12247a302981dd2a5b04ad7a32abf019023ab3104b0aa2b09dab1a7032430b01fa4c2492bf2a9abc128aa7ab81a8ab228c221a81a4ba28208b0ca4da2ea68a31081a5ba29000174af7ad4ac5323b22b0facfac4a99a8ea87a7d2f02321f51500b51a0]
def n49d3:=F Wd 789 ((U 1024 51 [0x2766a1172d3159d8eac5e763908b0e715c35712271645c340b80b]).take 21)
def n49x3:=(B n49d3)
def n49d4:=F Wd 789 (Y n49w 805 1024 [0x80c1fedbd018031e0a852f4aad120d043c1b868e35e04345eaa2efb917f55c4aae76fd0aae2f4eee25207fb6e37ff72e3e35f8c2aa5e9de0e0da0300bbc0bf,0xe71569e870fd4c25c7c8bfa9814e3d14fb6f42a63897edbd0d2575c8bf0f7ea62e45f877e30039b17a55cf1d720d9855cbd06017781a97a047e072f40f3c22f,0x54a13fd520d2cfe8014f14078f03465e9573c10de1e78310f3e352e3fd517f95415e5501fdfa908fea2b822feae03fb8dff54847d0d2575c8bf0f3c39f04928d,0x355a168372806b8bd0cef02d0b41a66f831aa571fa887cdc6abd5a93a7c8bf027b678217c09ed9e048052cf7bd2b62fa9e2aa59ef06d54f1d520d2d3eaa5e9d,0x4c27ffe78817dafffcdc0e5151d752faeb4e4fcd73152b5e806a0cfeb9415d3bfa26a9ed95a0d05425af4])
def n49x4:=(B n49d4)
def n49d5_0:=F Wd 789 (Y n49w 805 1024 [0x372abbd0a8a3ae3c15713ab8368775c485d7a037ff771390bd0d2775e601e7f75c8bf0efc615da278f54f05520da1ddc4faf4060177d75c485d7a030063c0bf,0x1ae5c4a885e8073f5c46172d1c7a410c2a21a2fdcb895103a81fef30ee4b8f95413f722ffb9712a2075f6dc49dc287308f9487c4712ee2b2f94502a409040ebed,0x66ef4aad13c78aad13c7ab44dc1b5503fcde615117db71257705c7bb8541782205dc345fa8a97a74445153db3c50ae53c7a881d7db371bfeb968e3d44345c67f,0xa906f54f0597f54f046d0043c193ffe5c287308f9487c4682e4fd7cf72d0b78d7689e2b2fd5107ffca281520482075f6e82a2075f6bf5f3d44342dbd54f1ed42,0x879e11780c23afb66f42b9dc49dd7125018031e0cb44f1aa21a26f55187e1563bbe558d82ac6efcab1b7f2ac6cfe78aac906d510a97a7440d423a7b4eb44f1d,0x1a01ef8c0060515e8067e06a5e956b44f5e4d8f156b44f5e4d8f5a97a036b9cf1ee7379855cd8f1d73620da157920deb9e0ae41b406017781a9e28047e073c50,0x2d3d0ad03729d681a66ff70a1cc23e521f1075f6dcaafc0928573b893bae24a037fd648f381b3eaf3825fc4efa983984731972eb8928775e80a5fa4ae797ee77,0xd5d1a77187e71d6b01b94ab580d337eb8895c7fa6117103129104fcdc8bfae6b8f5a2056bedb892a61ae3d3028530288ad7db7ee9e277ff5ae0e1feb5c1b7fd,0x6f43495cf2fdcee47ff73bd00f3c39f065722fc37f0186b38d7490e619ddc9f4694c33b8efe30fcbd5a9e3d686377a5648d633ae32fc9e2ad15880fd735c4e1f,0x1cd3e44f8d45c6a20b82a09f2e4312a827e6fdc938feabf1dcae47f917f578d5c7bb81f0a22e539795a80fefd68ae3b95c4942b9dc8ff1bfeb95c8ffee21e1c6a,0xe407f7ab44ec6d456891886fd588779a89648b3ad1593ad15017f15689d8da8ad1230f7fae6b8f5a2056a03fb91ff5c8b94ae3fdc53cf8979f10f3eb4bcf843e,0x3379854c29e3d3022298a83e351d7da731a26f43480676a6ef4ab9bf130ae73721beb9cab3fdd5f79f5b66fd73743bfad19e28079e0ce6f300efc0f1ab38d5a,0x40d4f13016bc0a781250167c1b822a997d6de80afe078f3795e381f3c09de020ee37fc2bc6c4f15793c0d9e26f81e37ff3db6848c958715ce78f7107640ee07f,0x54f042fd7295b3fbb822a967cea58f92afb56dfa8a9e3aa6e72f89280329bd01e3c177fac9e077f])
def n49d5_1:=F Wd 789 (Y n49w 805 1024 [0x21a8475a16f1d4b41b94ab5c4ad5c1a677d52d0699bf5ca6e61fd729e3dca6e5a7d729e3dc47d1d109bf7058510a3ac92a95bc167f54b78ca15ff5454f042fd0,0x19423a93fce9ed95bd6222db54ac3a8a9657faa56af3fc55a9e3d6a6e76fd5ca0ee9df53dcc428a95bd6a59afeb52b006d52de0e1faa5bc1b7f54b5e9d86a2f0,0x350576879da703c3513ba97ceea4f456a3df2db53da56a0cf2b94682f04f9795a727cad391e5689dbf3ee2f9514ddf9514d9fcf510a967bfa8a1896d8f0e621,0x27d62f9cc50fe8b43f84517da5ca0ef2984fff94c0a682eb69f3f1ee2fcf510967bfb94ad1f7aa36d3b9422b4f57cf5152b7ad4ac1e9579a8aeb113d5fd728,0x54dc84f03117dbdd41fa2e4f69727ffe7abed95b71201da1ea781fbc060514f72967bf8d729e2b47d70959f9588779b8d29810fac7f145d315028531c0facaf,0x5a9e3c55a9e3d6a6e0dab53738fe600d369da514ae3f5dd83e3517760e940e351056a2ef2cdaa09f2eec40df37ae226f3022fc0d68906911e0c9ed9b90be0d0d,0x1066a571fae644f1ae73c565fae79a4773a3fcbada8ad4a3e564102b5047959103fcf540ff2b6f56a6e8cfd5a9bbd2ad4f5a9ba15f56a6e84fd5a941fead153d,0x3c55ad120dca01ace20d33bc19685bc6ad682b4fdfc834cdf022b2782fbc07685d164f15593c16fe59f836895bc6a4344adb95fe06a00f9b921e0cf355c8ff,0xd5ac958556895bc6af44f159beab44adebd12b37deaa56f17a034192de356a5e956b44f070f8188afc1c1e06b44f06df832d0b78d510d0b6f5750a5e956b10cf,0x78d54adba27fc01d8feb383f7c0f3564e0fbf03593c6ad64dcedf035a2789d1e07283ba77d675a7b7ad19de62768a2b527fe8eb469fdfebcc53f7f356b259af,0xd5e6a2b25588b23d5f59251a7762f9e490d59d7509edebcc568eb4f68c7ad6393fd6b1c0feb58dfff648b1bbfeb58db7cd5e6919d622c8b0ab8cbf26c6ab44ad,0x19aa95bd6a6c78d5a9e2b37d5a71fe7b50a56dead4f14c7de80ca56f1ae23ea56dd14f03a57d655f6115f608c941fc0ec7f5883782482434b24142ebcdab3c8c,0x39f0d031ab516fc55fd688419fdcee9f81bfad107fffaf81dca0ec50f6d44347770d0e6fcd5107b4bc086895b70347437a9463c0f312b4677989da350bad1431,0x735067f734ffff73e05ce505ce9df2e628530d689ae511797284bcb93da5dc344ade20cd455f2b6f81e6e35459f5cf3488abeac43bcdc6ac95621de6e35405f5])
def n49d5:=(n49d5_0 ++ n49d5_1)
def n49x5:=(I 256 (B n49d5_0) (B n49d5_1))
def n49d6_0:=F Wd 789 (Y n49w 805 1024 [0x9187cb41f2e372e49d7955f82e5798172b8928772b8e5fdc465cb8390765e8690615c1c28af4033fae53c4b94de805df5ca6e24ee537a00c7817e0622c9e006f,0x39117a01cfd7359c7b9d1a7ce30f3b4432fd68ace3b95e61dcae45ff72b893b95c80fee571f3fb839ae25c287301c885281d501c288f839290f839107751103e,0xd420ad137e3b8457d8754f12a9b837b949f25b72bffabed9b89285729b893b94de80dff5c8f968bd019febb3565fb94f12e111f5405100ed137a1a4ae47c9487,0x147d50a43ea820e2882948144103afb4f93da7c9fff3e1409841ca40e2341f27ebe4bb8075423a207cb42d2e52b2fdfaa6ef4ee537453fa8a3a2b24aa7894447,0xfda7cb41f27ebe6e24a980e1447c9487c8892e4b78f729e2b2ff4c087dc0fac7f3e869f0889f08288b844a42e103b35105dc1617540a1f700ea1fc262a03a83f,0xe170735a278d588943e1050b3a61ac733fa882185d508eea221a27b9689e37ab11159c5588b383f7ea8ac9e0b7fae537985729e3dc222ea1fc3aa11d103a0ac,0x2b278ee5372cbfb94dc8da156b2781dfead64f0367d510ac9e3495593c04be087832c95bc6a8864adbd7295bc7bb8074354951095b7a007f832bd018019e0c88,0x13a2185cb1b05cb1bbf2e58dbf972c6cfe6f56b01622c9e2ab2783ffea8d4593c16ff56b2782cbead64f046d729e3dc2075423a207c9ed3e5a26fd4428e8d4,0x159707bc0f1ab2e1cf83be0cd6172c9b97de0e781e3565c39f06fc0d6719406bc19a9b892b9a9bf729b8928031e0ce8dcb8c016f0341164f008f832c9e35ca30f,0x10a3c0d64b45fc55acbf01cf84fe06b278abc9e04ff09bc0d64ac38097c19a9bd008fc19cde8079e11781ace039f087c0d64f03bf841e0cc3a1ab26e0ff833,0x206b2780c3c199f35a27b9e4d8f1ae6b44f73c9b1bd5ac9e2ad64836b9cd8f1ee73637eb53c75a906d0ae793c7b9cf12e737a0300bbc1964dc29f03597e039f,0x4861f11926fd79c653af2fc12ffdce78973189f1016426f43b9e5c52fd25739bcc03cfae73722fc3bfae76ffe5c39f1800c314597ae5372bfe8572bd00e7c33f,0x3dcd71337fad5f825ffb839ab892857490261e5fad185a393c75e71941b3eb9c61f9718feb99f347cc8cb8a5f5793c09df5cf278f4c339868f9d08c2e78312b,0x16a6ef4eb45495a9e2568637e3ad4f12b53706f7357387fb9ab9b7fdcd712b442e568ed67194])
def n49d6_1:=F Wd 789 (Y n49w 805 1024 [0x95a2076a07f9bcc2b9a95c7fb9a189707220ed413f3722feb9ab892b9ce3f7203eb9913c7b9cf1597fa61a2e79a414c3585cc818975b51d90424b9cacbf7a030,0x1ab597407ead64f1eb593706d7359c7b9d1a7ce30f3b4432fd6b0764615ac9c75ace0fffca55a2b38343eb9ace266fd5a30b456159197e097fae6a78f73431,0xe173c82fcad10d13dce36fcbb6f56b2e91fd648cee8d159d68d60ec6d4768858da4615a2b24f5ac9e3d6b256bfeb58eef95a90fcee8d0b8c3f26fc55ace102f,0x9cc310e61a27ce96d3bc69cc3144530d48530cef1a4674c350bff4c345cf348c9d30d40dfdcc8c2e6b40c7b9dd3e7cedef3e71979f38c7cfa6d0e14461e76410,0xdead1ace2b9ab8fdf5cd5e806fe06b2fc06de0cc8c2e6b44f1ae793c565fae68ac53bea61a8affa61a887fbb01f0e9204c3582986214c3142df5e1bd7d9cc358,0xb4424b92dbf7349d7f5abf1dcd5c8ffa15cd5c72fae79714feb9acb8a5f5ccf9a3e6465c4ffae740bc6acbf723e537a1a40e7c0e94f59dcd433fdcd64ee6a04f,0x37e097fae68b9a20b9acb91ff5c7cd17220b91f2226e45fd7357207eb9ab901f5cd5c7efae68b9a9e3dc9a7cc43e79a7cd13bc6a2bc6a20ad102bc6ac2e68625,0xbc6a2202fee6b063d68864dead1da232e86fd5a33b44ec6d4568919d68858da8ed12327ac40bcd5856b215a80befc5585e351da232fd6b2fc1eff56b38ca55ac,0x4eec0f3eaffcee9cf3b4a1dac05dbfe16205e685a21636e34f98a22e6a72f2b471a7760fa20ad10cee621f3cd3e689de3515e351193b9887cf34f9a2778d45,0x21df83359dcd64f1ae689f31b5173448c563eb9ac55beb9887cf34ef1a8af1a888b3fb9a8a7fb9f02e7d82e621f3cd44ba48730cf9db3e7ced6f3e7c0eec1f,0x1cd59710bc19ac9bd73537a01ef833a3fcf99185cd689bd733e6a6f30ae689f3a3fcf99125ce55afbf585a9bf1dce6e98f739bec285739bd0d2079e0ce6f403cf,0x192e52cff95909b1bf5a2768168a9e3b9cde61dca6e24a15cb24dfb94de80a7f5ca6f4052fd2033ec64dc45f067d8c2e78df7cdc44f0678df7cdc43f06621f3,0x15e3faf26c560febc79bcef1bef9bf156b27836bead64f069fd72c9b97df568e4f0597d5a393c11b5ccf9a3e7937985739b1e3d308e6161f371fcf9b8be7cdbef,0x5a216b2561d68e4ddbd68e4d8f5ac9])
def n49d6_2:=F Wd 789 (Y n49w 805 1024 [0x1c6c171192d27f74e3f92b7bada1c464ac3b9e4b29fdcf2590fee792c7ff5dc7e1d0d0eb68590c9b1bd51b69d1230ad13b45642b0b58f5795a38d89ebc95871a4,0xcf15cf26e36789be0ccf9ad13dcf26c78d73c9b154fea6188b3b99f3515795e35615a51642e750761688682e7a0625cf1c7f2e78dff9714fa99e1f3c8df7cf73,0xe78e07cdead433e56b215ac70be7ad64b13fd616b26c78ab593c1e9f56b2783c7ead64f046d5ac9e097fab53c0fdf56a78a027783107ce37fc2e78d89bd59dac,0x3dcb256deab26fc5729b903f5ca6f4053f06621f3cd59714bc0d1c9e051f0674af973a57d173cd233bada7694c2e78de7cf71192b6f568e4f15cf26e57f89fe0,0x5ac9eb592b0eb479363c55ac9ba03e3678335a278d735a063d688689b8cfe0cd4de602d78329b89280b3e0c96de80afe0cf373b8a7ac2e50df972c93dcb25a4f,0x6fd537e3b94df6024a00d77fac9bd709f6b27ad64ac381dfc19a9b8e9e0cd455f371cbc061ac9bd5ac9bf0387833537125729b89280dfe06b26e91fd709fa924,0xcf046d73717e6e547d7295b7293eaa56df8263eb99137eb537e2615c1c8a9b90bf5ca56dc84fa980e443a87f0e1447c9487c883ba8bed3e4fd7c9725a5ca570f,0x35d6d537eb454f0597d7295b72c7eb94ade3ddc11f2737e4b97d0f90c4faa0288076895a5c96b05f7ee52b53afeb52752b6fc7725b7ca15ff5d6d537eb46168a,0x875423a207cb42dbf5a97a75888aea11dad1254758752b78eb520dca5588afc1a1f5dc14dccffae4b78f5a90699bf5ca56dccbfae0e61c8a3e5925ca56dcb3f,0xf1eb53c566fea95a56a6c4ad4acdf7eb53c4ad4dd31fea95b7e01b5ca56f138beb92dbf5a9e0e1fab537e0e0fae4b6fd6a7836feb94dcd8fae4b78f74351770,0x1bf5a9ba83fc577047cdc5f9ba6356a783f7eb94adb9edf5ca56f1ee86a92e4313a212b6fb0aa95b7e0f1fae53c4effab53c4e8fab4677989da2a7aa5695a9b1,0xa28ed64ac3ad15363d6a578fea95a56a6c78f5a9583faf3515f00c351d3e1e769e6f3b4e3f9d85a717ce9bbf92a189f854a8415a2569588ac4ad4aede56a566f,0x9dca0ed185e62168d422b44ed14415a93fca8db42e50b0ac2d14f695a30b451da93ff415a7cbcad1dac7abcad14319eb52d17f5a05d4451d15874f97cadeb0b,0x1cd4f1ee686256884dd2cfab537483ead19da2a7aa5695a9b1bbd2b94adba29f568c43bcc4ec444ec6d3a36d])
def n49d6_3:=F Wd 789 (Y n49w 805 1024 [0xe6222e441da2125c96ddbdd6d5363ddc14b0ffdcf822ee096b05fdca56af3fdca56aeffdca56aebf7ae7c14f77052b53afae6a6e9bfd7353c533fae6a6e987d0,0x50c4bb8541cc075b1e1d697876621d280ea87c38511f2521f2987cf949fe74da9c2a22881f288bcf9425e7c9ed3ee1a256f7311175b51da212b0ee0e454b2bfd,0xdb50c4bb82737cb9a727cb9a723cb9a71bcb9a27cdf9f717cb9a6fbcb9343914ddf97229b3f9ee6222e441da212d27f5a212cfff70722a59efeee0be85dc0391,0x51f29cbc82e6a61f2e6a3df2be01b685ca02c51102eacfc26051615afb4bada9ed2e6a0cf2e69fff2e7c0f9ca0f98a1cc30eb6ad05dc13e5e5c9e9f2e69d7f2e,0xa18f73e07ce51505cea050b9da1e7cd381f3ec1f268770869f43513eacfcf84b69f3a97cf9d49e778d3e743f9cc30eb6d41cc0a22e144a42e7d83ee0178d0e14,0xb3e7c0fada7ce507ce9df3e628a7b9a9693fb9a967ffb9343b8076621c8a95bdcd4b35fdcd4ac3b9a9bb78d7295aab7d4c310b9e6a2bb9f05f4ee6227abfb9f0,0x33dc889693ef568a9e081f067c14f77052b6f5ca56dcaff203c19da1e7cf829bd5a3528c7d5a310ed1d0de8ad1a7f7e7ad4b45fc55a3520dab46a782347ef018,0x66d793722bc19ad13c488f066a78d731115a2137213c19a9e35cc45dce87f3e7508ad102b5f69735a0b9a7ebe7b94adb8901adaa6f568a9e082f06b6a2e69bef,0x4f9d422e6a75f2e67cd105688173230baa3503f9735a27b94adee6a572fee6a78deb9a94ebebaa3476b26fc573537d84c01a6d3b4a1f0a14deb9a9bcc08bf06,0xdca7f035937e09bf034621d888ace097f066b44f1ab44344dc93f066a6e487833444dc8ff066a6e477833537237c19a9e35c53c389f8711f0e1fe1ccf9a27694,0x159372fbcaef0346b27ad64b45fc15be030d42fe530d649bd709fa9246b0ad1a867cad185a2b215ac7cbe7ad64b45fd6b2560fe2ad6492b58b78ca11a0cf1bef9,0x967e0cd64ac1f5c27da3b448c2b45649e0b2f0186b0b9a85fcb9ac937ab5937e0b0f03a73d64dead1ac2b58f97cf156b16f194ae6b0b964dcbef2bfc19ac2e,0x106b6ac9bd5a2b2782f3c1adab26f568ac9e0bbf06acfd64dea8db42e50b0ad15927a8ac95bc5562de3285bf831da1ce8b26f5d5185a2b27ad64ade2b964dcb7f,0x1cd64dcc3f034564f060f833e0b3a603b807221c288f9290f91185ca17f2e5926f55937e0bef067d845cfb0465cbdf])
def n49d6_4:=F Wd 789 (Y n49w 805 1024 [0x85f00b8685d53e17508ed461f85622c856b1bbf9eb102f82c5bc55ac906e5019ad13c6ad64834cdf03593c18fe068ac9e0c5f06c07de4dcc4f0667cf864dcc3f,0xe6a78d735a26e70f81a9bf07078335a26e6df81ac9e0daf035937e0d9f03593c1a7e0cd689e35688689bd5f03bcd3b0b121a774c79d8a167588b275a90fcae8d,0x40d15935688c2b5926e7cf81a2326e7bf81ac9e0f3f03cc4ed159356b44f5ac9b1e356b278acdf56b44f5ac9b1eb5a278dead64f14c7ead4f17a55ad137e01a0,0xb4564d588b3ad6164dd01f06622c7abeb9ad13c6ad10d1374c40e50b27ad64ac383ffc061887cec7f597ab86ac2b0b11649e0fdf0679ab25eaf35675ac9e0fbf,0xe81895ac71fcad646c15ac6fbcad6369f3d6b1b8f5bd622c8574685c61f93637ab44ed1ac9507ead159296fd5a2b2529fab53744fead64dd0cfe00c459c205e0,0xd8ac1f568b255dfab592aafd5ac0588b254ffab12c7f59d79ab275a90bcaedcf0bb1fc2fb0174ff85d15e8efb01746f918579ab215d42d056b1d6f2b58ea795a,0xa2b26edab592c4fd5a311675a3583b580b1113b94615a2b24d8d5ac9eb592b579fab5927ad64ad5e3ead1c95dbead689eb59363c6ad642b58d89eb59376f5ac9,0x1c967feac2d1592cf7d648176c784eda8e8885ca164adab0b4564b33f568ac9663eac459d774785ac05db3e16205db51d85a21688c2b0b456495855a2b2595fab,0x2d158d8eea8d637bfd68ac6effad1ac6e3fad158dbff5a2b1b3feb45635ffd68ac6bbfad158d5fcd5a2b25a6fab4564b49f568ac968feac40bb43d64b45f568a,0x158f6f5a359a3ad1ac7f7fad63edfd6205f058f97f5a2c7c3fad63d9fd6b016223b230ad647abfad13b46b1e6feb46168ac777fad185a2b1d9feb46b1c2feb461,0x12b4674f2b44eeb7f9c7cad19c3cad1521588179a89e48882b52e795a93fcad465e568a8c3cad1513fe75a311433fd68c43b1113b1b4ee508ad13b451193ac2d1,0x4faa30b12c9f3b40b4121a77989eeff0ba342f342e1a1affd13bae7ceeb7f3badbceeb5f3b102f346d3b4acbced1d53e775079da2283b4746f9da3a1bced1d42,0xb3b45487fd68a893fad1511ff5a2a1ffeb46a9f2b46a2f2b468df2b4450ad19e3caee7f3c91ac1ddb1e776af9e48c2ed5f10ed2a3b43ced1f03b4766f9da3cd,0x17508ad0c66ef4066a78d711f6a6e8a78248c42b4766f95a3cd2ba310ef3512bcd1b575e6a2465588b1eafab4])
def n49d6_5:=F Wd 789 (Y n49w 805 1024 [0x727b9ac647eedae7197e4d8d72d12b78d73cd58ac7dc19ac9ba6fe0cd64dd36f066b278a67e0cd64f1ab44326e9678188b3ad6164dd23f035926e90781a9e2f4,0x7ad10c9693eb9ac6c75a2192cffd4c31167735a063dd508eea221a0b968737e56d73cd233b988b275a2192b0ae6b2594fae6b3b9ac9647eb988b275dc7e8ed10,0x158d8ee6b1c0fee6b1bffee29ed617350df973590b9e3f9edf7f7490261ac6effb9ac6dbfb9ac6d7fb9ac6c7e6b9f61173ec118d3fd73cd233b988b277358d8,0x1ee7d82e7d845cfb0769444173ec640dfd78d4578d44405fdcf31454da8d185a28ec83b527f902e7c0f98a668eb46a1ef7f7fb9a7b4b991a063dcd6393fdd6d,0x9df61287744fa20ba6d09868ed477f18795f00b94058a2219d30c43e763fa85ffa61887cec7f3e7d83e4d869d88943bc6a2e7d83b4a05e351193b9d422b441ed,0x139876e79f49026185dc9f469cc3e07cecaf398763f9f14fa987fbec1f3b17cfb01f0e92074da130e1a77d80b86a50e61d422e7c1485cecbf3e29f530ff7d8,0xa2e7d8233e95cc4591eafa986b1dafae7c160c6a61ac733eaf1a888b3fb9f61173ec1115ff73bafcf988769445ccf9a222afee9b4f850a29fee7c1447fdcee9f,0x4b87fba57cac43bcdc69749050530c43e763f8a2ee79b65f973cdab3c8cae766fa867ea61885cc4b1fd42ff530c42e766f97312c7f2e79a8aee79b38fe4ae7d8,0x1e2b2f83358d8955bc19ac9bb553f06622cfa29fe030c4510fd6f5f6214c3cd2e1dece618963f97603e1d24098621f26e6c34a6188897312b3f2e7412da5ce96f,0x4f98a2cee69edee4d0e68cf9e627cd145cc82e6a4ffd1dcd1a7f7e6b9ac9693eb9ac967feb839ad12b6b9ac966beb9ac95857359376f1066b44f15bbc19e89,0x39a88bfa619f3e07ce507ce9df])
def n49d6:=((n49d6_0 ++ (n49d6_1 ++ n49d6_2)) ++ (n49d6_3 ++ (n49d6_4 ++ n49d6_5)))
def n49x6:=(I 768 (I 256 (B n49d6_0) (I 256 (B n49d6_1) (B n49d6_2))) (I 256 (B n49d6_3) (I 256 (B n49d6_4) (B n49d6_5))))
def n49d7_0:=F Wd 789 (Y n49w 805 1024 [0x973590b9a81befd6b2fc7707347d533587ca6f43b98735971b3fb9873597d20c2b9873145970cfeb9acb835e05f81a2b27801fc1988b26e03783359371b3c01f,0x720e5937a1a4ae68f9a521f34465c39fae6a2bf2e6a21f2e6b07cc43e6287c76873a074da130c39ac0731039a216940e140731447cc39a521f30e688c2e6a17f,0x872230faa66b449723e587ca569729b12e53c6fdca53afea0ac9bf1dc83964df61dca6e24a15cd64dc70fa986b26fd6b26fc0d9f5cc4585c88c9bf72c9b96ffd,0x1b95ff530d61f350bf9f35924b9ac5b7eb5937e08dae47cb26e24ae537203eb839a9e3dc1cc445301c88754cea038511f2521f220eea2207315323530a20e4a4,0xac2b58a8c45937e2b988b2e7efd731165f615cb26e62fd72c9b97df5315323530a20e4a40e4461f285fcf96492e58b6fd5937e0b7fae6b26e587d735925cd62d,0x7a61ac073b73c39d1a130c40e7c039d8fe1ce1a16940e14073a847cd461e768861731142fe5cc4590b9acd05cd6377f3dcc40e7c162dee622cb1bd5a2b27ac4,0x833593c6b988a21fe98621f3e07cf34f987312c7f3e61cc4869f31113e74c79f3141f3105117311290b9881cf35119dcc450bff731164ee6b1dafee6b1ccf,0x3568ac9eb58a8c45937e2b9a9e3dcc44768849720e592b6f42b96492e592b6fd5937e3b94de8692b9ac64dc615cd64dc1af03fc1988b2f5ca6f42b9acb8c00cf,0x15937236b839147d5322b26f42b9ac9b8eff5cd64dc6cfae443964df495cb26e12f821e0cd64f1ae622cfa773e01ce1a169447cd4c7e7688617311642e6b1b137,0x827e0cd040e70d585cc450a797311649ee622cb1bd588b26fc5708b26e98d729bd0ae5937d2023e0cd603988b26f56168ac9e2baa64564dcb7fae6b26e597d73,0x419acb873e10f81a2b278ae6b26e3bf841e0cd649ee6b0b9ac9bb6f56b26fc573597ca573c9b1be901af066b26edbd73c9b1be9017f06746ac9b82de0cb26fa4,0x2d64ad2b593637e2ad64f19409fc19ac9bd73c9b89fe13783358d89ee6b2561dcd64ddbdcd64d8dead1593c57359372cbeb9ac9b91b5cd4de8573c9b1be9025f,0x16b26e57fd73525ca56de85735970e7c33f0661cea14de8063e0cd64dc30f066b26e17f833593c6b9ac9bd7353c7b9a9bd00bbc0d11937e028f0346b27ad11925,0xe7976973cb1bf5e4df8ee797ca7730e6839e4de8773c9b8d9fa4ae68f991970e7c600ce8d677358d8ee6b217358d89bd730e])
def n49d7_1:=F Wd 789 (Y n49w 805 1024 [0x9f3a3585cf26e27fd73c9b89df5ce8cf9d1ac2e79f42e78d82e715f9f4da16940e140754cc80e734f87396fc39c6de1ce2bfc3e61cd643e70379f3c6c4df4830,0x1bf73529d7f5a0b5937e3b9a9bec3b9a3e6b2f94ee6a6f30a15cd4dc72fae4da99a54d36b0e688731464dfaea35937e3b9e4dd31ee797ca0d9f5cf26e28fd73a3,0xd73537207eb9d1a2e6a6e407d735371fbeb9a9b8f9f5cd4f1ee7468b9afa1734312e6885a5039d423e61cd1076881f3230f9ad125ca569735625cd305e5cd4f1,0x9735926fb0ab5937e0f1fae6b07cc8c2e6b25fad615ac9e32956b2fc1a1f5cd65cbbfae79372bfead61dac9bf04bfd7347cd64de615cd4dc8bfae61cd64dc8af,0x511037cf7358c2e6b258f73593c7b9ac95affb9ac53bef5cd65d28fab46168ac9eba35856b01751a230ed649bf15cd65d02fae6b19374c6ad64df83ffeb9d1ac,0x9f39bfcf9a90f9ac073b7fc39881cf3439f6039a21cc6d0b4a05a51107cc89a7cf9912df9f30e6a30f3e64457e7688617310f9881cd10b4a23e61cd1190b9873,0xe4fa77358ef7f735831ee6b1b1dcc39a222bf2e6a2af2e6a29f2e6a23f2e69534dad60f9d1a7cfb07ce1a7cd6050730c39d1a1cfb01ce1a1cc6d0e76d47ce74f,0x10dfc19ac9e35ce8d457fdd81f87603e1d2409867ce8d13ba34a1f3a57d173a33e746a71f2e7467cf34f9d1a233b9d1a86bfb9d1ac9dce8d40dfdcc39a230b9a,0xf7358b7b9a3e688c563ef568ed1185682d11937e2b9acba635cd65f295cd65cb7fae68b9a20b9ac2e68f9a20f9ac9bd0ae6b0b9ac9be9039f060e68d67735937,0xa96fcb9a8b3f3b9a2e688c9dcd17344405fdcd1f34467d3b9a3e6888b3cb9ac073b7fc39881cf3439a21cc6d0bc6a3e6885e351185cd1f344642e68f9a2202f9,0x1bd733e6a6f403cf0661cc459370ebc19a2e6888b3fb93438ed0e740e68cf9ac1f3b7fcf9887cf34f9a27cc6d3bc69f31422e4d67cd13e746178d44173534f973,0xd73c3e78d89b89ffa4066b26e25f8332326f5cf26fa412bc19ac9b893e0cd1f34464dc42f0661cd1185cd649bd73537a15cf26fa4107c19ac9b87de0ccf9ac9,0x39e4d897352c17dfb9a94ebfad4df8ee5374c7b9873537d877353723685730ea99ac9b8a7f5cd64dc52f])
def n49d7_2:=F Wd 789 (Y n49w 805 1024 [0xf04bfd73537207eb9a9b901f5cd4dc7efae6a78f7344f9d41f340e620734439d423e441da207cc39ad07cd7d0f9a189f34d892e52b4b9a9bb4b987353637a1a4,0x1cd64dcdafae6b26e69fd5ac9e32956b26fc1a1f5cd64dcc9fae6b26e5dfd7359372d7eb9a21cd64dcb2fae79372bfeb935873470f9ac937eb5937e08dab5937,0x6557fbd73c9ba59f5689da30b4564f5ac9583fa88c3b590ed63624ad64dda5751ac9b1bf156b26fc1e9f5cd1c9ee61cd643e78d892e79376df6156b26fc1e3f5,0xf730e68873592b0ee792c5ff7344391187cd649bb7b9ac0731039a21ce69f0e731787396fc39c6df87cc39ac87cf1b07cf1bef9b1ee6b2578fee79362b07f73c,0x39ac7abcb9ac79fcb9e3cbe5cd60c4b93587344391187cd646c1730e6b1bef2e6b1b7f2e6b1b2f2e6b1aef9ee61cd64b49fdcc39ac967ffb9d164adee6b2598f,0xea3439e6874343ada174e785a5038508f9a9cbcf9ce3e7c9a1c8873a220f9cbde7688617344f9881cd147c88c85cf3417358fbf972230f9ac9f42e6b1ebf2e61,0x66e3f7d73537a02778333e6b26e26f833593c6b9a385cd67d2560fae6b2556fae6b2553fae74621f3cd59dcd447e5cf81f236d3e74c79f3a83e9b426185dc7e1,0x7b987359363dcf2561fbd585ac9bf15cf26fb0ae67cd4dc80fae67cd4de809fe0cd433e5cd642e6b1c2f9ee6b2589fee61cd64d8dead2a3593c5735937236b9a,0x87347cc8c9b8a7e0cd1f34464dc52f0668e4f73c9b1bd5ac9bf15cf26fb0147c199f35937143c19a27cc39a9c7cf98734461733e6a1af2e67cd649ee61cd64ad,0xe4dd28fab46168ac9ea6b5925793637e2b9ac9ba09f5cf26c6e98d5ac9e32836783347cd689bd019fc19a8c3f26e31f8335937163c19a98ff26e2b78333e0e4d,0x8331429b8e5e0cd64dc70f06628b26e36f83613f53492a18a9a6d61cf8073aabc398a2c9ee6b25a4fee6b2561dcd64ddbdcd1e4d8f73592abff73592a77deb9a,0x39a2a6fd6a6fc7735374c48dab537e097fae6b44dc93fae6a6f30ae6a6e427d70735371250067c164dc79f06c27dac9ee6b25617ab4564f03bf833a63d4dc73f,0xf7311173a8476881f35a24b91f2c3e52b6fd68ed64f194ab537e0d0fae52b6e67fd7353c4cdfae6a6e62fd73454dcb2fae6a4baa6683964adb95ff5c9b533461,0x3964adbf735374b3f6156a6fc1e3f5cd4dcf0fab53c7ad495a9e37eb537e01b5cd4f1ee6a6e717d73537387eb9a9b9b7f5cd4f1])
def n49d7_3:=F Wd 789 (Y n49w 805 1024 [0xdf8ae6a78f731039d423b440f9ad07cd0c64b94adba6356a6fc1fff5cd4dcfdfae6a6e7b7d73454f7353c7b9888f99076881f34ed79f343192ea99a95b7d850,0x72557fbd73444f707352b7b9a9b14ebeb9a3e6b26e967d5a9bbd2b9a9ba29f568ced14568c2d1593d6a78f58817508ed1076b41da18c95d441592b4ad05ac9b1,0x3dcc445cd147cc83b4424b94adb1ee6a4b94ad61ffb9a224b839a5ac17f7352c07f7352bc7f7352baff7295a5cd4d8f1ee6a565fee6a560fee6a55cfee68f9a,0x970734312e4d0e681d533e01d533443aa67508f9107751103e4da9b854c8ac3ea99ad07c9f2f3e4e6fcadee61cd147cd64ac3b9a9637fb9a962ffb9a3e6b26ed,0x549ffa0b9a23e85cd3e5e5c1cd3dfe5cd1f358f579734f2f973451f3440c4b9a71fcb99f34e2f970734ddfcf7347cd64b49fdcd4b45fdcd1f3592cfff70735f4,0x25cd290b9a27cea0f93439881cf3439a2882e6a4ff2a6d468c2d147688205cd445e530c39f00ea991b68739407314585cc39a29ed2e4da99a30e68a3e641f3,0x5e6aee79a88eebdfce619f26d4cd1887cf81f073869f3cc4f98889f31b4f83987236d3e7283e74c79f3141f26d4cd1873cc439a3507cc511733e6a71f2e6a6ff,0x53fbf3dcd4b45fdcd4adee6a6c6f568d15a3593c57346a6e468fde0cd4df603ef8326873467cf313e68a2e6889ee0e6a56f735363c6b9a9e2b77d7353c565fae,0xb53637ab537e2b9a9bec2b935a9b91a40f8333e6a71f2e6889ee0e6a56f7353637203c19a9b1b8ffe0cd1a9e35cd1887cd1d0de8b9a9bfcb9a20ad1a87bcb9a3,0x168c2d1593d622c2b446495ac95a56b26c6fc12fe0cd649b92be0cd173593798033537213c19a9b89019a2a6e417833451726873444f7347cd64b49fdcd4adee,0x16168ac9ea6b5876b2495ac95b7e2b9ac9ba09f5cd1ac9ee6b24dd31ae6b2497358b6fd6b278ca11a0cd649b957e0cd64dc9af03593637e099f03592b6fc131e0,0x97346a19f2ebdfda85bcb936a669535efec39a2b217358f97973591bbf9ee6b25a2fee6b24adee7926c7b9ac95effb9ac9583fb9ac953bef5cd64dd28fab4,0x39ac92e592b6e5bf95fe0cd1ac9ee6b25a2fb95be0cc4593bb09fa9a4950c30e76d0e7557ac2e4d6a1bf])
def n49d7_4:=F Wd 789 (Y n49w 805 1024 [0x12cbc19ac9ee6b256dcb0f0674a99a30e7c16173590b9acfa17358f97cf73a3585cd67d0b8eda99d161f359256dead6495ac95b7e2b9ac9ba635cd62dbe50aff,0x39ac937d8572c5b7eb5856b278ca5735972fbcb7f066b26e5b78326b59372d7c198734564f73592b6e59f83613f5326b0e76d47cd1230b987345649bd5a2b278,0x7a61873e01d53236d0e7280b4a0731447cd290f9351185cd15927bb854c8ac3e59256f735976f73592bafdead185a2b27ad64afbfd6b249564adbf15cd1593d,0xe6b27b9ac2e592b6e5f78334564dcbcf0668a3e4da99a230b9a86fcb9ac937ab5937e2b9ac9bec0bbf066a19f2e6b24dead1ac9e0b9f066b26fb02e3c19ac9f4,0x16b26e647833593731fc19ac9b98de0cc40e68ac2e6b24f72c95bdcd6326c6f56b26fc18be0cf26c6e6278330e68ac9b983e0cd64dcc0f06592b6e5ff83359dc1,0x716deac459d6b016223b44615ac93d6b0ad64adeb59363c55ac9e0fffab593c1e3f94034564f588b0ad11937e0d0f067c164dccff066b27899be0cd64dcc9f06,0x1cd64dcd4f066b26e69f833593c6b9f03e79a7cc39890d3e74c79f3142cee622c9dce8d0e7c039c342d281cea11f351879da2185cc4590b9ac6efe7b9881cf82,0x4b9ac6c4f71dab256deb9ac9374b3ead64dd20fae6b26e8f7ec00d185a2b27ad64adbf078f81ac9e356b27ad64f1b83419ac9e2717833593736bc19ac9b9b1e0,0x726e7cf83359373e3c19ac9b9ede0cd64dcf5f066b26e79f8334564ee6b1f2f9ae6b278d73a31167731439861ce1a16940e628476886173111f3232173591daf,0x158c9b1ba62068c2d1593d6b26c6fc1ffe0cd19f345649fde0cd15935ce1ab0b987311649bd58588b2783f7c19ac9b9f9e0cf35677359373efc1988b26e7d781a,0xb59374a7f80668ac9413c1988b2f56b27840bc0d64dd01f0668c459dcd63d5f35cf356773e01cf343aa6121a16940e750b0b988b217359a0b9ac6c4f73116173,0x5d2a312a3e0b256f5ac965ffad64b17fd6b26edeb11615ac058816b1518882c8c3b5926c7ad64b0ffd6b257cfeb592bb7f5ac9577ef56b26ea0fd5ac9ba5bf5,0x2c4a8f351076a30fc2b111da23215acd056b1f0f2b58f3795ac777cad63b3e56b1b056b1bbf2b58dc795ac6bbcad6357f3d6b25a4feb592d1ff5ac967ffa76d4,0x13bcd4579a88ceb521f95a88fcad43fe574685f00bcd0ba8c48685d65e1754f85d45e174c7858a02e8df0ba80b140b9e3d1da9d3cec2d4e3e76a70f3b4a43a6d4,0xb592b07d5ac953feae8c4])
def n49d7_5:=F Wd 789 (Y n49w 805 1024 [0x73ad1a867fad19da2b275ac7cbfad63d5f356951ac968bead185a2b0ad63e5f2b6ac2d1592b0ab46168ac2b58f57cd8d5ac95f7ead64af1f56b278d5ac95aff8,0x73593747fc19ac9ba3de0cd64dd14f0613e19233b46b0768c43e13f5136a1db51d185dd1e16b0176cf858889d8da768db4ee508ad1a9bfcad13b46168858da88,0x1ae6b2552fae622c9543eb9ac0731164a9ff5cc459dcd603988b254efb8331164dd45f066461735926e967833116773580e622c9ba51e06b26e91f81ac9ba41e0,0x78d73592b17d73592b0fd73590b9ac6c4f7359376f7359362b07d73592affd73592af7d7359255cfae688c9563eb9873446173592557fae6b2555fae6b2554f,0x33dcc458b6c6b9f03e7c16173592587fae6223e4464f72c95abdfd73593dcd64ad5e7eb9ac93dcd64ad5e3eb9ac95abbfd735927b9ac95abafd735a27b9ac9b1,0x727726d4d80fd4cd1ac1f3a34f9f03e70d3e6b01cc444f9ca0f98a1cc30e7c039c3439db42d281cc511f38c3ced10c2e621f31039a28f99190b9e37de5cf1bbf,0xb45649585730e68ac9657eb9ac964beb9ac92c5fd73116773580e6207344398a23e6883e6a36fc2e6b217358d89ee6b16ddb5cd64b13f5cd1887cc486acee622,0x27cd290f936a674441da2185ce81cc40e7c1642e6b344adae61cd1592ccfd734564b31f5ced9f3e622cee7747873580e76cf8731039db51f30e688734461730e,0xacee7c167d3b9ac18f7358d8ee6a23f2ec07c3a481d3684c30e76c7871db533a700e763f871db533a221ce501cea1f0ba73c2d281c280e7501cc511f30e6a71f,0xb44617350df9735925a4fae62073b43d64b45f5cd64b41f5cd67d3b9a88fcb9ac0731039a28f9907cd447f85cd42be5cd64967feb98734564b3df5ce8f81f3cd,0xb591bbfee68ac6dffb9873456367fdcd6361fdcd158d7ff7345617350af973591aefee6b1adf9ae68ac969beb988b3b9acfa773580e62073e01cd147cc3936a6,0x1cd63abfdcd1185cd6818f7358e5ff7358e57f7358e3ff73c717fb9a358e17f726d4cd1873451f3446173591b1dd5326b58df7f7358deff726d4d7bfb0e68ac2e,0x9f353679f26a230b9a2327d3b9ac7cffb9881cf82c7cbfb9ac7c7fb9ac7b3fb9ac073111f3230b9ac8f57f7358f4ff7358f3ff73591e5fee6b23b5fdcd63affd,0x73e016940ba33c39cf7e1cc511f34a4])
def n49d7_6:=F Wd 789 (Y n49w 805 1024 [0x14d0e62073cd0e68a2327730e68ac7b7ba6d676943e6285037f73a63d40bfdcc50a01fee7508ad102e68d668ee68d63fbfdcd63edfdcd63ebfd3152f5f6b3e937,0x130cf98a22e69490bff4c33e76cf9f26d4cd1887cf81f3cd3e61cc4869f31113e6369f3b69f3941da50f9d31e7cc507cc511733e6a71f2e6a6ff2e69485cd13e,0x1c9ad469e5cd465e5c9ac39a2a30f2e9b5a8afcb9a2a27f2a6d468c2d14768820530c398a2887cad1a87bf3b935110dff733e6a71f86bfb9a311173537fc33fd,0x1cd4e5e417603f50c54d36b0e7c0398a29a7cbaa64d6a68f2e7c14cfe5cd4c9e5c9ac39dd5ea63f2ec07da98bcb9a97fcb9a973ca61873e01cc514b7e5cd49fe5,0x4b9a27ceb7f9c7cb9cdde5cd139861cc51290b935887cf81f26bcd3e7d83e62073cd44f9d31e7cea0fa48130c39db3e1ced6f0e7c02d281ce98f0bc68731447,0x9f3a6bcf9d33e7ce97f3e74af9f3a4fcef1a7c9a1cc40e6885a50507ce8bf3e74479f3474379f347507ce7ff3e73ef9f39efce618a22e68ce9e5ce73f2e6a72f,0x6c2f0eaffd13e75cf9f3ae3cf9d6fe7ceb6f3e75af9f31039e68da7ceb3f3ec27c393438ed0e740e625b4f9d5de7cea0f3e74f79d36a3a5469526d616205a294,0x2ed0f3e3b6a674a99a3e07cd1d9be7c9b533479a7cc398964f9f3b1fcf987313b07c9a1cd0393587341039f0869f3cc4f9d77e7d77f84c30e746873cd0e70d0b,0x4b7cf86f5f67ceeaf3e773f9f603f53492a18a9a6d6b07cedef3e76e79f268726ba34f9db1e7ced7f3e76af9f3b53cfb01fa9a4950c54d36b0e76af887d5334,0x51192b9f03e70d3e74c79f31422e62073cd4467731164fa5731163d5f5cd63b1f5d36b3e628515ff735157f7345449fdcd1511ff4c33e6288b9a52443fdcd114,0x5e697312c7f2e7467cf361a5ce8c43e79a8973cd1b4b9d1d31e5ce8e95f2e746285dcf3671fee4d79a5cf3512e74621f3a30e76b7e6a232b9d1885cf35773cd,0x419a3592b5f833593c565f0668acee6b3e92b078334564aafe0cd64ad55bc19acfa4a9fe0cd1592a7783603e1d240980ebdfd885ce8f8170734766f97268734,0x726b3e7989f3451734467735a26b9ac95b5cd64d8f1])
def n49d7:=((n49d7_0 ++ (n49d7_1 ++ n49d7_2)) ++ ((n49d7_3 ++ n49d7_4) ++ (n49d7_5 ++ n49d7_6)))
def n49x7:=(I 768 (I 256 (B n49d7_0) (I 256 (B n49d7_1) (B n49d7_2))) (I 512 (I 256 (B n49d7_3) (B n49d7_4)) (I 256 (B n49d7_5) (B n49d7_6))))
def n49d8_0:=F Wd 789 (Y n49w 805 1024 [0xe1754cd64dcb7fae6b26e46d707347d5335937a15cd64dc6cfae6b26fa4ae6b0b9ac9b8c00bf066b26e05781ac9bf003f8335937017c19ac9b807e0cd64dc01f,0xc43e5c76873a04c30e6b01cc40e688731447cd290f9a20f9a9a7cf9a96fcf9a887f0b9a85fcb9ac85cd67d27b9ac2e6b256f73593637ab5937e2b9ac9bec2b9a,0x4b9acfa17358d77cf73592cfff73592b6f56b26fc57359372dfeb9a3e6b26f42b98754cd64df495cd64dc6007f833593703bc19ac2e6b3e937033c1988b3b9a,0xd735937d2035e0cd64df480bf833593704fc198731164dc11f0661cd15937043c19a88fcb93439ac0731039a28f9907cd4d3e7cd4b7e7cd447f85cd42be5cd64,0x7359372dfeb9a3e6b26f42b987359371b3eb98735937d20c019ac9ee6b256deb9ac9be9033f035937e027f0661cd15937ae6b26fa4097c19a2b26e1078335937,0x1cc40e6885a50398a11f30e6883e6a69f3e6a5bf3e6a2bfc2e6b2173503797359f49ee6b256f73585cd64d8dead64df8ae6b26e98d735937d8573585cd64df295,0x337a15cd64dc6cfd2033593712bc19ac2e6b3e937107c19a2e688cee68f9a2326e1cf833a359dcd67d3b9a8afcb9ac1f310f936a63b6a674a99a54d36b0e6b01,0x39a8dbf0b9ac85cd67d0b9ac6c4f73592b7b9ac9bb7b987359363dcd64ac1f7ab5937e2b9ac9ba635cc39ac9bec2b9ac9be52b9ac9b96ff5cd64dc8dae68f9ac,0xcdd31ae6b26f941b3c19ac9b8a3e0c1ce8cfaa6746b26e27f8354cd1ac9b89de0c9acf9a27c9b531db533a54cd1873580e62073451f54cd107cd4d3e7cd4b7e7,0x54a75f568ed64df8ae68f9ac9ba635cd1f35937d857347cd64df295cd4dcb7fae6a6e46d00668ac9b8efe0c9b533461cd1593dcd64adee793637ab5937e2b9ac,0x11fbc19a9e35c9a1ce81cd19f310f9a27cea11734415a205c9b533461cd147cd1185cd682e6be85cd0c67b839a3ea99ac95bdcd1f359363dcd4b05fdcd4f1bd73,0xf73c9b1bd5ac9bf15cd64dd31ae6b26f9423419ac9b957e06b26fc12fe0cd64dc96f066b26e4af830726b45c9ad64dc81f060e746a6e40783073468b9a35937,0x78ae6b26e98d735937d8573585cd64df285bf83359372d7c198734564dcb2f066b27b9ac95b72bfc1988b3b936a669535efec39a2b0b9ac85cd6377f3dcd64ad,0x1ce8d677359f4ee4da99a30e68873a63d1f34461735927baa66b256f73592c5ff7359363dcd64afbf7ab5937])
def n49d8_1:=F Wd 789 (Y n49w 805 1024 [0x439888f9a230b9ac93dcd6173592b7b9ac9b1bd5ac9e32806b26fc1a1e0cd64adb99fe0cd64f73593637317c1aa64d6b26e5df83359372ebc1aa668d64dcb9f,0x419a2b26b936a63b6a674a9afcf61cd6039888f9907cd489f85cd642e6b1daf9ee6b256f73592ae7deb9ac9ba59fb0035937e0f1f066b26e78783311677358,0x7256f5ac9b1bf00cd64dd04f066b26e81f833593740bc19a35935cd6039888f9a230b9ac93dcd64adee6b26c6e9881ac9bf07ff83359373fbc198731164dcfdf,0xb592b5fd73592b07d73592ae7d73592abfd73592a7fd73592a77dc19ac9ba81e0cd64dd2cf066b26e94781a33b4564d536a1db51d185ac05888ed11856b24f5a,0x21cc40e68a3e641f3534f9f353179f352dfe173590b9acfa17358f57cf73592b6c6b9ac9ee6b256b0ff5cd64afbf5cd64af7f5cd64af1f5cd64aebf5cd64f1ae,0x10e68a3e6883e6a69f3e6a67f3e6a5bfc2e6b217359f42e6b1f2f95b5cc39a2b25615cd64b17f5cd64ddb5cc459dcd60f9887c9b531db533a54d80fd4cd187358,0x1ee6b063dcd6399fdcd6363b9ac6effb9ac6bbe6baa64d6b25a4faea99a3592d17d73592cffd73a359dcd67d3b8ed0e740e4da98eda99d2a668c39ac0731039f0,0x61afee68d433fdc9a1ce81cd19f310f9a28b9a23277359a3b935a3e688c2e6b27d3b9ac7cbfb9ac2e6b3e8f7ff7358f57f73585cd67d1e5fee6b1defee6b1daf,0x4f9a27c9a1c9b531db533a54cd1873580e76ff8731039e687344398da882e4d68f9a2269f2e6a63f2e6a5ef2e4d68f9a225bf2e6a30f2b4433b935a86ffb9d1a,0xd4ce8c39dd1e1cd6039db3e1cc444f98da7cc39a36d3e75579f3941da50f9d31e7cc507cea0f98a22e6a74f2e0e7467d533a3538f9754cd1a9bfcb9a521726b,0xe7d2b9a88ffbb0af0ec27c3b03f0ec07c3afcf0e9204c075efe1d7a7874dacf936a668d60f9d1a7ced9f3e4da99a310f9f03e79a7cc39890d3ec27ea64da98ed,0xe6b278833a310b9e6aee79a88cae622])
def n49d8:=(n49d8_0 ++ n49d8_1)
def n49x8:=(I 256 (B n49d8_0) (B n49d8_1))
def n49d9:=F Wd 789 (Y n49w 805 1024 [0x7256d73593637035937e019ac9ba620cd64df600cd64df280cd64dcb7f066b26e4683345cd64de803359371b3c19ac9be9019ac9b8c019ac9b81fe0cd64dc0bf,0x393438ed0e740e68cf9ac1f310f9a28b9a20b9a9a7cb9a96ff3b9ac9dcd67d26b9a])
def n49x9:=(B n49d9)
def n49d10:=F Wd 789 (Y n49w 805 1024 [0x735937])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49L:Lo n49R n49T 11:=by
  have f3:=S n49cfg (nx:=B []) (nl:=0) (Z n49T 2) rfl rfl
  have q3:L n49T 3 n49d3:=(f3 n49d3 (U 2 512 []) (by decide +kernel))
  have e3:5 = n49d3.length:=by decide +kernel
  have f4:=S n49cfg (nx:=n49x3) q3 e3 rfl
  have q4:L n49T 4 n49d4:=(f4 n49d4 (U 1024 51 [0x329b5f29ca6d778727ca327c9e42c96d778725c9b25c9725]) (by decide +kernel))
  have e4:73 = n49d4.length:=by decide +kernel
  have f5:=S n49cfg (nx:=n49x4) q4 e4 rfl
  have q5:L n49T 5 n49d5:=(A (f5 n49d5_0 (Y n49h 805 1024 [0x3a08dbf682331ae77b340199b7ed006b1658031e4c358b2c19286e5832e1ac5968ca465432b087667e333e1d5d59e0cf464c3271e72519382f7250dc9866a10e,0x732717a10e7b5ee5f3cb4bdccaa56623301980cc45c319edc31eb432b1950ca435ad6f5350e43ba9a8721d98d6b5ad6e503420db0739785bf37958ca837290dc,0x352ccc548fcce6a418c31eb2031d4831eb00f4f73317d6c6642f7cc85499cd48f4f75707b523dbbd56f6ef337bb6843b36d0876662336c198dcdb06d83301960,0x1ad6b9f0439b270fce06762f778e0bb4b4b773919d0cec67632619c0ce864a33819c8cdc36b1473607eaa569e33519a0cd06643321528d9f7ee364f4f4f4f6a57,0x22c5adfbf73c088c7fd083e7d8c9f67a0888a43cfc5485fee803f45e821f3e7cfb3e152d0c1fda183f8fed0021d9a8fd4385a1dfcd02a90c31fd567c157f3f15,0xbdef7bdef162c58b162e0f48052293def78b162c5e941568a227c31bc5e8e2268c3fa287bdef7bdf3ea96882a552a954b2c19c0ca772b441a1fda20bbc7f1fcd,0x458bd3469c35f0527bdef7aa54f29149ef7aa55a48290b54ab4b0a85e9c0a55d78575d1a4017fba50fd17a6829254baf0aeba0a4f7949ef7e9434c1a28891b2f,0xff3f0e8e6ae7c2366b987e3f6339672ce59cb39cd833917f339673a80c05db39d3c55299c9fb501d983aeefb35ad6b57cf9f3e7da406f46f429a50d1c147bdef,0x2f9f54aa4cc18e366cef6a235a11b27d4455a50c91266]) (by decide +kernel)) (f5 n49d5_1 (Y n49h 805 1024 [0x1264f7bf630f7b39c9772ee5d9327bf333330f7631b107bf621b7e6724c899132d843dfb006ddf2ec996aa3561a90d4c6a41f782ee0bbad7521aa09246f67ad8,0x1bbd56f6ef3ebdef707370727e7c7ed5c6b21bdd586d03cc9249b203dbddbd6f72e0ebb968d62d9c6cc3671b28d546c83681a90d901e9ebcfd9918bde4c899132,0x1db0368236d1ab873bde591eb036c1a00db06d836d0fb57008c752bdf6a1b580c77d506d036a0c7b483d3ddac1e9e9ec9b50bdefb38d981e9eed20f4fc7e6f5bd,0x2dd946ce3781b7ad81b71adc6b39872a9535ad6948a4daa556ad6d52aa94522935b5ce83aee721d75f1485ebc058b8d9fdfebe2afaafb5d1978d707f5b1ad0,0xc91f2b39ac5ac57bde366fb20bddd75fe7ce641e3cc83c7990f3e6365e37ec03362197bb65dcbb9779a18ccdc6d43239b10d886c6336a1b58d8866cc3601b00,0x5e3bed01ef7bf330fccc259fb6ad402bd7bf680f7bdf9d8315deeec231e3bdf681b18bd6b5ad6b5ad52aa95e0e6ad3daa51cf5ad6b5ad6b5274407bac03d25e3,0xece1bcc46cc3650e8ecd9066235e1ae8d9c37980d986c833017bbde62]) (by decide +kernel)))
  have e5:501 = n49d5.length:=by decide +kernel
  have f6:=S n49cfg (nx:=n49x5) q5 e5 rfl
  have q6:L n49T 6 n49d6:=(A (A (f6 n49d6_0 (G 2595 n49g (Y n49j 805 4096 [0x1929239d281a1087346539932ada1ce1d02feff4e6c902cd99ebd084210246da839627aa4ca0994932b2f37ccc9c99517b4006e3262f5b19297b42d386235d497,0x193933a233f270eeed9a3193ff3e68e751b19b94032526604d04a06a191a113a63dce949d3908f449381c0e02df8d9e2351a35bc46da4ad100cb8a06865e7f92,0x1ee359a0908d30ff7fa6924d2cf7348269446b1accc8f73272b86685b9f211b6e7f57ee35cfc9c9c98d73f27a19a91761ee1ecf99a1332266c759f93939393,0x193ff3e67a51b6cab2c95de1d29796a57d100ce0a06a1919e19767a049212bda7485065c4ce0ea11d713b321ad9991ee6905b6e4fafffc39b34626724ce899b9,0xa57d0874e5e23749399b993f95fcafa19f125a2e176843b0275e482e74c45c1818cd4a57b49abeafabc9de06442108a99e237b8d62f69d794af69ea99f9399c9,0x3c0468d6f11a842106667b994133b2d9a516db9fd5db6cd1c99f1ee67a4cfc8d66844234d265e4cf0ea11d893b421b3f2733a327fe7ccfc8b85c2e3b0327956,0x3dd1bddb1b4ab2cb2da49cd0cc9ccb0b943434424969e0527171db993e848ed084faf425191ba201a014032626626494a210835cab13ffd61ae559084209c0,0x5014ca80874939a6193cf9a699561af4210f54e929e895b678d67aa6dee7a84d2cf00f20868d8f18970363c425c1a49e000c34cd4ab511df18b4939a29939969,0x1ee83e4cc49a817ad94e027f70cc09a893522f6829c06edcb46b9feedb6dbceed8d6f11a8d468d6f2adddcd389a796ccbc85de6468125081075407265c42ef323,0x166bcf5dcf1af9d67f5dcf1af135c21ccccf73292f36f776cd74f778cf3602f19f5f3c5974a3c664758a3dfbdddb35c26799e67e86857cf165d28f23e9708451e,0x163265294e602157847d19a935425966a64b3552f20b2e56f1683c5e298cd0ea6545ee8b4ccb40d7899fb8cf7b40d80e819f5f7363294789ab0d50b3d7ffffe6c,0x1dda9b1936b2f0d60d46ae6f3613549eabd2fdf380bebe25cd58bc539b0936a2b8f6807d404a8d44cd8eba06aa536d0d0d0d0d0d4d7cffa1a06c0740cfd033ebe,0x1d4b3643ac9d94f25d1c4b7aa5fc825c352e6a679968e06d483356a6d04dc0a3794823abc36726de51b8eaf3536426dc51b8f346f3fbc36626da5b94d949b61,0x6d47f9b09035428f86d423c94782825a2e17e8ee46b46a3b1811ccebcd1cca3b94843af70b533a26d07536728e24ce49a61d4d989b19d4ce09a61ee6ca7b99b9,0xe7017d7c4b99d97bbc647a9b49dddd2e8fa5e5acffffeda1f623c9e769208de6c63572c635626b0799ac96318c42228631b5fff241bb647d88f059aa19ddb6db,0xf736436a41179dcd88a41133e3a96ca36e21b3edb11fcea5a5c352e16a67e4dc0ea6de51fc99e934d3a9b6936b3a99e134d3dcdb0f7a8d64d5dff36a3acfeba6,0xac6847bbc5f736b26a47769bbea5a5db4bb9db1ad1b6425dfa421ef6a4213413dcb36326a25eeedbcdb7aa5db34026b44b36226a05b6d2e90252edb2887bde5,0x7b92940092bbfe5033ddb6db3483ddb34e3dcd70f736626ce4d90f736326d0739b09ee6b8771af1efb8d50a5e26aea9a86c25ed4b12b7e4ee6b67bebc0956596,0xa21f34b3af76cd28f76cd3cf735d3dccac9b49e7b8db8f736d26de4dac9b81d4da89b619919b51eea267bfe5143f9460eafa3586f030dd4d24ead9b299919b09,0x10e7f7f1ec3fa7005ec0534f4fea7d4fa9f53ea73b53b45ff7fadcdf8d46e84379353ff3fbfd78df0bdd4fa9f53ea7d4fa9f53be1243127ffff2f293f276a21f,0x153ff4dccbd7c1bc1be3fa8421140da8421084851fd77fd7753c9dfebbfe9c7f7fa71fdfebb4ffeff7faa737a353fbfdfea10817b7fb69b914ae801c371295ed,0xdf13938f6991aca5e712e6ea670b9c48726e84e049c113837225ca59659ba92ffaf1bc92cb4512f212978dc4ca6ee65be1ebe1ebe1ebe039ba1fe9bb1fecbfd,0x29ffdfed437f284233098b4b4ffeff4bf25965b679b9137b2f4396566e24df4bd0ed959b992cb9c9c382338ee734c8fc52f389737728e8506ec4dcc9659c099c,0x270a463fa5773c53dea9c766f47cbca71da5f4d3870073ce790f237a353c8790f2097d34e1bf137d2c646f84decebfdfeff53326e973772974e32977697a998,0x270e61d6c7fc54f9d000e84211e4c8e987847568fc8ab561472391c8efb7de608f2b95a0d9770f58cd0976bdac8e472391c8f013b11e03842f694f6951d69c19,0x74c1b5046a8c9d55aa8703955aa9c59fcca09c4938f3f993938a271c752f6bf07e0fc1f83dade2cb2ed4374f87d98c13099bda86fd0984cc4da271077bc9b387,0x6abc608d55327554e30ea71a4ca8d47144e34ba5c1ca12e0b82e0b89531ca99531705972d578ddaabc6c2ab55329351c4938c351707244b82e0b839527204b8,0xaae1684e96ebaedd8cacd555aad56ab980557fcd3923fa1ddc01c890072861c00cf39325c3add3ce4cba5c3c5c738cf2abc6ecdef2e2a38b27226a2e34c1b55,0x99e6791c8e473468d1a23e88065e7fa81a46bb715640c265c7ba0591ace6499698777e019610a1fd1518c7ce58a03886463899b3108166788d3d62f29578f366,0x10639f2e99e7764cf33ec28ee90f54721e8b8d6786484212dd9eb2c73c654f95659ba7a338d673a7439b3a1100944afeff56596a2da4a39c2076b38d7a9965947,0x277a58cb440c73a23dce8cf7383274075fff24357eff9cd13a4275c74c53b3281a8647684239f3a8bff75f5ffa7887fbfdfe8b837f7fa0c77e5dc5744ceccf3e,0x1dcf2221ce92a4eb0fe403bd27564ea48d677a5d3a9235b1911c8e472391c8e7c6799e7524ea891ceb091c8ff91fb68425d66799e6799e77479ee539475046b,0x1fe9e093c229b0570ec7ce93a6533532aa7bd86a4c1334271448ffd3c221eab0ec7ce92e74147564f04e733327124ea0ff4f08bd5579114e749626644ea4ff536,0x4cd89d51])) (by decide +kernel)) (A (f6 n49d6_1 (G 2595 n49g (Y n49j 805 4096 [0x75fea54133b275a75ce94e503439d3a1ce1210875c5035ffbfdd0ec4ac0d6adb3d2989cd912feff4064afeff743c8369cb90ef2469c4a426705b4a22b9f5eac0,0x4ed8e98b990164ae421da940d0ed8e87704891e48422449d1e247115d2449da93432e500922ca5f2461d5f42201d9140946b384274256bc55589facb0aab19e1,0x91f02391dd896b91fb0be047e75d24b73105ee77258c8e78f3d5a56b2e171d00d1ceafddb798bdff773462dc39b3453ddbe31dc13442e5049238382493212549,0x5276ea89a246b3ba2e8d67784f1ca571aceec8d677458c8cf3bc267ba679f19e2e78045e91a34688f608e4733ccf596585582391e5588f608e4723bb811c8e47,0x71dd2e2c3b0e1373af732a1e80d7167e749cb3c060fff603bc3fd3bb2427ead2b57c04210825afa10ef88b9f67e4e4e4fb9c593b93bb3bd55793489707747767,0x19561706937d788d46ab4ad2b4ad2b4ad2b561658e7c9e01593a0acad2b4979565854b10bba470f83c54e7ca2953787b9e47141f15dc1cadecb86e47dd9d1b0e,0x3b3d65a220c7c63e4dae58b425a81706062236d788db5025afae0d6cab286158edcca2e0c0d268de060cf0e60ce4e40a08603bf39d7fb9a49efa9a419c87779c,0xff7fb27272727272ac25aed593cfc9c5c417dac5c1908fe4e4e8b3f27fd7ddaf81ea77c65585c1a7c5cf1f5e234ebca102ffdfec9a36d938bad2523fbfdd1025,0x134b3de1c69461dde7273f3be36acb7f7fb268dd419e68412feff488db64e2e8eea9e393c03fd3c63fd12fe896b8303034a8a8bff7fa446d15e23507606d1706,0x39846bea36fbef0606b78d8360c1818f24cbc6c1b07268de31eeabd5a5695a5695acc26255965aabefbff66acb7e96fbefbef5965b4125695a0a989f9393cc77,0x6fbef210843d3281159e51fc7d650343ec2166d093f9b306b29658365bef5826d20842120cd3cd32df7859b33d72a1663cd279c4811e798af423c2031b651793,0x1cc4a0d400b31a6108f4cff61a7d645cfe0c9e7cfe4c567947f6734c2117fde70ccaf3d6355f7df7de421081669736fbefbefbc84255a52ad57de7a4654d2a692,0xbc069f6134d35050fede0d0ccaf23079b6fecd5965a2b47b3dc2656bd68f47bb65c2551b6f3d2327d0f34e842031e9940d0f5ca0492c8f6563cd3a23d1cdbef,0x4f8cc9c9c9a01ed94096a3dc243e8292064f2ad1d3f27272f1ac11f117891a457588b2cb7eb656d6d32965965afbd95686b2965b36abf366cdbffb3d73fd9a69,0xd47b46f3e935719f0193cf4f94cf658e9f3e332727c614a7b0569ecba3ad55f7df7df7acb2cb4273d9eb6a5aafbefbefbefbef3df309ac863e23279ecf658e9f,0x742499f5140251b43d827964f40e84210332cc79e42d12a89fc1cc719e61fc132a139ecf638f64ec7e7a7ce67bc6b9c67c278cf749ef19e9f319e851d51f21,0x3571b06c1adc67e05839ecf78e7e4e4f4125970fbc8bb47d93934c0bb307da743ee3a3ec9f30472391d5a3f22ad5851d302a191de237b3c60c8e4793e39e79,0x350f67da4fd4a34fd08ae71c0dcd88f511f078a9cf58fcc91f71d1edee7d8e33f42477d8ac547e64554f047a9f742ae360d5a56b8cfc4b073d9eebebeb9ec9,0x5e661313e7ea67cfd8d8d0aaf56afbf30989565965695a95953d227e2655309846c47e84fc08f67de4fdcab4ad05bd3047bde0fb89fb1befd2abef4c2d51f99,0x249e832859177dcaa144f8ca84994f88a841d2a5454f849f813e0328b83034fc9e7a0ca1245de1ef995420f19e618994e57163e106e824b660fdcbed31272798,0x32727277c983034a2f2727262e31f78a125e472d91caa1054349f793ee27aa6d3d430cfb4e964ecc1b9836afecfe0ff6106a859d61350a309e2e76a7e2651706,0x1434a2f3e2e46bc8c5de4aa1a6fbef596a9f642108422cb719fa194fcce72107e464f3f272ac8d468721255a8b2ecf3d63a0949e4e4dab2727a094fc9c9b564fa,0x1fe9c3908c31f3fc3fd4012118fecff5008c737bd21db3cfe8c3ad8231ff98728f306d57de1a11fc9fec20dcd820d3ef369f710d3ed36df783033c8e550d3de5,0x1d738f30f7d4f30ebabce368027bc3bba8d470eee94a4fe8eafabeafdd4e7fa4fece74cc8f28f7ce8725293ca3ac3a518fdb7ea753b6de77f7fbfdfedf08066f8,0x73b3b5956ee5965eac5edf7df7e08c7ec8d92d7df7872f596ecee4c5ea102ca06881a7f39a280a421af8ce64bd6c6fb6bee81338b8398351b0b31cb97bbb64,0x5deb71ea9b948a6b0688e68d07eb707dda1101028c92061f94075f1531fd140c37ffb0ac2a73a4e70ca81065631014b19010a039e6812440411b9d9ca3519cd9,0xa07979da071979bb4dc2b2e3b])) (by decide +kernel)) (f6 n49d6_2 (G 2595 n49g (Y n49j 805 4096 [0x125129bab0bf2555848a804103aa07940e2035ea7d4dba0796e9fcd81d038856fcd85df69e0b4ae08c7ed6bc23aeba0ba6e44ee8ef71e0e1c95659640e32a081,0x1cee84c1d050da84673741339d2b741232ee0984cdd0841436b7420894fce149f2899e136e3742165bb2089bf36ac2fea0bf55ea02d4082453ea6d4c80c65aaf,0x5bacb542a559659054ca9ba5d78ecebc661639e2c6a0b14ffe165afbef5965bb608d92d7df7acb2ddb051d05088b48d2104ca091421084394e53959c84673c26,0xf335d5e709e9c2d8a5b5ed7d4fa9b25fcccdcdcd58e2d796a3e5961aead2bdbb1084b4b21202cb2fa2cb2f3b3bb20a9414d82c8d95eb76414d82c8460b76b65,0x5d4112e9cf9250b494094315e795826b9744a7df73aa7734f3de1dddb6cd38f76e1ddd068c3bbf9095064a101d2aa41835776db6d05cf76efaf95f2abd8d976b,0xec7f63e832763e83a763fa99e6799e6799ec0faa0d975e3a422d9d418cf54ea775438868306d28eae3a742494f694a701c7b8740428694ceb01c684645e57d,0x3c7cd07cf76308451e3a33dd074a10938528e45bf201be43c808776db4b86f1f7484352111abba0f9ef7dfafea7fe4d074e95ce7ce88ebc683c43ec7f63fb1f,0x5d9c487338ed4e74c75606b1840e18a399d7cece0d1010120d6531078a38141c2906402391482210d674e51c48d69044e949e891ac6b4843cce909e89d46b,0x14ac39d2b0c725690e5429a1310e6e446284c4381cbdd93db8dc4a2997bacc49ff4a2281a8649504b88e6f7fdfee892e5254a4e94242c676708d9c9c9c9c42129,0xa2116322f54da712ccce3d389b57c7085250b0870381c5c0e172485a50b88710bc9c54856420e8545703a1417509cd0f43bc6e45148bc1d2b4859e3b577b9e,0x14db53a93aa6daa6c9b26c88658c9364db5ddaa5b1d71ebeafabeb64bc21ce68667bdf7df2b6db4b43de7ebe25f923d289b26c866536ee7507bbddd364d936,0x3d75d21b9a90e0df78ba1b17af843b37c795c3f487a43b8378dcf00c0c23f2bf95c5faeadddaffbbf0fd7e2fa8bf5d6611a89851a8dcc6bfffffffa6c9b21b1,0xff8f389b26c97c536af88e4743a247d56ec4723ea4777affffe870750e8bc5188a5c14373aa2a8b243a2e14b6297a50988ba1c917cc3d9802a6eb31d75d752b,0xea4723a5f923d288747bd57dffffffffa1c90f6a1c14363deabefbff4b9355f14a5294a5294a21b94b929745364d90eca6da9d51d5364d9364683dbb057fa5c1,0x82a0a960aa1e1ef55f7dffd294a5294a5294a168786ad4eaceaf168ba7b76e39c4bb339380a82b5f57d5f2d7dfb82cd9b36086c7bd57df7fffd7caf89746be6e,0x71d0d0eaf128f2609c7d5e2e3234f025f7251e6ef84ef287a7bdf7dea7fffbef4bf356bd7487a43ea75875e8e20a2f1eddb8f54bd3fce4e02a97c4159ce815b6,0x16526510ded4a5e88250cceb55f7b69886fbefa513d4a601a50e30d55efea7a12f5e4353af19e4c338f9d3ccd297a2014363ad57deda611aafbefbe2f8dcf7f6a,0x7b7621ed57a5ead35497abbe3d497dd7de9986aec6e64b2efaad55e4412f21f978b2c35334bc1a9964353e8bc679b992cb2f7719e4402f21f12cbdc1a99a5e0d,0x163427e377749abc13e7aab1fdef8cf33febaedd9debfff9d3bcae24cabe4d5275a7f556ab55aaf8ed05fb3483883980e907107301d08838bd2cbdc43d4d0243d,0x387b87b87a2a1a2a914c96de8a66fd6a67fffffffd297a27943c3ad57dedeb4a5294a5294a73dc89c50e4a2c1dc89a50e0a789dc89650dcbb4d62984452319,0x1d6a15cefd6f4642ceabefbefe68c045323d5afffd57a2f943a3ad5fb3d7fffffc324c3d787cc2630be0bbe3509f8cf7f4534f23fc353a9c522a16dbcec3dc3d,0x43a2412d11cbb0ef1378a62907e515f8ad51dbb76ddafffd297a269eaabefa52944ccb309ac6abefdd4a529984f5398a50e34d55efea7a1e7575d75dafbef,0x1bde42b2f08d1a85250a8a13944e288e4b4c261128a26908c89e7044028cc50a0e1522710fd557a2c1eba4c262fbefbe55964493d74f30ebb1c4a8ae50f8a329,0x298ed7df7f5690986844633d76d7d0b4672256cff903ea7785345627f65154a2794df29ec6a44ab2cb2c8c274d98b7b557df7de89565964602b662ded7df7de8,0x16e99e79f7c9a6ea5e380d353289456eced949c25e6526f94cd2f19e6799e6ea516cc70b2f6d34bba97769984dd0f19380a65137424a27014c9356955f7bdae8,0x52f525ef769f24dd8d56aa9c25380a7c13762ec35384a7b9b4bbef7e97ab5e5f6befbf65b87a45190d4c6976bb250b44b3d76766799e6799e67ff5df27761bd8,0x21af0993e8898cf7917c9bb954cd50a249aafbd8caba48c91bb5f7df26c70532d120bc88e4b2d16cbcecb46921fae9130acb763845a28bc5164a31144328d06a,0xa7b90d4f638e67d297a33143b3ad57de984c6a9e275feabc2bbef4f537df150568ce7fb9d3c8a7a1ce9dc53bcec8bdd33bb4b2efaad55e44d3d76761af06a701,0x48ff8b163e8d0e9b307142d02abd5aa95a56aa56aaec15ab41585615856ad7013e48d94f8f2d1bc1568de4ab48d26f0af8c6aa5198a6c8ca7b056ca793e8bcca,0x48e31fc7])) (by decide +kernel)))) (A (f6 n49d6_3 (G 2595 n49g (Y n49j 805 4096 [0x2ed4409ab14fc29fc543cda89243f489052e121f19393eb366cc1c44721735a2b7afbefbefbef43227ac4267941c4462f07083ee091d484cdef3e8f6f7bde7,0x1994d67d1d8c9c9f59d9dfffffe1c44e2860772269dc8985e41ca29ddba89652f8d5ca5f674fc285a4244029fa73bb4be53a8910a25f3b5112ed0344a24a27e9,0xf753a3694552a746c28a858c8c0c381d14c8703a291b6559e09e08b4af2717228193cfc9968d664ef14ef14f3e8fc52ba0072a45121d060a279ce6b05e6af35,0x108d58a8115072a2e5164a8095162a005450a02151a5f545494a2653fcbba83a2c1eaabefbef8372387fa51b4e7e6ef3a7f1f292e1004572976e1158dbf82c5,0xc50cea04536a8bfe653939389fe67254d3938f221950539d404eaa06755002eeba0292f5fceb8ea596970d256af328b9c45b338f168b45414a8c9d540ca8c1,0x2f6b9c974073a8b85dae72c4491e4891d813af2248f24498c6238963237947328dc51dcf347f3cd2b9ea9b563d6280c5647a3a9ea9b52b9ea1706a745c211ab9,0x1fff8ad190c084632173507216735839d188920c6a309635180bd6973b7517cf495d1f0bc5c2a8e05ee6f07e35178a2e9cf2795018ca8d2f447b242033c8114,0x1516288454648d9454eaa307551425e97aa244d64a889cea1e50c4848825440a17909100e751039d2e121f94b8487c6a783d57df7df7df6dafe8106d2418cfe1f,0x7264c832acb24014662ded55f7df7dfa6abbe3d497bef4c83576636c0d2e81252ff9d89d4b2d9497d544ceac08d64b9433a8b923d45ce4e4e4e3b388865464e7,0xf1ea4a9f93ee9027beaf18cbb4b2cb77c6e8b2cb76f1ab4b2e5655678b2d94f383e76ec9200df7ab4ad55d9e257809f646ca7c796b645ea5dd4bd4ed3ecda697,0xd5a5c574be9bb9da1eef165f76dbcd752e847c9ced9214db6a48307dedefa6d3773b33ddeeedb79a97eedbc5969024ec8a4292f4cca25128438fbf284ab78ed,0x1ae3448e242125a9692f903449232b6a555c2a35f7df7df7df7a4494be9ed1b451c3bb9fd1cfa254917ce910580b8ec3bb99f9de2cb8e6156ed2f6a4312cbdc23,0x7beac04953dce38b0125cf7c342108426b0eef836c54cf77d084211260acde08027fa83474494293c4b82e0b8ded47736929567742110122ca062e2e89266b8,0x14a63a10894050254892da061248a8165288b6db692a7b88e1dabeaedb6db6da0514a03ab9ad949f2da4a14a335c25f6aedb7abc9c9c9c9bcee93e7beb99924a1,0x526cf76e1d3d9ef7ccca4a49b6db49a3df576c2b0af576d66db6d264f7d1b87779ecf5bd0842778777bf38da54a4293048421168777d5cbe17c2f9a20612135,0xe5e20b9b7f72512b37f7a1084ee9567be1fac95442d2db0be42121ddf0be81a52a0b6da4b1ee71e529cc3bbe0db784949776dbd1284f7c1b9292926db6d270f7,0x67c4f82f05bb2151427295c5ba5714da353c1ddf76ff5c76f957375242632b23b1adf9da9ba456e0e25d36ce998d14c6bb6ad378d38d7711c03cb3f73e50d343,0x28647a6ec4b13cdb53a9e0200a527d2c4b367a07400fd3cb3b78397a1081fa4ae3cd1be57f2bf4df0712c0b4c92bca161c7bd0a4a159428296049412b8a579])) (by decide +kernel)) (A (f6 n49d6_4 (G 2595 n49g (Y n49j 805 4096 [0x3ba73726c9b1dd1d7724e49dae9927267911d42a09687ba599fca2a7f28c94d9369c4b2379dc9d5e2fbe9927267149d5f3193d83b07557def237b4b54a580bef,0x2705eab5eb137ea8f1389ce3a7785390a4e25077a1942d77ad0f59388b5454e3b48d374ffdba7ce3a77660789389405f76b54a54db3287356abb4393274bd29c,0x91c8efafbd88e472391c8e971550a1e8aa7494b8a2391c8e471e47239a95c72391c8e472391c8f48d1a4092929f13e31e5593a0cab2dc64723adff62391d2bee,0x9a6331fb409747ba5b1fca2c7f6a9727ba5b1fca0248e472391c5c47238561582a0a82a0ae9b73b2391e191c8e4723e3c1a682c28fa105234472391d0e891f5,0x172bf8fde1d8fdc8e474bf247ee77a7bbddf523e19bc0ee97a43e844bc2472382af07e81505415c015efa82bdd2eca8fd754a5a5287ebae8d070381ced1cb62ef,0x52d4ebc67af11fe6b85308fe4a266125132892899252d892898261dd9bfeeea9551190754c1cc64f26012ce4097191df8f0efedcb3e3f60ad3cceaef27816de,0xa6312cb2cde8965caeee306ee0ddc1bbaa2629f2f2dc1b55fb9b35d29885b2513309c91aaa659aa871220d5532cb4c92ccb4c930cc3b1e1ce5fd3913552f3ee,0x17d7dd34387a101778ad4b2e1c383b40596c197fc7f1fc7f1cf6f3e29ee3a81f8fae379830ec1d71a4fbebd3f5181fae9277637a297a9e57d4e317e41a98e5e,0x407cf1f540466987965e767174d3be2d5f2f22334d618d57d7de6fa24537edd61bd86e9d69d69d69d76354d43a8fa56bb23fe1fa7671dbb1c2699be1ebfa699,0x39d9d380857517167d477a6a9767fb9c532f0dcb282cf2f57aa62a729feff4becb5d4cc1f558edd6bc76e1faa8f26a97e898b1360262c4cf099e2c4c96e43acf,0x1fc89dfd75dbb2e3354d42d5c5e77e9934ce7672731ceced2b4acff9869da7a768b9da9da9daa530a922d423eab8ed8ab474b41cfacf2e7f451df5ea9cf163847,0x52ba04623eddb511b54b2fabc1f882d407fb5569eefcd78a6b1fce50d55380d56572bc74e038fdb39077f4e4cd55ebd08bfac709c3d2341e94aebf7f16b78b,0x195038cab26c9633a79038caf0573607e9de2a6c1e8e0e3aec1d11ccad67a517be1a21c3ec9715ba1e8258af0d24648db9e2cba46927739f13e3b223195bdfa57,0x50291a841a2cbec8a245076f2b0f6a10879627f4c89c6564a258108c96252bca261dd61df5d17875d83f58b8a8925360e9b1715232466f63171503c87448258a,0x687ab5ad6b5dac6ecb646fc5e77bdd4c6a2559648c91bb1be9a914ccad3f65e0cdf0bc1cdecd48a4656f752add745879773c1fab097bd2e1fa42281b45d0f2d,0x5be4c36dcfc4236491923765cdc97458348d25ea2cb2cb2cb6e9fd76a4b926dc3c442050a1fae9da3012d74e52ebbec5de0f8507f9edd058b1a29fbbcdfcb75c,0xbc06bb0769d6e1aeec8bd4bec8bd32f697c13609f1f5f7f5d83f5d3b380606ed2b2aeeab4f05afecf0ecfc4a731bc34e035e38380d761ab17d9db2ad36ee8d9d,0x15acbe82f654cfd091f991d3649f9941436b7b51610845895473f2361e589fbd3efbfac709cb4f653bebb44c86c9ef183c4a9df94d728d746dd9e1d3802f0eb7,0x46cef5d75d742a1c3b12d897434343425769ef06bb1374f1b71a9eec6cdd3c6c89577c60d756ec596fd2e1c31309bb318c6438626130984c596b597d053e2cb,0x16eed3e245f228b2c2b0acbea7c4f89f13e2eb3e653bd766318c674144c2613098b2f3b38b2e1c3130984c266319d05eca991c8e2991ea14f12be5f80fee374f,0x37e9aa4bcb8e84fbf4da6aa55bb2c97349f7df7add962ce2f6fc60d761aec35df5d9d99e5965f90f205a0d94ff20293c3ced379da5c9da9da76eca86bb0e1c3,0x5bba7804bbd3cb402a0a82a0ab0d55f9ceaed0ed4e22ddda5e50f573d96caf4802e525d17de8c25ca0ac2bd32cb02a0a82a0ab796a6e8c074d56cb4d54a97,0xdf17c5f17c165bbe317d165da5965eee317d5d67c7cf165965a79f165965f5d8b2cb4f4fe7d44f78b8e14d9317d76b4b2cb2cbe8fb0c2fbc6cef5d9daf96a721,0x1ceced0d0d0d02391c8f50a882dfa1a0472391d39cd511f998b9d57e767686849a3194e53a634919233c4abc596b5c4e26596b3f8c5ad7e5e4596ef8d832ba,0x25e68984c15fecd4be9a1a5c525f4c9d274ca3ac97d369b4d525ef4bca97d369b434342cbda5f4d525ef4bca97befd0d0d0b2f70d2f169a1df0f3b39190a731,0x14f82261327b94b8226130984c261309bf0ac2bd500ca011d7ffead4f04eb7d4ea70553d8ea0aebf82a0a82a0a82a0a82af169de4baad55dc2af4f0ac2b0aa771,0x37dff9af94f13ffe264f92261327d1])) (by decide +kernel)) (f6 n49d6_5 (G 2595 n49g (Y n49j 805 4096 [0x9a4d729847726b1efb92e8eafba04deefd47ec27163e8d60b982e1f8d83a9e2f753602f6a9ea6ad4f08ea9e85e2cb3953527d17aaaf7f55c7eddbb76eddbb67,0x1dc234c82ec3a6f90915080674de2f26e94dc3131926d9d5368db2b7d6a50739ef3613f9408b6db6da5614fc3dcd84a611ee97275af6393f8de9b25360a62995,0x3a24799452471782afa481945c18185c2ea1241a4d234cb3ea105d99e9c04225057ee11a66138129fe4cf4ca399b2512af9b290b36a4ad6fbce04f904c9357e,0xf033c421aa73c32167cd9f72679c3d01bb4805f5a48632834f7450b3a125c5945d428ba9c24b2fc8790bef169fa735334965fe012a4515afa01082884491345,0xdf7de425a1a0cdf39e394e421aa33c621aa73c528ec68a248ea75a2e9f2828ed2761b51d0da2938cb836ee0d388b7707ad16515ad17f5b4953accba4fbee70d,0xac9ce767df7c9fec66a2f6fec807e76767409cc71717fe76da2729eada2f9041bc0ed7d7d7d7d963fa4fa869152e29084d4da9b450c24d4c2f8aa753a9c4b5ef,0x1b6e6cde6a9d265fdaa8f865596aaf92596596b91dc8d3b4db68cdf7308d7d7d47b2a1669afb9859f5f5f5f51e8a8517db2749494949274140bd8d47928f065,0x543cf736a29887bd57ee4b43ade6d47f28b94c6298a6d34d03dc2fd81b49aaab556030180c00bf66df606bfb00cf6037776c9b3f6516d63166319ddb62751,0x39f72671c3dcb8b2ce2fbca205334965d5581855fafb4f04cc27045ca06799e9965807044cf4ca203f66df36c2166d42d6abeffc7045324d5f9dc1320b6da569,0xe9b4d9af28912f0d306b3acf20ebe5e4c0b3e641a679])) (by decide +kernel)))))
  have e6:1462 = n49d6.length:=by decide +kernel
  have f7:=S n49cfg (nx:=n49x6) q6 e6 rfl
  have q7:L n49T 7 n49d7:=(A (A (f7 n49d7_0 (GX 2595 n49m (Y n49a 805 4096 [0x5a14654d79fcb4ce7d6b415607b4f50002afe6ac8242e99cbf9d5292ba4b9497269fa1b536480f7255979ae6051b9573db39af72c5d192b46f872f7fd4e1b71,0xd0a14380c3428704136563182f656381868503857dc1c997310cb1d84cbdd0a018862812ffe20e90399feb43997b32d60ea2a0431503582656ed1b2d882c23a,0xc62d0308c230da2d025a22832c666ed7f0a140d31cea140434f60a14b0a3976c74456f956210487e4eb1bbcbbf5424cab4e6dba3a76cb2cb00dd428096681a6b,0x1150599a433316656c51a9314018997310cb5f799db10ce9a12672fff184221a234a2f32b60b00fa50adffd4526c285ed05591712280ef428462850c714280809,0x2544c4f0682de0ce18a4290a4dc66cdb8cfdb719a3bf2a68accd59534064fa4fa4fb3854f3e6c330740434a6664c4342734a694d29c219eb33c621a1b33e6d9,0xc51df4f918f78c0a34962f01847470c62723239d61291075ef659de666c4c70f934b73a722ef7d083a6a5d239dedc2890dbe5d5474a290a4290a4666c5214852,0x1019bb5f4283e528bdf4a34bffa894b611465ecce9817c236c75e290380c39841140274e9c8cee77c25230be631ef60178a40c711804500e1f87e1d199f0ea229,0x50bcab2c4d5765828cc18bc061424e95d847467cf8011ada94099cd799eb04514285fce9d3a74e04e9d391a9cef86e586cb0cf1817c98b925498e9b80cbd99db,0x51adc6119dc508f0f8083a4dd6f9a1411c194c61cba74cf60e9580e1751bddcbb8d059a5b46e7700d23d36851a031780c3de2ce9d3a70a74cd29391b1ceb2c,0xcef86e586cb285014a86388c50e14285a231417c5484d1dc07ef4a6b658eaf8a979a33070187becb01601f2be2a5e684c18e07409d3a74e2246a6be8c239b,0xbe57aa580a069ce8508a287bd2b140c2551d5958c60ba1b4496630290c514285fec2535b2cb11d1ec5965979975658bcd0d8228a142fe74e9d3a74e9d3a7239b,0x83f65f26005299cca649a8306abe4c2f4cd60c914660c5a02a850ef43d9658ec62723cb9d6192fb8b2c54b2cef1481caa850cc20b08a74e9c8f0e77c32461,0x995bb0132797192b2d2c5544dd608a4910225508605056032c665cb996043ea24cc6a4c1c1b381bace9c9bae70aa8a96ed98e04ce60f7bc054547361b2c01a8b,0x1780e21c4c9f86c7d4abcbd4d702c0bae08043566bd519ab4b32f66b0d92f930bc1922e36c51a665cccb58a6acc5eb1aa3ac1a9b3557e8d5d9fe5e47afb35075,0x9bfb35b656683354c9cb32ac9524f1c9b2a72ece9129e734cf6e5946a93773cbd641816458162dba770cb859615582656e2e573c2c3a4657d0fb97205826e4d6,0x4caa4adfe7f3f9fc34f87a4d678c46c4cfb1497cbc8b8c9e662c4875cf5edf47e2646d2f162c58b162cf56219e65ca64c74c662cafa2a6eeca9aeb3a4dc19933,0x26cadd783eab1b433cc99d6f2f23fc8ff23fc8c6ef23636e9b2356ff3d193cd999ffc36067f91b53f2fe75aa13db058967ce9977debbcabf93677fa4cfe7f9fc,0x1b2c03b619ab2a6c0eab7494ca19e6d6e6261b33aadd25f47fa3b1cfb2a2532773cad7b06cc8f2a76334677f56065b8ec76f4c84b615fd661b8597a64e999b78,0xa1223dc7b84aecbf4f700e9787674ef2f2bf35f77e700fa52a43c655a0964a73846eb7ef6436232236c81acdba0b2c7674ef2f214413ef94650826cb2cb2cb2c,0x19d38f9d3a7026bcccad82714cdbd83d62b7f8b11f7fae36d61627226d8d136e686fafd38d68babe2aaec5658b6bd23c0a4791900643f4e09a1a5416767073af4,0x12a7993cc9d03a54744ca9d133a4ea19cfb2a6e6ca9b9337466e0fd1babf55cdb1b239366a6cdc5cb366dc0db19514a9d0b3a76cc8cac9665725b334392d6acf,0xafc6e35cb9e797b3630fb9df5d3e03903232c8c9b3b66d7e8cc9e197bdb43c3363b8b232ca28b414ba65cf03377c1d3a3664ea5999519b33b9ad33596749b1b,0xc966b655b279b36af256cd6ed9363bba670de955ab1f56360654ec740db8ec763796d8de9b63776776ce9b6b7504d991cb365c3f073c1cf073187628b13d7358,0x13507c0a9c1b2b66fa64f326f0eb06e2cdedf02b2c57d1c73f3b3ab033a3002030163d80d51b66c6f0cee85b1b6b6c54ce595cf4ab62a742db9ca7b66d25b3373,0x1f23ecb0cf599e3b0e15d9a9a933517c1d3856e8a9e9e64de5d60dc99be33706e9beb77d1c7beb33cbf4cf2fd321b3e02c8301e9b9e28ced99d314e118ae9a93,0x12b25b33eb8bb44b6b867f9791e7da995b32a763a70cdd78343667cde0e19bc581bd3ac1bab74dfdba6e8ce05fa3906cf4eb0256797e99e589591189564580ff2,0x9bb3aacbd209a09c94125a8412c9b3d3c7633f69e364654ff47996e3a2654e899d26fcca9bebf46fefd1be338175cdb9b239772cd9b4b1aab37b66dccab3e3,0x2e80f9d38f76c76c74d09f038b6ef04f6c0ddd8589ce9b9b74df9ab5cfabf3ce459eddbeb3d33e64a625512ca35f253ed4cd4c341670ecda1c97162c47d55ed,0x4ece93e9536569ed8f4e88f46c4fd1c3bf54a8ec7638b69ed803a712dd3857e8e199dc3a732dd3b8355e710c0e9ab35e708c527a84074b4832a453104912b5d3,0x1f4dc722cefe8e3dfa3907e9d38d6ea0bd3239a6c8ee6aedb3638e685b1c6b6c54d11950a9cad8a9d3b2a7956a0655b37126cd9b3692d9a6db6af256cd76d936,0xd822c4f6c1acdefad93c74f02b18ce93d39475802e20890b2f740dc54ec68ecee9ed8395cb2e595f1557f3c5454ec68acee6c2d3c82329679c636e3b1d432a76,0x1d406bcc11cafa2ade6cab80b2be9bcdb738032a06f265756ff6e836152efa3279976399277437f33db8f3a4d218a732ca8a7d61ae39571a0f392664ece619ae3,0xb8eb17515c71fa2acbd285c401c6dea0f7a7ccbd285c401c69ea0e95db08ebd1ce333d1118eaa93b611d38cbef2a02ae02db9c01b71afbb355f261af414c92a0,0x9ceb75f6ebce3c701b13317d1e383bdcb659658d7eeb0f9def0a1c85ec00283e71d7e9c79fa71b6e8263e503501f3972140971a072178d01ce37127e9c7db8f3,0x24fb93cdaa3dd9dd5d5566fef79b2bf4ef58e759f1cf3c71f3c2bf4d0951c256ceccc9cf89cd678782637061bcddd0ecadd0eea262f469e9e05df751d7c9c09d,0x1930b2efc5e477c92e8804263d8d4177576101871b7bb247412c2fb624a7646a4bfc9b433cd9da08e71d590696ce79bcf8240480aafceda3e48107255973c9f,0x13156c746ce96cd8a83fcacc5b3634c654f2ad9b496d0eae4b7cdac41e0f076cd8cb26cb715db19573610243a334b0e6dd43c21c99a58717a950fb70baafb9e,0x8aea1e74e9d3a70a74cccda4537cd13baeea708845a20b3d7847e57e554f957990acbca3a568496b665128329e88179c925b1792fb264709a6b06c879654d6,0x5cb28c448b2ac8a59329634e711eca9ac664ee36cd888b70e8dd8406700c1ad96446bf1d40e82201dc313df3a23be22dec218736ebb7915108f631b8d05d0fc,0x1f5588a875851453301481089663ae06b56281c9443469d504e5384e1386d0054388710e256279953a465705d0c95c563bb3b3f47ba3ce7815f6245b972f01f,0x3e7109442848e830202f91d45a342579c338af715cca579c2b5f26012549ef3846beb80358603836be4c2fb80c95fd2cc44b588aa75851454b01481d12af1531,0xf92fbc823a9417165021b29587f39c4b01512d601b117af601793e8ae7d6b1d8bc7b0ec54b740d8911c4303b35a616fba804762e588387673ce2ddc5b30348e,0x3683e43e8ac6032a453104903a255f600e2d81deb6c1145e302f8115ec1154f0bfa76301baac3a9ec01c5301c135f689ed863842f35860d4074ab0f17cf6018e,0x13aa60757a17ca1c17ebf57d28e2ffe44223bee17d45f81b1d4b9a1b362a0ff42d9b1a7b2b253e8d9735b1a534a49b366cda4b68d56d8cc9b2dc5792b65fd2ba0,0x73117ac7a07d287312c902b5350660cc45b0de00ba7b8d7ea098ab0f17ef608af20111f7d3fcbc8fce8ea9ab7d2790464f32f4812093c7a43eeae05e85c0eaf,0xdff410eb9ffededc507bc74059560be75eef9d838b0dc4928f9794d9f02b7b50760923b3ab6b2d33d518d18aa41d2308c2308c23056c718460a90a3eab2fa94,0x87079f9fa9b366c7e7b4cb4325d535f33f6de8eb1fa68667cd7adb49411d5b92b63f5f1f9fd8b66c7f55b9b328b43256cd78cfdb0875adb322fffceadffc5f4,0x2ae6d0e0d05cfa383bb3b7047a8427aa0a4ab98ab202aacd5acb47cb9ee6055b9aaf66cf7ba67cdd534d7ddbef0ee3df8ef00efba7d7de19b692823ae7255536,0x62d126fd0d1d636a4a502e8b2364cda454d9d39085167af0afefea9426f2baf1f80fccd76d25b366cd97cbe411d7b92b66c7f560f076c64fdb2abb1841685b19,0x3184611846118461181d8bab72b95cbf69c3838f3ca6151f3baada4b66cd9b45cf3b06154dd4d9b363f6c63f6caaec632da192b6bf146efba7d7e305969d6bb4,0x43801c1c1c7f0007003af875f3b97a92260e3b57f8f9772cb9e1c768cf399f2ee5973fc7c4ecdf88742d084611846118461e3e2764fc4160a8383a43cc7f8ba4,0x2b2ed7c94f8eddd5ff9ddb929769cfaabda77aea877a3ded2564f67acb33c3af875f0ebe1d980e0ebe770eb19803c79ae6870707168707077a660f3ddf0e5e6,0x6a0f3b66784cf2d9ffcaa6e6ad02a0f3d3a4eaaa749d0a76cc53c0629dd3ac096c0fbe7df3be61613a0e3bc61c77ec3850ef40ef57cf3c167872f8a9941822a,0x2776cf3b9754ed5d5be78acf3c3754c92d77acb47f66acb9ee6059b9aaf62cf7bb67cdd534f11ffdf3555c5a1c1d566ec201e2b2d44edd9e1b3c967ff2ed13ff,0x2bc0764df93ba603b86a2be768ef9e43be788c8851e1314f1d8b148a452fafaa78ccfb73edcfbe7dbdfb73edcf02f2e08a9ec9c544979d8baa0411d9b3e4ab98,0x331d4f419e61a237dd3e32577ef209dcede8e9d39f563b1d8ed15575150baf8f9384361f61c447c1229001c1c1c790cfbe67c06c36401e0301e3b8886201980e,0x54c9bc65066ffe82e2461364a60ffe52a62c45476cbd1db0f45c4736ec35a87ececececf5a59d9487f31d4f41ea8b75e5a05d02b41757cc400eabdd04b052eaf,0x8a4371da830283e37bc9bf7ed6d31d6f410841b38317249ac1abfdf5af7fe969eabd5e17bfbde67ef32facd78873444dd5ac83d57b0ed91ac8d53734ebaa97b,0x204de608f1e3c78ed7bde315151cbbd32a2a02a97aa7bacb4ca590c90c0a9fe5a09ff59f2042b25b2f213e4fb990daa3dd5dd5a34b4f75bfea59d61de1b7d0af,0x5047c2c2aeb1699cb93dea59ef7aeaea91c159861e8e3d5cae5abf3d81fc7c60841074b9ea5cd4cd88f07bce74ba47a54774b7a74e9c9b0e718a8a96f2135dc8,0xeb37162c462bb5c7d575a5929f1b175a96a90d2114810c26e08b9a7aa7c4fc7ca054ac6cf937d65b45a194c10617487d242a330f85c25b7b41bb3b1725fd97,0x19495cbd04fe4ea914dfcf94d42818c9af7cc5d1f23273efc9b6e98e251f7e4dbf77268cd7737fb23d7e4d742624b1f24f3e5b7e49644d7ca60e0e3489baf37,0x3fcfe3381e8f60d328689f433ed67d8e8b23d1e8f64a383f2686bf9e3da347a3d057835438a1768dd0d97769f33273c0a6813781262fcbf24cf669f2b4038ba,0x66c94696dad57b3fcfe7f3f96081ecbff3f9fcfe18ca5a27d2cfb99f5ba2c8f47a3d92ea0f4fd59fa31e8f47a3dfe3f9e3d6e243d1e82d9b02c87b58a1462ffc,0x44538106fdfe227d4cfcd9f7ba2c8f47a3d923d1e8f47a3d7f9a3d34a69490f6682d9b02ae30f47bfcfe7f3f958d62847b17fe1bc7c7c4fc59f83f1ecc9d97e5,0x1a877a9d0efd29e5377fdb5fdfdfdfdfdfca8b46fc260e439a419b61d716bc5dfcaa16d572051fb3f10585d6a93ea6124909f08f45b2057ed59baa48f1e419f97,0x6c3f876596195bb11c1e4e94e11badfbea3d6318bb03150ef5a45dfd866bda4b4b036573f76a7e96300af9749ace758a8a96e18b1389a6d3b3def58a8a8e6cf7,0x9855add8417760d5bda30d8e9df1a3de8f47a3d1e8f47a1c99fa2c3f86dfad7c5326a23b9237d20995b058790485dfcf068d6c48d140cb826904cf89d912bce,0x168fe989ff4687ff7cafd5ab08a5e9c2dab0a13e4742da45a300600d898d45f20b6f4305b2c4b12c41b396016539e5fdca068d6c4c4b6cbffc6e30b69bbff7eef,0x22a583a558040c9459eabc40a19634057ff1101988814cee2a8abb4576d74d6843c5024e46c739b258c77dc26ab4dd5152dfe1b1a13def58a8a8e6c22af15aef,0x4402c3a310974f9e089ba01bffbc7d3618f1ed16834dbdb0463e910cb9f78e8ff9ffc28141100188802c53ff62eb2c4b0ddb0aa8a5176a12c5d489d14ffd996b,0x8af1157dbd14b51618a5a1008041f4f9484cdd9b8b2606841094036d94026226e23c73b9c4])) (by decide +kernel)) (A (f7 n49d7_1 (GX 2595 n49m (Y n49a 805 4096 [0x8a14ffbe428146c8a808c281417596258fdd2d32d2a8ae5a5f3235221501188db2c2a138382032a23d57b6be9f285902814931b8d91098fcf283f20a2eaa64f5,0x154c98dc6c887f1f1b0d52d56272082bc7ca9021de3a2df1f142b7a296843d0108e0b169ffb404665ed01d8b7059601e8f42f56dd2b457b43a8b0ddb45d31f968,0xea0eff96474f0164166de8e844b12c78f8af05a5896246e152c4b12c4b12c4b12c4821f4f942c837931b8d93f747e58453b23a2bc7ca14203a5fff0c6c22c8a9,0x1565623bfc7ca143710285627b0263b53fb83eca221b47945d8dc6be9157a05bf1b0a6e379044981a5b224d48b54dc41d0ada0b82203bb2aca1d086844077701,0x133fea6fd78c3a674d68320832b6b37461051f098a21bb447c613247a3c768c91ee0fa7ca1428140a4931f846ef990edd29bf78e9b75b9df65595deaccd0910a5,0x7822f3a08bae2cd80d52da822c3ed78a2ca45c68b4eb82e7f7aefbd3209333a820dd67233af10783a25373c7c439dce6f7a7a6ca7878f0641171cc89ccd6547,0x286cffefefe221bb110e1bf9dc5afdee8a660c556b64a8ae8ddb5035fca8a9e43fa7a021c848f5b61d716bb6b6850167cfff3febc61d412732917dc42bf06aca,0x5b19d7c4da61e4a563f6c569ba0d3ff88fa50f24d2effd06dffe5ed168110718a83cc548431e39a65db26b45a1065a21302b45a1be4456df37c63326fe9e11d,0xb6505d88ddef5cee71108588844d07da123457a2ebe4d2053e5c57f3c4a344306fded8ed661895de2cab29e1065b9dcedf37c0489ed11981612619fc957bf,0x254fa1a12b30aa1132a838dd7f11fc90f6a8f4d570d6ca7de544334622b474eb74ce847f7f7f7f3bbf8370dc20872126ba5b25d712bf7999b6cdc42508da0d3,0x5d11d97534b30d931049d29c2b75b8ad7a5456155ad98ddb2bbe97cbb618bb6c997d1486bb67bdba69015ad92a63a37e0ad7f7f7f7f2b681c2974155ccd5a0fb,0x2ecb495459674bfbfbfbfbf82d9b0285fdfdfce98b99aa66e96d175d0d987459b8cdd9545b7ff6e1118d888fac56d0654cd99511165a31347c6fe54383abb66b,0xffc533b7fb9d42a7e52133ffc5a2cdc22143110b5a12cf0df3545369b599629ffb10ce9f7953a558002d0ccfdb499ff34266dc670cce5c0792dc83ecaa0db,0x1745423679291acb9ec9b5da6e680ffe188adbe536bfbfbfbfbfbfbfbfbfa51b85750f56aa2bfbfbfbfb6b37f1153dd8cfdf7615fca8dc38383abb6abff9ffb,0xf7c8419d253f7543f7b71d5304c5b7bcac84267a4215fdd7ca4006850dba6900e9b924aa10b2a83aca8dc28ea31356bfbfbfbf95b41117a7d0ddd71509d9a0b,0x25d74b6c3afde802d0b5b71a2b344701e4a1032a7d2d0b1a0c32a37994ea3e380e23fbfbfbf9ddfc16cd8143171ed51edd2dbaeba1c3ae9bcd243a94126c331,0xcc44ce9ff605c712afdc1c87bd2051b8a140a5715d7d22cb087caae9ba06bfcd168dfdc1cfa51908dd2dbceb8b5c53a21a3302b7ca1b88ba3f95153dfb83909,0x2d80db46e259883adb24bbf95bee949515e2f990754fbff8f8b775a875f2072122dd2dbeebc81c9b9a3b14210b9eb26c39d0262945faa1c56c0a68ec061584c,0x220e90c1fffdfdcfed832844336221a36c37ff120f0783f7b6137cb623ef043e84e1a08a6d86d82c505b9d6d2b187795156d7781545a6a462da9e6d6d6d6d6d,0x1bf9d2874c9437fdafa4534a687b1b7ca4357ff147f8caffd0ddb6b3ff8a55b6595fdc8509153cddc1fdba2cf97f7f2aec586e2150c50c9ffd0c5ffc43496d96d,0xc8bf5b0eb277f4a206ff0d8ef8d1eb2cb2c96258b1009a1cb4176f0a10243b604874c09bc09bda3cd1e1cef52a3809bfa5d47c1f07c1f009bc7071d03e3a8e02,0x1e0309b9c0121e8992c1c1c16458225c43126243843478f205a345e716b19658f9e5468680487ac73bda9752974a057e04305aba51c1c7ce3b57c8833c71d982,0x5e1a3c44071d069a0cb343443f6f0a0838ef1105bc3011a0121f30278051df281186b5159d3fe2247057396ca588e52ce8384ae011a1a7654a87e0852944bc,0x11cb42223b419b910595327a308eced1c15b609a3191e45a2d0880ffe23e9c0db91fbd0e66069a787e1f8743f7c39b87e1f8743949a7b31448bfcaa5cd36b201b,0x5e28d7831b285125e5c585bdbd7c78ed9fdd7cae0e990f9b7dfa26bffdf8ccf197e3781559e3b4bfd1e3c7f4da61e48cdf5fc4de644c6db7fe37e333d8afc6f,0x2d94396226fdeefaec26212f04bfb8222933229b8ef00cd206013ab3027cf67bdb7954bf799141cba1fbe0ce4f10783a2bd1bef16b37d8e0c67bd97f7aeaadca,0x3251a5af95288d21285125f948aadbdbf1ddffbaf94e744b6e77873fbd75cfab9dce64546882dd67242f10783f66caecd946738748ff7b9dced952b65145a203,0x4543b6297d80b9fbab22cb8a01a01b4129205a3459a296a2932d42368a0d045c8696d155b5c48d0e0e21d343d6fdeeadc318103481097909f27dca95a91d5dcd,0x4d1e6be79522436fb0c7b0dfa3d3cc28dffa975658878a2fe722bb9d65960356254bab2cfdf5659648b3f7eb2c14816c59361209345468e4a4b12c4b087021c,0x2848eedb5b6de96841f1e655d0fc3f0fc3f0ef96d92cb6b694b6b6b6e60c5511995917715cc2a89eca8888add7f2a61e8f6a8f4cae319139baff74ae93b1e3df,0x62cd94a436316654ca8977329f321011f7b6c35bce4383344b32d43262c5855d2ba5fff854a20ea19dc32b123f2c32218b14db0c8f390cccfd9b94b376d42f1,0x2dadadb0dccd2df8996523e36a2833c94beb2edf18f43b6b6b68ae1f836bc1e943b6c1e0edb0dcdb4e18a22618c2db7aade150118b168b45bff616d4656db16,0xdd3723f1015a2db6eeed2d2379699699696e34c67792dc88ccaa2137416cd816e7f7f7f3bcd4b84b84b85d22e655c6456b181118113e6c70d4557d5b5b5b756d,0xc3233a54fea5284ee370a050295c28140a371a6b6e40f67744a654285510d957fba48b8d175a2d345e774aba134f12218b34f055fee9030f4c1903ecf749d,0x220e9af2a80bc1d33a7f4ddb31a7fa8ba2901705b90f8e1f5c32b89b6d0b711499e0520d2063cc52a28b41168a54aa5f4a1d4b617d2243e3b0d5904b2e01441b,0x6215c791ab477119aa29b9a046ab2f2063de0a84ed1b599a9e04ce79aacbc80aaf168b45bfe20e9281c2a9f7cc80c46fff157a16ad58528d58643646f3855fa2,0xa3a346f7c06142456f9b62a53ac366371a1f65131ff8ff73e50b23c095fdebdfea52ff9c8b7089266c36415c351620dc44b8f0cce271c77829dd41a8b104f601,0x3166e34e6dc7a2d3c896caa22375fcacca4617329d9292837fffc2a5b0a51a1619dc31b43a163b3a1437d7034436456a2b61578b578a2ca05b28674e9d615f70,0x4a8a89462bd2255fa7bd4266d6d6d27cf4b6b6663de85f35ec2fe5456e4ebf70709c2ae2d3fe50b5d181d78c3a8a8cd422d5f83565708b45ae98b45a2d5e2d16,0x46ffff854b614a44db163f2c320965c3a57ba27198515e1f87e1f8743b6bc1e98987c3b693e4fc1fe16d8996da692c98557e1f87e1f877cb6bc1e97fe1c5a1e,0x1c712fae438e008c561d8fdd6c321019a31beec14ae140a0531c03a5b5b75aedf37cdf37c55fcada3725c5d3179625896258438e05e6cd416d4b412d086b2168a,0x29ba1db5b40dabd0bd802800a05028f9f87f7543a6e876d6d15b7e10a05028f9f86d15b1fef059059f965b371098a27617825feb146fbdd672785edaf07a7f75,0x3705496d109b8a40e62a0631501da52cab29f3f081f3dd774bc9f1cd5c6852153465655b4ab4a59d17e8ae7e3a03b40d604dd0edadbab6f7a15e85f3f0feea87,0x14647184797c1b3629408daee22ab0c446d6d15b7f7216ca531d8d43a6ff0b6b68ada9442f915b1166f610f79b0863dfadcef42e6ad6dd5b7bd0f78e97eaf9,0x489b2626e237b7ce9cbe4096810fbd1a5afb879d3b8215b4296bd199bc209b5f7047568e0d7c890dbefd1d3ac389e11b9cf8223639d391c9ce6cf0fd91d1a37b,0x3deeb6b6badbfbacab29f381b31171cbf56d6dd5b5f942d94a2fd453a9b9136b681b48a3f9da4777de3a021ffe18a102391470c5051a3b34567ff4270362c18a,0xb7cd168df85102104b8b4f8a64234845029a3ebeed3286f32a654ca6e34f6779288eca9f5347b75c443c655fdfdfce905b3605b92e12e12e06edd22e3daa3d6e,0xdea81adb7fd5f7b457af5ebd792158d6dba511d101209de8a45386614416e053af45201824af48460bc9ba40bffbb4f22ec2305e13adedc52f47442de8b8c15e,0x16742fd4876795f5bdb8284061ebc910facf02912c5002ce08a91ac14866912c56ac06580550d920451996abc105b8114c5bdbc7457c5ededef23fb92bd20dd9f,0x149e6cfccf128def05cb61506c03721267c5050282d748666a0d1164a2936d16767580480a7ba7edc0e3168e5ca297ce758e52fdf4a9d8ce9704c8172e4c54cde,0x2e54f68e5c82994f8272a8a96ee5cdee1e72e5cd43b53b5a343c92cf82e168e5c82e6c4a86ce90cc3114135260b00926c1b2488938c75ff4947ff8c0a8a4abef,0xf13c4f13ffef3527de7eec492224e36c8a91ec1152a9a483728af93c4a6e8a43bfd07e9e76e085d261d33c6a0c1ef74149b60a54b8bb905c82072e7dc172e41,0xdbdb861a0456af397379b23a1400400f129379290ed11127589c4a48be2789e27fffa8fbfa8fa24945269a292ef89e2789ffb9f7f7043845249fea4fb45ca4cb,0xdfa5b38e889e89d1903009d5181083ab7b706f5e8e0891d041d19212b1cebf9d3a75bdb9a409bcc11e3c78f1ccbce5cf4a87a24cb2c35869bd78d658629c5,0x1452cda3211d14ae6978ec28b57e968dabcd4bc2b125bb4ac7654545454596f6e956edefe74e6cfa52fa97bfa7f3098c77b2f637cdbfa36fcc11a452cddfa5ab,0x9f23b76af485bde5454b76cb4225a3112c5de8a451e2fea0f79d454545ba5834ad76e97aedefddad7e8889e5092e1b5515151fa972ff6dedcf99dba2984c77dc,0xdfa75bcc28f4a8ee963c78f1ea2a12b9a6046b1089b6c44e9622753120b9a3df20922ef4a5936a5e9046a2a2a12edd45454545425d3a8bd7af5eb7b712dd1b7,0x1b0a785f16bf01823251b140a61bb2185e7055c49f493769df3adedc311ed1389a6d3b4bce5cf943a057d7b088f0960facf5faa2a5ba138844dc6d5e72e5dec8,0x2f0992fde9e9bd0dadcae146f7820764002ba5268c7a21f28c2dff7fa643bfe1a9dfe294ba627d2918bc0619d0783a52c29e0988c611829d0c4e7590783c1fe1,0xce9c24b1c13498c230494b3e3e3e1ab09f84313e1663ff1ffc25d2bac149bed2d59f794c2e345239e2a584d1767c0a27861713ac5e1f87e1f8783c1f802bc129,0x105cb9b0fe9b474b386420d796af1ecb09c0a4eb7c39a445689f62b372e2eb51ec4dc7627034b7734918a5f479a2869b1cc4db68a5b39a04631d979034df8674e,0x31e3cb891f1089b6fbf5153a74e4a59278273b8c45c60acc7fceb1ba721d91ad649143853701829231122e9ccec89d77b84f476e252e5cc50749d05237b1b70d,0xa60b39f39f39f83a52fca6c4c4766ee15383bd9c18bfeff83c1c302a294ad13c9e6ff4c077f8ab882986e2e23c7cb36f6f7e0af071089b8e3de72e5f71fa87a5,0x2c3d7fa62bbfc529b882990c154160e2837fc1e0e5208af7f7f7f7f74a7694cfdfdfdfdfdfdfdfdfdfdfdca6f258b39f39f39f83de0455ec579309debd7af5e,0xc1e0f7b89f7f7f7f7f7f729904b27dd3ba77483feafbc537931ddebd7af5e4c67dd3ba774bfc4057c8148a992ca7de30a9c1b3799d7dff7fc1e0ececece061e,0x2e5cde7379c81cde7379cde7379ce383d379cb9bd79cb9b773c1be6c7b849e0e78397873c1ce38e0e5cc622f145ebdbb88c487bfb820e006ff83c1ca59d78307,0xa6e910da3d969be89261a62b6b8269b692b9a65b69331e2bf4cf77ff1f08d0da150a2c5b49a2d301a723736ee783903905cf0731dcf073c3afae5cc516868c39,0xf786123d82e6f39f706f77dfda5e32f0ad85fabd23980103403cfc2014167538886a5c3bcaed42bd79331de5148a6fb46291d3a5a4539291ad225c9041ab429a,0x8a68f59a6ed24cb496629319f0fc3ce9dc1a784d46f020abf4b0695ee726cb9d7f89e1341cf9c129f1f1f0d2363e1164d349f04c17184e57c330d8fa5b1101,0x14c76e6f39bcd44ba7796a2a2a3457a3de4d077963d89b8ec69381a6138a474eb7f2cdbdba9c1d169652e5fcb286e891b44cf74cf473136dfec8474ea618a443,0x21a23a4db4c86e6f39bc966e1663a29b6d16937dc58b39f4d1673e73e73e73e4e0886d0e040ba805b8dc530dcc5399831cc82e68de5bcb796f282bddb7af24d3,0x516a149fd329064cd29a534a6902bc115658938d325b9bce6f25a39a51ef26e3bcd27038b27349349cd2276e0e2c058988d39df3885985985985905782d0a685,0x18e940c0e40e7dc179374bb7ff44f3682ec231cdbb929676767676767bd79c94b972e5cc79061e4d477f94b97318929cb9b772090b94f072e431a244f29a6eff,0x173ee045275824af67677c8abc94d84e6ddcb62e5cda0389bdc30f0a05cb9b0168e4315e918c0916d7b4092912c0942c1240e55000d857bbdd8487bc16e053af,0x3148a45229148a45229148a5ff072e78272b5454549c94bf936273bb3dfdf83bd9cce2a4aa4e9ccecf24561e61e11391aa0a764a733b40c57da11474a260720,0x514f3fbfdc3550e34fb6c3ae9f0d948188abdab0cdd429783774b8b4f8a6fdc1a419a0597c390859c2b3f12a74e92ce2a4b9e0e78247bbd29c6f870f4522914,0x2fefefefe74a7b3f4f44ee6770e27bed3d18717f7f7f4f96fefe774ef7e9e89eae9527932a9e0c38a7bb0e2370fbfa7d37f7f7f7f7f7f7f7f7f7f7f3a41f4f4,0xeafeff6f43897b27a489f6eb87e9f0857308162d657f7f7fa34b6652f05bb0d9262a57f7fb8657071a54764f3674a78bf4f40e2adfa41f7f7f7f7f7f7f7f7f7f,0x110f15d20e852088b5d72111d6331daa430a321c24c212a25eae81f0f87c3e1f3cadf37cdf37cdf37cdf37cdf37cdf7a7a32dd2613f85069644fc7e9e9207d74,0x141eef52f94827c8a91262d4e9011e63fef77b222d67f729e28d7caf0445acdf7bdcc53ef9456aa13674fe544a35f2bc110c844424195adc2dd12bd86441e41e,0x59d9cb5a9375487e106520de28184dfbf1847847a55007d2d5bd79be6dfd1b7f3415e89884c97bfa7ddedebdab5d29a4184bf4ff70f6c08433531fc72def41e,0x5b9945116f7c579dcf058fb3b3c5dbe4dd536481c82d7073140ddbe5ebdab564932b8ccecececf2fbac9d5a80e1e3f147c96f87e5b342192bcb590a0b3a072d7,0x180d80ddb8f47a3d1e88c230ad25d5a57c7d080be5f2613122f298bfa3d1e8f45bd91781a5066a0eda5e84bd4159feb917820b46cbe3f2110a0b78ea753202465,0x3fa797ca110ced5f77fbe8fd486f7efa0c90c7a3016842ed93363d697aa5ca72ed3e9e4225c798bd5aad56ab45cb800d58100a5f184600aff47a2b4d692e80d,0x70ba96bff88a7ac45486858110061488a4227a04fbf7d23de869e687b53b5f28513c9f7efa47bff542da9d431a85344c3e4552])) (by decide +kernel)) (f7 n49d7_2 (GX 2595 n49m (Y n49a 805 4096 [0x5fc2800402a32c0b682b19e0648600ed3c9e4e95bdb82298c5d80886c50bb4f288a0045319bb4753742474a1afff85f0b88a22c45147177ca87b8bc5c48bb2c3,0x13fe081049b4353608a751501f0486aa0bfd53e7faa94ff62e7e0a1e1709ca1c194fd94b25416a92cfefc9003de8f7887698f0029ded44182800d4f9b2db10ed,0x9e1c02a82ed0117f7a678383ff72521da290ccf31797d5f5da8c66da8186d26d38244d51a27fcd435ba80b25406a7ee68ac474413719632685be199a30be17b4,0x14dd4319e86973b4f32e869e6e081049b4355608a751b154171d06ebe6218920457fe81114a16eb08e0f2f6fd4a5ac004435660420b1a3d4089e8a8532e01e097,0x49512ab5b1743a116f33975e9a1d5e2c914a772816e0fd47c5d0e8513cf040b693fa6aed14016a28ff4f2a94d525a9e87b5062ab49342a706680a052d0fde7d1,0xa1c153a6a9518661914a30c43290332dd4c440267a3e9479bce6f28aa4b578dccf5004056fae5f1f1eb7ad90fe443a16f927bfbfbc8bc59206714d4aae503227,0x320c1c1cf0df9eabd5e6b72c793754dd73a1b31471da510f3481cfdf934c78e84ff0a068aa1f552b520a632a9d4114c4a8cb30c8a632e0af530baa9c89048518,0x971b445da790bbb3a7979062e9283ea2525d7de18f23e61e690f1bf0fb778a38c063da3c7cc78a36e4323ef62e31ec63c34c7d7201b782bc1752ed2197da3c7,0x176bc6bfdf4e56afcf0478a4cd46d9848fbd9e31be5489980b3b7ef16db23a5287de9ba139dcef951d6228fb6bbd4859949dbba3bef14cf34878922e24de4b3d,0x54ef147d9f17482531e6a45e1729de3c5b78f18de51a5dabf1f3c6bf5e48a56e476c778984c47eba9cf9dbd9ef5f2ea54d4a5f64c341e0ed43eb58445dd5a26,0x288aa3415953814e61517c3629fa8f3b260081f21ea56d169a8a14d4a5c81a40d2291b51865aa42e8d3c91ed4862d3c1200d54ce5cc8f38e47c2724dd52173c,0x121e0e8780ecd9e0914b1c82863bd2a54da957f6aa2a32ccaaa4ad49199a86aee63c91891e48faca95b449c487824329e452272293390fbed23b5f953a85bfd22,0x2cdd4bddcb04297352177fbe9a19bb3766ec990b85c5617c2ed99125617c2ef95396522427b2dd4491a30ca40cb8cbc33f92ed3a8fb2eef1d10f074907d86a8a,0x1154d9b3a8d315d79e9a79659eb515370c5495ffdf3ae154d18aa78d4d59ea48efa9a314cd291bbe685266ef1d21247923c870452913c5201ab10ed474a6fb37,0x2634f2c100b3dbf482c882ecac42ed021c40a7453daf6d86b8553762a9c3154e9a9bb2d16c8446ca41a917fa041d6b81e8f47a3d1e869439b406a4b2109d9adc,0x9777bc36b1fef1d48422be95f74e226971a46992033bccae0876c8a74d4e1ea798a4cded23526a0165815a8a1ed4e5f9d475a9db3cb90a139a80b4a3406a442,0x2808ca6f70bebb62c830bf84c8165df34ea214d1c23f05080478247e469e41af97810ed31ed979ac7fa52efa8a50de7c4d721085c217346ef52765ddf205d98,0xd5423f6756b692d8b2b46480ad4b5a9ed1b3632ddfcda2dc419342df0cd576f653752a67f64baf4cbafec9e6400880d40db068f503514a5971a401fc9f2559f,0x1228e44a6cda15a17ac4fa9d4dad8f1d7b29ee3dcca2a1b8ca79732d69ad244a6eff416082f3e314d1a1295bf10590a401821245fbe4076912cd66767676714d4,0x455ee26ce9c5aa792cb5b6b7a557788b208d1d23a47495098a8fd56a49b3a7637bef2a55270d98dc6dbdbd5a41b71de4ffb4ae0b2efb03128944806ae02bc16d,0x59c16bfef496d3f20426806e346b0ee3571d02950b6fa3d0d8bc52f64ff2791abc8419bb3790402d5a6dea97305a49bfbfa5d9550e0e92151c9fbf495a6b4b7c,0x2be513605126bd025a043155198bd60b1357cbe54995cb90fd98dc6d8ca79732d69ad2d88414c1a9ed3822b0768f1f83fcaca45b88336854ed1ead20676767,0x6f8246c578a752d2b842e4a251616dcabe2a6ad4b1f882d60929b09d4064ae10d41641664112024b62c8114a78bd72d084d0848a45fde7c0917d926d2da48ca,0xbb64e0b07b078307e0fe6522dc461342a706d04b9a80d61828406ae34ea2fbcbcad6a15c11700c3cca06722688a680338ad27abe4e93a67425e8585422df672e,0x2214b21719b496c5922814d521a9d9027ea0c366c6b45b88c66854e0bcf98b8b65e46be9ab4d696f82816926dcae57a4c53c9649186fa5fdfae56991b1082a3b,0x154d7583eb0656565656534b2f8ea75322a835132c8a9ed94591539c8cb21732f8f8f8f8f9d5418245ea96cb596e168aa98fc44a7b29ecabed521fc805d946f98,0xa9de6daacb45569dc91559df6915518a4a2a93ac21a793f523e743a14364cbc9224452a8bac21a793f52244c90e2113ce7ba9d4b2bf27ea7522f9dbe6f9be65,0x5571a1abd114497a2481fafc9a85030a8be2314fd47c9e79055177a556db50d21fabd15546816cb5561aabb3350c497a24a424aaacd2049124aa6c9188f9e422,0xa0b522a24345eeddd90d22ec8a55b75857ae56ae01df9ecc6047fde1fc5c600b22ad314b50eab2cb5d4dc315587ff7cc814e543aaeb1155dc29b02eed5526a7,0x13f1c7f9d5bd656a78ff3c074f50833a3f1c7f9e03f595b25741225b06e3b015a093f1c7f9d5bd656a78ff3c074f5b80f48fd47bf32445ceb2b5d414ab8eb1d9,0x1789ebacaeb2eaf35113d55f721f19eb524fa9276e4f709b8223e7c6e6c9e8d1f9baa6f589f53a92ed3e9d96d168653041f269c3a6713ca25b074136802b41368,0xa111de2041026a5da7d4ea5e75996d16865304087d227b21f1f5821d5977d656565656533ada9d4af27657752cba910663b7d6542ca20879e8f89895949f53a9,0x21f0f87c3e1fd45d454f5cad5c03bf21f0f87ca4510dbd698afd87c851a9d48b9d58576155818ad4591585c8ac0dd15579968a0d63c8a56cec6a753f0cc5f23a,0x134a694d2b2bf2611e53eb03b1f8e3fce09eb278f7e4129e9f8e3e85c12dbd6929a534a695959579fd3d35653eb0b03cd29a53fce1f0f87c3e28817ac7b71ea2,0x1653485cca5ebf2ad22d54b9d27a7e38ff3a104d13d652885eda4e9b9396af7596d0ca05607aa46348a62eaac8f514fa3e5cca7b2af1644a1f48bd22deb200bd,0x9e5f414054ad4c3a9d4c9e798b2984cb217329fa9d49efccc594c2f5b07b29ecbb1aa4f388c26f2dacb21732d775637257595d65d4cd4c55f725904b2fad565,0x559df8f674ed472d73e5cb492510b6640ace953fb5ccff7af348acee4318683c1d4edd1cee735f88bfecdf9babf1ff674ea954c8645da70fb0697b31657e4c2,0x9a035ed7b43042e91cc1155c983e875019285ad29444bbcecece81cd0358aad2c53eaabed5348a2a33ed8bad5891acd34b8c040c691ad5a1c8bdd8f256467d37,0xab83014fa0f95b9a7b1e3f9d7c984c406c06bdaf6b4091451d5a9824af56f602967059c1f42f56d6d0be8144abde69cf457daa6c78ebe408455848a20534d2e,0x1bfeffbfeffbfeff29b3fe84c262036eeefa2e52ad8e03530ae2d31eb452545de47f47a1e2f93098ad31e4049517f47a3d1e88c2308c230ad31a0b55ad824af,0xa1573eaf84882381bf7e35a1f8253219ae1619d9c167054409ef6bda9467f4676707ac7a9ed19d9c1d7406c06c06d6900ab46767f47a3d1e88c230ad25d5a6ff,0x12a29ad3155ad92a2ba37e101e9f7f2a2d1a281f4f446950706906a7db61d716bd735961c2bb35776af0dfcef5db35b2f440f6ed90f0dbb0d8e187876afb55ad,0x173e61cee773d7cc1e6cc1ecaf983a5c3838cd441071e039b53a98eaf8e3c7341ba9d4ea752e62e40718383838c4d81c1d58ea1c1d37507191e3c7ac63c1b068a,0x55f5b525dccbb99790d1d5eda08b68ce753a9d4ea7f867e0755cabd2d27dcf7ce66ea72ecbabeb35f3dcfef4f4abd312cbc37f399c76f6e773b9dce21cee7,0xabcbd499ae1c438dfabab999bc15f9ea4cd70e21c6caf058ebde957d77a65da868f20824d5e99a86a753a9d4c819f85a3408a87ed544d7a45a158d09baa81da3,0x17368ae1f0fafaf0f4c066bb6c59532e664dadad61a2f7d61ff7c7edb98aeaf6ecef8cc8cc9b5ac345efac3fef8fdd96957a72d3060d919ff532f10cc4bcd78,0x2692bdc5d32beb32a5b29af2e828d5f1e392faf8e58e4dedee43e1f0faf97c826d7cad72af2db949679ccd9d39cc3cb5eeb2b972e71ff639c6c4f3c6b972caae,0x3e3e3e284a1efc6d7c6b2c6bcb0428d24c5f4b62203de0d8523df943ab48947686db86e72dc6e3715dc1d2b02cadc594dd582ee542692e371b8dc6e2ca9e0cae,0xfabc54f6bb67b74892bc5a2d1691d32c3331992c2bb3bebee4cc8ed5ac336a4bb99772e4c5a7bad61599cea753a9d4d57df755cabd72e5c93ee7be7337539f1,0x9e935926afeef5e42de95d1ac53f54a8ec76223ba8435eb1ed0af58b602a82acaa7acd6caac733b28a49e9b67d7253d2f54cd6edb9524f00ab5ab2ad70ce9,0x8956559f660fce6724f63583f8bf622c9f4f4bf56fb5e33cfd52ce2a81c3c7e29ffa08253daf99eaa548a9d90599dd625a7b9ef4b10fd2c9bf47758d674ac63,0x124ec894026bc5efb22a06e2653eedc6efa84b599677598655fdfdfce93228c841229aa88da2d3cdb4d3d1675b35cc5b55c0711b2588fefedbadb29bfbf8a049,0x5675b2b33cc4373eb3cee2ceb438e5ee68ba7c075112632ee9ebf4cf74c7ea74ca104d744ffc7df90a0bb764123cc255491e4b3d5f3754f904be4dfdfdd1ad,0x6cb2c1002356ade2c4c58ccad336ecb4ad69dad235a8652b54d68dad6359b6eadab76d0d79da3abf5236d0a4c8dde0a5961b2bb020bacf3457fe9e64ed9acfb,0x6aad7365567980c5c135f6dd852d136ecf67b1faa4a19203f921802a43806ab176ec531797d76cb0fe1d8b56ec35f66bcd685b765a06b52decf65a4b49692d2,0xd734345b766855061955b6755baafa151a1a366c8c93469c66958d628685034a0e56e81f41d1d9a501411416c822b502875fa8aa93581348217349c34eddad7b,0x87196960d835ba320d835f2b72cd0d091faebedae5e86fefe66a2a48c2463e525549195ccaee8acc5cb75efd6e1e615da74e9d6f6e6315b3191599ea5d474217,0x2c2ce418d346c8ecadf3756fdab4396e99e49705920e34ae63320d321970e0e3071a42de331d4196ad970e0e36a34b073d75f6fe63bae64e03f072c7343a8d0e,0xfd40197a46509a5d76dedc57783b3a74e5bb739dee753a74e9d6f6f63153b1919d9659659618f48135cc7dcb7acc5bb663a834c55c06e8bae247923cd3aa43ee,0x6a22c4588b11622c2388c9e64c7dcfbaa243ac5962cae1b62cb1658b29d22b84d15c46a7e12b7eae3b44f71a5735986b70e64f71990332030995bc654397e9,0x3b4ed3b4ed3b4ed3276966f7b4a7b697cadc65d73f6e92a142850a14282e132a2bab7ce4b333926339331cfdba03a0e8ccfb7b7ab6f6fc1681f05c57c16f5c58,0xc07a142819d7406e9a850a15dd1d9a50a12171998e8a5c0656566e7ca54c5ee9924c56df7a4b88caadfb92634038bb453da7695c37b49541b6556e9d56eda769,0x9f40c75b9729a255075955c9755b9dcf4cbd1927b3fb2e80f4285ea0e88e850a142850ae6868b8ecd0aa0e32ab74eab72134342ba8d0d1b36fd24d1a759a3e5,0x9f9f26089c93f464e2c47dee9357517197987a3d30418c8b9557f63d217359855079955cc6551f4ec65e6927c0da01c94209a1439c75b42f3ae8cd0d0a07ba3b,0x517b3d9ec66e9d55cf5cf7549552554922f09ef09ef0baf09e5500e65e76fefe788dc62786e66bba43a7efb0df5209739d592f3e0b66ced626684d1949551f17,0x15d36f67b3d9769bd9ecf67b3d9761bd9ecb74decf67b3da56aa48cae937f7f3d741b71e9e323774d7f48c3df63d1cf47a78f4f421c73d44f44f423d3b7eba5b,0xa255081955d668bd8f5da6823eb63d5d9678f56d99ee9e1c47a8245755bfbf9eba2db8faf8708ddd41d730ef61bc12b74963746aa2e9b033dd5d468ba83edd,0x9ebbaf4e4aa92aa4aa92aa89f23a84426647a4af94955247d73e0d76a67bfd7074ffb72b95cae5ab4ff8fa47e43aa1b72fdfbf1e63f37e46aa2e9b0b3caaebb,0x3fc8dcc9aa922e335])) (by decide +kernel)))) (A (A (f7 n49d7_3 (GX 2595 n49m (Y n49a 805 4096 [0x1d4c3cc9e0e4aefb625620b988dbba7a8a8c58b119ab8b1433d6f6f88ce2c58b162c58b1195189779c33d8977dcbcacbc2f15761c75ff4b8c782bf1185ccc0cc,0x18bb293d89a2e7e6e1e822725547af03362666a617492e4365cbb4fa7d3e9c88d2110e0db1e412ef32ecf416cd81836ab74962268504662e7e48ffb1ec71623cc,0x82bff1a41f826fc07ae825e272b4ad2b054d9b6c78c1125949555f8bcbed7aba7c58b1623cb9cbb1e36c7904bc2eac91ec91edeed52416cdbf4bb123426837,0x20a78b5e4609820c22f2b424d61b7b7044044c5e875aeb811d085eba3551240bf01a8f30967a8075e66fefe88884cac7e9f3e52554918961a8578dd56ec47d2a,0x3fabfe9e5d8da3d912fea143d027c23f7ad4de81937cb8c0d5073db97f3241ab0356ab55aad567769435d89a24a850a142850ae09bd49355afbb1376377ebfa,0x2bf6c5186ef607621fa8f246377bd73b9c4aebe2fbd7e1ae9b61d6f0e77399ffe5819b9dcf7f5ddd9d7743c7374c6e804f81abfbf7efdeb57e12fef5fbd7e34,0x438a15ed6ea2645d37ecadfabf2d14e9751ae7b4e9879a746b483c484f81ca0d834391f196007fa56f1ba8699358d6339cce3b4441b06c1a6751095e97617509,0x6dd1b73edcc6e539e5d7875e1685a2bd8d13ebfa8a8a860175150b7ad6edd4545454545454545422bfed1b7b7e255baeebb776defedd669dbdfa797a9a2bd6d1,0x145d4216e8dfd3d11f5815ae4b74f42674c84915247b75e75dddab7e975b046fadae8f7feefbfab44d15f5689f54547eb01b53b01390ed30dfac10ff6dedc4,0xcc44744a860b750c14ea2a2a2a1841b04ba8a85be75048f247b75fa7dde9d777a63777775150f1eea2bba6b74874fbbe80865d0a79b4f26857c1af7b98af6b,0x65624fe48f6ebf5dde9d777a7f4b53048f535d112fe8951ef45245a222fb345d45ecea30936117fa6fd6187fa631191322491e4915494e79fd3553284d8daf53,0x1765661b6bc6dd95a5695a5695a56959865ae03765642f0baf09eeadcbc75fce8128d576a13646bd6dd11d110cacc2ae5695a56959869b0a395a5695984dadfb,0x145d4226eafc33decf60208fb18f58699e3d30f43588f6a9245e13de13de175e13ee9059d55ccfbc7b40d6e974ea82564a9f47d01d02fa345def3657e9e92f4b,0x13b96060f7fb6b1f2ee5c99c99c99c98d9db003317f199cb935f637f3f92ee5f5dbeb37323ff391cb968b5cd527dcb74e5d45cdfe51bfcfe2355174d999eeafcb,0x160c67b0d33dcb05372c26dcd62e5815b95d8679261f64bf8ed02205c535e93481808811350a02d1a031ee3dd2ea77d568bf63450f43d281c3351a368503b860,0x3417699e4988192a079dd301ddb3c07b0bb3d431a853aac24d845cf2c9b43aac02d809ad7332aaff35fd6b3ad08db0cb5fb7252554955d47ea3c91e48fecb06b,0x22053fec5949556a6085ea4fefc5d547c1133cfcb8fc89545a8942d822a6046442980d8ab3cc561b62925fa912444d91247922e9048c7a88b05b45855a22d0f4,0x289f22e9b53f4eb0f345d4246eb0eba35881a01d87dea5c16394b2cd9675328942e9048d74823637bed04ac957a346e8c93696c38e56bdd173f549942f97ec45,0x1920dc370c954f78e8ce5bf01fbd9483c5d75925f3558859e2d1a2b5d86871976ffb113ffcb88c46c462462d762775cc607e12c260a58137cdf1a0a9d95e0b5d7,0x1052498223a0baea1e4f27eca8ec0ad1b058a1827c56a2a2a2a2a2a2a2a2a2a2a15a86fd230e61e56ae8a7ad3bed3d5c277d418920b14b05922793c9e5094f6a,0x20976a07f7e32f31821dbf8bbf69c31fbf7efd86fe3e474aff57520b5c7eeebde3a3e4209ed9712af79e67f2584cd02bf5744268370dc326f76a4594912a2249,0x12a6863ccc8436b68a12b92fe7f0a8de170bdc1e11170f5622f090ebc2e170b841c70b85c2d557470792e44faee07c88317dd9e252ed39f57d3d4e792e04b812e,0x21cca55d4cba1c190e25f5922ba8caa274e24591da321143aba8bf2caa29e6a2f0b90695720b8edd4663fa7982f686d454541956ae9b2a7dae49a0f4f1eafc3,0x1743131f442ed124a18ba7b50a6b86e1bea96c9534318672f098a1e684370e9fcbc130cb230c20cafd3aadd1780e65e918c54e48b2453f5495c8664921e9792a9,0x36e22d2b124dd889e4f27907bdd01853a2ba232a0569182c5ac174120b229148a45229148a45229148a4510d31b8ec7654988253d6829b162e6eafce814fa38,0xb66d24e9935e4ae9b2bb4993ccf15a2e74ab3d63bd2bb3a74e9d3a75bdbd9a8c122b1980e09045b2c3f55a45c1e24576fbdfc631b1932fb3a7317b9d3a74eb7,0x7ff1814a853bda49f004184c1939c64adee96319a1ef2b257dc764b72f4b2a6346b4252f4856307717ed8b245071f0ea4420ea2e2c997d50d725b90c5db81,0x1b2bc2abaf7e31da129ed4283e9e80b753f612b24c619cbc363d2fb6874ea1415e0ebde3a3370a54ec9b8ac66c5318b43b1a33f50a0b96c0036495fde3affb193,0xcc50d3c8de0edd7fe552ca7ff940df858e59fa855d98d99962a65df4aff3ffbe576ffb1bbffe605aecbafbda4d8ac70d04c6af55fd77cc06f8defafe38386e8,0x26d8e4b33b928b39b460f5c1fb00d00d8c9751eb7b747122c92d1d73b7fafeb313d72ffba8f3bdc57fae769e4f256dedc159b60b24305d07a32a056a982cbcc1,0x1335e2d168b458e09f7ce997415b1609980198ee095a56c74d66da2c84d12a6d8d7a995c550c82ea17099583c74aa0f99583e6ca80360edcc6329c17b75da2b87,0x5901a29eb436d6da636924167160a78cb2539e6d0ac1eb6e44f27704ad33058fd829e05d36d6eaef3458f9a2ba8ce95c36774360f1d2a5682412e80a99cc57,0x363243b169db25b2a6dcd7ad955e266591d995c473183e6ec1f374132c28306dce4cb7a45da2da33c9b82940524d83603a8619ddb62e8600ed3c9e4f289d5b,0x36e74aa2a35335b16d1ad935b060b24b6366c6ac1aac02f23d5151518b162a8a87b5563e7f8f31dbaec8eeb87164c72f2b34ab0643b4f5b375416026773b2d6b,0xad5b6ecb56c162f609c5338066ded7b1d47b119649665715b2735b86cc4d8fd91ac78ebb243aec74d92db16b64d71665e6c50da5da2bd9d9d9cdbdc9b401d2b7,0x168c6c9da79f4760fda147018fea50f43c91d19d73203ff8ac7ac5f4bfe8234c305b83f4523a80310c5a1da6ec06ffeed3c9e4e95bdb9d2b42a0d6cb2c2348d,0x104824f1e32dedff642221a41aa9da39c80aa47f284ce7454ec76056a182c9ac12aae6caaf6b4f6c482efb9064c720b94e63aa1af4812094f5a7a7a03aaf80e18,0x648a1c2f5ba55d8cca2eb11817d053ff413d34cbe00070984175817d053ff43ff5196cefadbea26a26a21f6f6f7eb52efd939df9a6a13c823279991984cba09,0x133293ac4605f414ffd04f4d34f8001c2610dd605f4b0ffd0ffd4663454561fa85f38df849ffb4437d2c08ffe8e0f279f4a1ccf8f14087b248a7ea108bd2b8a,0x13b1d97b9a7b611928b2b35382f48120904a0f15c75a496576095d40870bc143aa22b506bfa796c5d04aa444ca6ded7b41f0b2a33f5367d2b8a9320468bbefd4,0x9dd7c19d2bc8fd3d2e49b8cb2e4ab447a653965cb2571d25441fa7a492baa483e9e809dd4b253c1c1d2bdecac9b8cb4e49718f3394a66872c9d38e06482caec1,0x5931b02b8576c800a7ab93aa7ebd6d10a1a4ab76159de7f511724aea921fb86e192e8262f4a97c5959221e672cca8bcc456e9a0e9c74959c7e9e925b8eca5,0x5a35eb981dc96445f5c7bdb9812af79f7c1fafb74606678935d0255af7e68924aeaef5e0ab62eeeb1788364ad532f997d0df7413e8cbecf36a7eacb8d3ddb2d3,0x27d7744d2ed3c95b7b70a813c198826a2a2a2a13c823279992e740904824f1e32deded24025750220b813c156c8d6bd5aee84cbd2416a1176661665feb2ed9,0x2bc38555737161874174592ea42e3bdcd8cbefec2b3fd8cf689f9de3bf2b304b8bc2dbaf0c0e339801124ba26bfbdfaa35ddcba65f97227c9f7a78f020d03043,0x27cd17dcb0d2cf72c2bb647c6a33d91deb66a679a4b0638bb292b292c817e17dc951a6dda66cda5db305b85e77e3499de36637fc60a724d0bad943038d0618,0x37ebdfae65839c3b3028e5b1e3c97e35dec3dc5961a661d5d61df0b5d859727a8d57fa7ea3cc03cef59e1f6bdf655cdd9b1dbd45d4560d7c15450f70f2dc4343,0x70d0c1c13877646dfaf7ebc2d3efbbe89f6f2361871838c1c60e0e970e0e30718c44c1c1d4fbccf4d0e0e0e34d970e2d0e0e0e601fb21c1c1c60e9760f73752,0x4ff847f748fd0e7fe82094f8da67aab9e0289301d9e3b3ce4f0210f81cb90fb90fa1429685cb90fd837cd72a94e42072be76205c0773e995ccd8d9735b818b57,0x5b153ca826f0c1426724149760a4a374175da7904fe171afbb132be55763c1563b154888a705f51ebd55d8fbfbd7031ebf4f4d45a608f31e6fe53cfd52e79540,0x176b66dfad8ab66c65d6cd916c8854bb4e4a654f0bcd124ed3cef9a099c1d5fdfe73d63e6ed563761c19927aec39299650d0cf11e85d6c89394f05b3692ca4b6,0x142a725149b6883f4b9269b47b61165cf3e04107de123eb94f6417a99a98c20e4bc3ce5beacf366cd99366cda4854ed565267b203aeffcad8fdb1fc2fb3f3fb1,0x3fac24cf76cb977e9e4f057c9b43f04ded82249b474175d40c0712fb687c956a609244ca6c59293ae48b2453e97ab1704997d003de708d271ea004500a706d1,0x663a8a7d60dc0988264911faa4b29315222c5d1fdc915d93aa383c9e64911fa8f6526c190dc91648aa9e2648b24381eb552e31f17ac003897d05553e9cf4537,0x14f59d58959d5895911aa410e43f58b8c79aab373ac5c6e2cd0dd67d6eb32b6897e9a6de7b8e93e7420952cc64a7b60dc760024129e3fce7ea93e756a964cc438,0x9c3c214ee767d2d8880f78361e27ca1d3626070dc376e018b8326e919b36976ced61577cefdfb8f47ac28e2f0d2e1819dfb67b77dcb2584dc93434baea91fa8f,0x4f6356c2ede7decf6aaf6b353aa1d2e8fa79fa8f21e6466a9be1c8761668e95b9c3b7f5bf559bda3b30cd2ebb403aecccda29dcff69d6774250883a1d278e1,0x263ccce0cae0ae0ae08b21d2e79810e66361ccf6c3ba3c1ccbec391f51f4f69e678767ba94f54131e6b4aa8ea7ea8e0f263cc1c8fa7c94155ecf6aab5eeab1c3,0x2f67b3d9da7ea8f6489e8ea26a630c33d4e604c5da7769e73d913224f35504f913224f04caac6cd159f684eda05b1837b3d9ecf67b3d9ecf67b3d9ecf67b3d8f,0x6d004680a9c4301df5032afd3c9854309e3b67a0411aafe8f47a7b23bd4cd4c61a725e1e72df647b28606e53cf6836780da059820c70ef56396c32cf3209a8f6,0x13cc798c68e6ce2c8d8b45ae957f4aecceda2db17368c6c52da7d9d813ac6d08c13a4e219dcecbe8d3db086af0345a0da2b8cd3c763b1d8ec74ea6c4eb1b42b,0xbacf8d5ae4f8f6a06795740e91a06857ab2a3020beabd102244c36ef91a469fa8fd4075ac0e82d08c13ad60b3bbb438a60380602355200e43afab235795b43b,0xa4db0408e0f2793a71d27cead22d6b814a875153df3e9cfab371d80f4812f8f058170a26eb02e05f3b25303a856c56906e8bd6b0b066b6161ed743e1f03323,0x358d623d98a3893188e4c1b06f0b85069b8506c1b06c1b0687153b1da4a2bc1a54becd3db086ab64a2d1ed1ceacab8824128d94706ff57c942a72499ec73b789,0x278f5ca0ff8b827bd0409e8854bb6cf05b895a4b4cb4c904f926885dacdd9bcbb378c56cdd5eb3738c68a163923d1e8703d7f3c7adc487a3d5dc608f59c36e1e,0x28b4b3456ddab50dfa5194d034c3fed4545427ad0eb9b4c3b438d6d8efa83124169f60b244f2798c967975451c943174f6a920b66c1c5792bacca9f7392683d,0x65e3519e23d1a0d919902d9b49bdda916524fd138e68a16b920a4fb05279ba0bbfa796c64c67b93d8981ec6bbb4fd951d815ac60b4bb04a9c6b2abaecee8ae73,0x31a4d1fdfb3d3c16820a55fd1e8f4f6966ed56946bb2e4a1c0f648f5ca7b28d467b28d16c8f659e9e0b4134f392cb9ed2addaad26d761c962eb71247b247ae5,0x12ed3e9c162e78632d3cbe97054d9b3664d9b3692ed569a67b4c3aeeaa8da6d8fdb1fc69b3f3cfdb126ca76cdbf5b3ad9b22d915da7256d41b366c3d72e4ca7,0x264bbf28b52345a95a22d0f445a89cd24d4ec95076910a6d2c9a40c044d4280b4680c7b8f72387d468bf6b450f43d113866a346d0a0d42d15e8dc74ed7deb7ad,0x28e0f2790338a447ea43c915aa18ac9d43c8dff4f2d97459babe154b64a997cc3394564e5922552645150a6a37f0b50b15a998a497ea44911364491e48ba412,0xc915d92efe9e4caa0763d8f62ed6cda4cd6cd8cbad9b22da8366cda6b513d48ca9e161a249cb9728c93366d2e06a470b0efc66b4de6ea4364ffdaa5be96a37ff,0x64bad9b22d44e4ada8366cda6b972653c66b44f9d5e88115ed4cc3e8b66dfb25a95df416a9be743c5d201c915d92eba8790e25f64911fa916524899c58ba503,0x428676714cfaaf2f49512a1444911ab1a12befd76bc840ad04a121412a255f0aa5b3b065e32f39457a484a13ded7b7e154d84cab182b94564e596c49b29db36,0x21c6747d60840e82649113a6e4eca491338b174a17245d64bb7a40cf54baf1f795403fec5d67d2ee2b55315aad8abc48a45229148a45229148a22b0bf48c3987,0x179d69fd69fd698160c81a61cc3e9dafbd6f5a5da7d382cebc31969cffb1ec5abddc4bbf9e620942e731929ed83a093dc004824f7278ff397be730a4a1739331,0x6c2a92d65d65d929df5f3fef8fefaaafd9df5f3fbfc05676c9fd6f5af9925ad91d2069fb6509fd6f5bf0aa47428478fc4b20d9763e2583c6ad6f2f99bec97ad,0x96bb5456ad7e20b487e10aae5ab5cb55ad8249135738bf5a4a9088feb7ad925a44ce2c5d289c915d92e8a7d1faa5d7cfbe0ec7b1ec44ad5cded7b57c7cfeb7ad,0x40550bd8ad74ca8a7d6160d6cc2c153f7d7281ad19ea36b96b00ef32f4f4bd551ca4b20104d64e4a5aed515ac5c9643f0820afd590f1f1f1f1900826b0725,0x4ef365a4518e91bc5a2d16a7ec2fefe29aa899ee733925f93f399cf8648ad7ac54f7ce5d7cfbe69be7e733925f9be7fefee2c9f4f4bf56fe7adc7f9ceefcb59b,0x16c56236bb6c8ad9cdb3d956db655fe2d161466c16d9ad3e5a7c3988a87bd5d5b65b11455b6833bf76eed5e2c82e82e82e82e378b458ecd8ccac59b847f7f7f,0x264a26ba0cf2ff814a2692300a76adadba99c76ad7f2fd6fea1caf26750c5fd376d46a2ed459a6eda6db49ffc57451cdb14d98c56e15b846c76d90cab6e32b61,0x169f29b5364811722b8ce5c9890bad409d78409b95ea38dc8c089c7040113b479a3c387c3838a56af28e02d40b54396956c9cf944d247b4ef8d1d5df9ebcddd,0x642a9b5db9c21db6e56482a904a6ca25146988e572f413e83aabd04f92cf7ee679a85036a9125944a2af3843a6dc8c94d25a96a1752894120aa6a395d2774ae,0xeae5ee46b18307076a8e433756b598faa1108e3b55a6a2ea646f71b88837efdac7470bed56b50b591ae136088ffefc66f744d7437ba272cd3300a68137814e,0x269513e47de872cc0f861f07c1f1e498f83e19cad4e53add0ccb763781665e45dfab983d53f8fbf374bcc3add0cc98eb74bd5ba1b128470746b1dbc1c78ecff,0x7f6aa228d4281ab3726ea3cf09b78b5186d7f2b3adbb5ff2ca217cfbdfbaad338d119cb9316cdd47bbfcb78b77477cf423e0f83e3c196ee665bb5ff2dd2cc9a5,0x19b79140dd6d1cec38bd67cd815b5b5b5bb31a8260321a6ea663cc973c9dd1e8cabbf99a4ee8e71fcaaa36f16d42dbbdacf36ee71dbadd122fcfbe0346e115c,0x49f9b939393e36131afc6d85595cb9c6fed8dc6b2abb1ab3ec13ccaad2a4cc1bb76141aa5bbda2bd14208804984f771bb9a2bf5420880376bbedd8d1daa3bf9,0x8a10bf58e8c5ca5bd5a2291b2c6f47236b6a11f31daafafac94dadada3e0f8a932de2e14ddc6953fcb7837b2f8f09ad7956f26be272727])) (by decide +kernel)) (f7 n49d7_4 (GX 2595 n49m (Y n49a 805 4096 [0x993dbb35536f86ddad0c4fead13c729f2a1bf1a147a82544a9309847bdda67fde88bf976a6bca39ad1a6ea9ab42ff5be9d437db7865e4dfecc7e5a06df4ea0c,0xde4065719dd41aaaf38b94dc111f506a8c5ca5bf1a22a382b56ed2d24948c38e57fb95a8a415f2559f300400d54dde60891a9a6feb7db3357f93dbe5816a5bc,0x13108f9a872c76ad415fadffe7f4de4396b57dd5c09df3c36e08d465b81b52ad737026ca16fcfbde3ab719c5c6a5ee19cb930bad47ab5bfd97adfccbba12f6b09,0xb863c727066e16dc25b853a8a8a8c551566ea2720646ad4bb5848047fcd56e2d9370878ac5b06e0cdc1d9ee997047096dd33094d7eab5eeaa279956e381b44f,0x2e20f591abe75ffea60e0e31a7591e8cd5dbb02aec146a87d4556ec1a7617d792acfcc5a93751395754aa64a9792ca9e0cae33a66125af6dbffab68d6cdad8b,0x3795499a99ab86bd877b65965820f71eeeb18fb9a97a42f6b9d07ba09ef3ae8bc697dcfb9c35f79eabd5ce9ffd5ba984b5348957670d662115d150eb78c11ae,0x133972f0d59baa69a754375d796cea24c44d7bcdde67dbabb79b37af2fbce1eef5e917af5e6e7ca22237af5e31f5ebd7af2edabf3bd70e6e1ac60b1d06c1a23f9,0x7cfaf78ea4122d1f7be63ea2c776bf3b099fe0477c288a89a8507857cdd534f1180f1581c45fec2b387b3ce719ee1cc57cfea9c39bd5b7aa629e64865c68b5a,0x6aab8c71161011c4188f04d7bc742e3674e9b8d171a296e36f2a5538dc6e36f6345bf43ea2dc164f87552fa1a90c05c3d8ba99ac8e0cec70e7e81d552210db4,0x144544d428185d6a9b1f33530bb5bc0bcdebd7af483220405e65ef3b09477e177ac2e345c6a1f1a2e3595cb9c6aed8d4408a10b2001314f555d67efdf8c2d0e0e,0x133512e60b554ac2888d19fd4fa5c42edab58f99a98d1e45d6a9bf0a22a37af5e3010dd6f035bd7af5e331dab5f875175bd7af3c2bb6aed7e7f733fc08ec0d,0x20714755c4ddf2dd7d02ea043ea2b51a0fbbeefbbe417ef902f0b70b1ff0c829931ff7d7fea21a231d50eefa6a7c663b56a94e0e8a537f5f4e1f51b31f12b89b,0x2e34c0e850f9516385d8150ec3657dfeb8bd1d472d8f84f78ea42f3f1c186f960b9138e87c6915788d70502b7c315c818b3145615d7cafc701c59d57156296c7,0x2299ddd87415f42e0ba0a7be7d39e882841171c7fc27b0c56f760bbe9e9ae2f4125e97771965e898afdc7ddfcc6fcbb8a7aec56f66ad426417aa34c538e398af,0x22cd90298cd5f997bd72767a64a0bc0734bb644dd56b6cb1a35f6b095dbf7ef42a2e46cc90cb83a913751397c221ac24878c3707e9531dafdecececf9ee38f67,0xa539f44c245631c62690615114436b526a2feb94316afe8b1d1b22ea050ebf533f1810da69068e20e86f60805ad6bda14b2417427ca9dca1862f9319ae12d997,0xc9348d666958d622fadc8428b7bd7daad68b4e129434835a216cafb55ad4a4d1aab3d7e6fdf8c9bb94bffba822fb55ad4a6a8811c26c44170dfbf5f4a21b0a61,0x93ee669890babf025b96f09a1a471c470e0e1f13ba1a2727270a04097e4e7df9351f4898efeff1a40e7d6e1d47a3434a0b8f7ea1e375ca9abb52abebcf98f91,0x1918b54be20e73761d88c662c5aa3b592e9e3c7c58b15f6d4cc569585b162b4b25bf2fcabce10f5a395da91292cdc7d5749b126c34f20da9b24093915d2f349f,0x372cb3ed2461243c78ef2ce3d9983196186b0c8efb64a87cc9c92ed7da3cd733788c1c1c6d7458d66fd476177e48a375d6972e2699696a93e28f1eaeac588955,0xbee7dcce08796ed98ec870d666b2383743e0e5cc6132223ce735738c87071b5c046924697b06697ac7fcea97c73586470e21f82116c8f1e3f7c89c20c1c1c6,0x1e0dd2d0fdf07386e60f85adae247923ed634ea90fb9f69c8a7d34d1b235cb7acc5bc6bb350cc81931c3598df4ee7073e6e5ac6133ae023c0b1193c0b81a47176,0x5e6b1e63adf24223d3fe029d125a0439ac7d747d73a60e786422038e2c78f1d2b1c7b1cf5c7d78129a4b10e487e46698f1e39a63c77f071ccb4a3838bb1ee176,0x3040cd0d2e2f2cc4487181ce6ce5c38c1c1c1dd96a6a1c1d6220b7931241c1d34c1dcdf9bf3780d7cde0d836d296fcfebdee68e30eb9830ed438da9a6ae5cd94,0x115cbd8309ac111ed63ae5cf9c5f5c576396b300f0f55bc3478e78dcedbc34348ea578b80dd343473877f3abeedf02abe81138e6a4b58e04f00a3df740aff3834,0xdec6e35b9cc9c92d8bc940c886f5b1cc5836971cad2e1b40cd0fe769da769442655cb1cd0e5b4ed3b4ed3b4b66d6964cd8767a95a53dc41b69783983d4cbbabc,0x463c62f1f0c9499981140c888dcd983120c1b4b8e5696f88c4a735661905f31dbc8a7347a8310cc1475c4725268147cc1751f1b7be1575804845b65e54aa6f5e,0x88311058cb862e3331d90e78d8b2a77dc0b88dc4220575cedc5d305cd708911f6a39d3ff82d2ff531c1d3fe18b9cbffbb651289715160fe1bc89920518f0b9c3,0xea540c84d0d1e1d469f9b36fd24d235d9a766850a0a5980f435d65922512873e6c5905a5d7998f99214bae73d7b1731d2fb1e5e5217c7d63c78f1cc65b2aca65,0x415c876920fb2fb54d4234da533ffc8833449bad56ab1f31284eb4dd49404c2d330912c846afec7dd05abb1dacdd4815e8987c6613cfb40d40c686888acab963,0x266e97b575721335ff9af4aa4b1757493ebb99b36447a3d31fcd3fec4d056d08ba8f1f5cf05782ba1be6ef6e6fcdeac85f6a9a697dd8482cf67b3d9ecca2194c,0x146bfe91bfe9aee9eea2ea23375d31872fd27099fd2ea2ff9fd2e58ccfe96f6f6f6f6f6f6f3ccdd24e4edd353d5ccd733fa66a278f7e92b9b87bf8ccd3334ccd,0xa3551ae709c2709c237384e1384e1fd3dd45d4476eba7baf9fa4e19a3d9a7dec7aea4cf1edd2f6aee54e6ba78711e9f36e465d39bfbf9e70ae8e94db8faf88d5,0x2bd04f12eaafabfb54b9750818742a987be3330917496fcbf2ae2c4156a5712414d403cd979ae605db9aaed8cf7c56825dd78afc571247d1990bf9aef2ff774,0x98a4ba12a5f4fa7d3e9cc057b20c5c6d4c8fbb223f88f251c4cd64ad7d31e62bd7af62798b162c4aed4b1628feb23169d5559769f4f8b133fcbb4e4aa921a5a7,0x1c68bac4f23af038e6c51f31a78d495afb89e6a44f7af5e54bcbcf31af2c8fbc8e7e66a3e0b4f1a4649f993f32ae339e82d9b7e8366ea47fd8c14b422e8cd4c,0x3fa3e694649f98fcd5649ba96a5f9b36fcaf7b1bf054d09a1ff62c9e1fc78f1e3989ee9f4f7f88c3e4c5d65f2f95d895da969f4f89959595cb96533162c6c503,0x649fdf3f0fb23cf87d6e9849822496f5b1629bab4e223c75e6c24c1125369dd4dcd1296fa9ba90e7f9b09b886d2969769f4e63e38abd92c9a9620717f3fbf7e,0x17f7f7f7f7556feff1fbcd9278f897afc9ef4d34b2979d5dcdbd7af5ebc632956ab55aad56028fb94e5394e5139393939971beac84c87937526cbc426c27ea3c,0x13612621b4a5bfbae298bad37597b1731d7965d8f2f227057a3ac78f1e3b4cb65594ca22aa38b16aeb0d5d8ebcdcd8d44e0af47d486b09528b0e7cebc31e3ab3,0x24e4e4ef01880f31564cc44e2fa1bf44bc362271c1c27d4fd5d75e2c4ebadb7445f39d66f6393939393939393992b784e24aca949c016b2505a6ea40af45e48,0x997ff18edf75c678251e21cad4e57e5ff8c66600f0830875b77936b7de47791d78dbb7dd75c77ddbeedfd716b8b5c5ac743adf022702270278044f7dd022727,0x99cb99aed6e6be3b1757e2b895ffe7787fbfe6f7c2dd2c995ce5cd7a1fbf2bbf397279694cbb2332ecb232ba9f4b55d2478fd552ea55ec13a21d75dfc5ac7d1,0x104a300c88fd71d919f3b73d9a892051abd04807aaedacf7f1679a85031935f21cd05c8f198557e5f9566bb035712576a546e5c2ba4ac2b9a76e6d4d9204dc8ae,0x26027c219d4cfde8191fbde7927fdbc98b59bb37f423f41ef30aad56ab55aad56ab55aad56ab55aad56ab16e2bca954deb31b8d175403e9bd03e847ef5a9a857,0xcd6565656565337d6f6f6f6f6f6f6f729ca729ca65126f918a94d3c10e1074ec8d5cf9c59890becb2cf4089eac09fcbc8112888f1c1f51d1782bcaefeb7ff7a,0x1bcededf447512588ed0dd110eb7bc9793f913f913de77caf790833ca1f1b3eb01063ef2f224aef560caaf2d95d95b2f589d121dfbb33271196fc9d97d583b3b,0x147a527bf2791e4ed6e4797979123c9dd04f1fbfc27ea7919def979797979797abff2f2f2302a2d92b941a7cc69c423af79f3b43d8df71cbf58f1e388f56179d,0x5ab78f6e4aa926f6fc26fc45fdbdbdbdbe5c5bb56edededf6f6f6f6f6f6fe847890852009db18d6939393afbf246749613f5008cef47071bdbdbefc71bdbc478,0xc8427906d3a0cf9f02c7d69d004dededee844a42414837b792903c961bfb10fd3045f922e78965daaa92fdfbf7e1a4150e53f5799b118b509c9edddb5a13b73,0x709a8bf685215967e35f991d7f3754d25fa74e31191d29a5e18899f32bcbb67ed34fda799f6aece8f4dededee844a90bd0d1c9a11a1115e8b7b7e13a9a10d12,0x4cdf798667ce744e2bf89e5dc7797df3588d77b9dcfa2b0ea25b0a1365f31f7a6130f90fbdeee2ec2664b229e1e55f2acc1bdebe5bf7ba9ca24667338ed42bf,0x9961869a6b354d2464e9ca55e96ee2cfae7de3cd38fddd032da79226449393e39ceee0dcf7d0b573b9c4b2f32e7c78761f399c6cb9dced702b14ba913aa6ed3c,0xbc13dfc7efc9c9d7df93ea6b09d73a2f2c867fc8fb5129129b285f32115299f97117c5210a30ddef9ec49baa69231b8478fd8f880d508f84c263e2b13ce3b2c,0x44a6934d35863cc2534918a94ad06c1bdffb2e7c65eb9c8437399c101c75835b2e32ec3d2bd6bcc38e75bf9fac465cb9df7d26bd8dafdf465ebdb96b78fa2c4,0x5098fb65a8f8984efaf6ee4094d26475fcd91322644929a48c54bbcf27271115e893c7eff09f3813db39004392070707070707071096ac2d47eff09df5ecdc8,0x1c7dd512b9bebf3edff6a25213723e26a377cb426faf74ccd44a6d4c66a252422a98a977a3a91d5e6a26add0f272713cee87b9666a89466bf3e4e3679bfed44a,0x3a9e20da9841211371cd22bdcd4fa279df8488efd41aa9defdcd37ebe9b76b97b4644c89253497ec73a8e5a835449c96ad6add09ddc9bc422009d0f7cdd10ff,0x3e5e5e5e5e4ebc3a83545a33a4b56e87ba848409f19813e2b616d47070711da810e0e0e0e0e3aeeaee03545af4f3512f881bbb5e6af048fbd9f0dbd9f09ba0b,0x5bdbf09a25ad50840462f92d09f29b5f3e048e69d0051d9fe894ea39123c9c96b1f6b51bbb5135a127abe4f90fc9f1de5c6be5e5e5e5e5e51635f2f2f2f2f2f2,0x5dbf744befaad080f197e26d1e68f7ebdf253491fcf73c89ebe6d1773d8fa38488242010e18fa0cc1c3c0871d08e451c48c021c1c1c1c51e6d2f937850a2bd1,0x8c79f71be57386e60de1d7a694d2c8095a80fda7def452c9a2f0f08d177b68af977d96fb0fb3fafb6d1b58c31272897ece673f6b87d6e954cfe62e9be86fd7,0x516a41ba481e88dfb386b74739bf5129bb7bd6ff5bfc37f784fc0f846fd7e368dace62cc4a692fd106e457a3ef5d04a31f0f83e0f8f0ee2de14b2fbadd71badb,0x1109ea1a11ad513e427e76d758cfeada9a633d129a49ca4c2623ead8de347d1f4291774778984c77a5a376399f99df7f471ee357f71a452cda31d17e5771fcdc7,0x310a26746b5113d7ea6d6fa67f76d4d6533d6a49f524e4a6929adc7d61108808848fcdabfb8d6b7ebd09fa1b438384a526a52246010e0e0e0e1f5857c350afda,0x6fd7a13f5b6bb3faff0d135e30c4a692fd9cce1f583acaeb2f58fb21d597d583f4b3d9595959594ceb6a752bc9f524fa927657752cba910627bad60eb2bacb10,0x173277c937929b7ebe73387d61108813a24ef93e75376f4d6f6041c7ccf449bc94df1f13eb088443579abe57d1a6b94946c901ee43cc256597529fa7defd6ff5,0x17f7f7f786bbca06883c321d4402104013f73021c37752010e49022e43d1c38dedededef00816021c35576d3f7c6e094370fba88edfa1befd8c3e997fe721e62d,0x310883c321efd4deafa11534d218c90c316b9d31416246129add6f5def76d746211046f586a2c372c2614c629dfbdb9cb154a292a25448c25564dde2f45e3be3,0x24f6efe2edededcd5892dedede4813725bb99bb7b7b7b7b7b7b7b7b778bd190fefefef0c422144be64010e1b624021c92049c8046010e0e0e0e2321da23bebbc,0x1c708ef43e9d7ff6ebad1bf012dcedde93c91e49a7f53c42204e4fa99abb5fc9a2383864a48810e55021c1c1c1c2555dafefefe8e55de503441e1a41e6b1fbf27,0x142d086a32dc8046eb0f56b87fb6e7af56535449c9c9c9c9c9c9c9f1d6f4403c457d1bb4f2eb47d71175f3fb000ff7f1bf602da9dfe9b9e37346ed2727253497e,0x26253497ec35bb5ef4357d5b7d5f0d944a2507d704d7953c8066f0d1f80c61d1cf9b9ab05bad9bd6cdeb7adf1f177d6a8a950fad5a75dedd7d6bfefad51b9f,0x190ab214fff0cba3649c42712e924457d8cc0a33ccdd265f632dedededededededeba5966de9843480de5f0db5b09d6ff54512dbb83fd97fd80e68f65ff1b9b3,0xba7bb20ea26375aba59ff030c118c0bb44a737689489489489425901bb745d1b2d08e8974fa22e170b85c2e140abe15fba4cdf64a9d1e9d1f74a747a746058,0x19d2071dc65656565f2f227f22727272727f227f2699643c9971de4ed6ae35fb50966d1f489e63a285034dafdb9fb036ff7cbc89fc89d309890aad5d2f06d74,0xefb25b79b6e7df3edefdb9f6e61257123e3ed54a61226135dfd676867c21b36d4fa0759393e391f5afe9f2373ed2fb376bc2345d108c832c82344c0f352bacb,0x31ffdd3a2dd4e3ef14ccd4fdfa63cf0f9da5c630b9e175c7925247923cc7923123c94dd45dabf096c2fb57de1ddf6cb423c331229148a5ff56063ebf569b7cc,0x5e69e417ddde978d6d4])) (by decide +kernel))) (A (f7 n49d7_5 (GX 2595 n49m (Y n49a 805 4096 [0x29c669f8345ff99e3d1bf64c99350a387af975eebdba416755790ab215e9f5d33a7bb20ea27375a672e170b840e1709f2ebd3385c2e170b85af75ed3fa9d4d7,0x1792665d32e99d4fd5e45b29ab487533340782acdfe4d71a3284c9a68867fcd7413ba26ba26994265d022692577dbaa3551afd933fd9c35d3dd45d44f6ebc7397,0x19a48f7cf2aef0d0d990853e08ca74acff9ae83243ee76f3b7a46a8ba2ba2a1d6f10f1fb390fb845ebd25741ee83ef3ae8bce81061290484d5481d5697e9ba65d,0x1c5f6929a48f14ab0c55577b095e9bccb4a3cd315ca58a5f81b705350a087f9f24612305290b6afb4bf6de55b4f30ecb1a2d7976e50eab4a5d119cb9348d7cf92,0x75d65c9b8186f9a5d063a1d81ba2f2ba313e5745f260bed30f85c87a36a48de85e617f5bcf358577de9ddf65247a565ae46eabceba265da33972652de5bcae8,0x4ce5c9aa8e0e129a4a6affb470f5ed1917f200a76fb68be8b53995d808726817e5256a46e43d137a06bfcd7f1c879f77d5eddf7a677c591629783d437a46308a,0x4c76af76b01bfd22d85aa4a37e3160198a6a1410e04380253494d5ffb58d62c02d809b0037ae758b873aaf5aecb354e1cdc25b84370772406391ebdbceb68b5a,0x1d84deac5808629a85032f025e8810094d253515e8b023457d62d43320645f3f06eb7c1ed58c22888537a3b88c03b7b468691012f4408f958162332004649821c,0x1606721f2dbc357df39df9b201df733069b7f7efe6d854af1032df35cf97e9fe23a04744d744d7434f95d17c92bbed31d135d17eed5e8b51bfd5f5880ca1c094,0x1247923d1ef45821bb6b16a1990fdf808811bf9b71180c735d490f0dd8de1f49cf8669fe88108048814d029a664008c92570e7e029a057ea50d49dc87cc6d303b,0x5f758aa5944979d125e74491e48bad69048c3c0782aa953529755f65bec3eceaad64e2e1eead62e04ccaaf3ede79b76b4506fb8de55dad252554955d47ea3ed6,0x28a5cb452d9c0db45fcda20439340bf112ae35f151979938f9eb1f85bbd8afbcc5eca24bce892f3a248f245d6b48246112adb8a91d500cbdea2f1558fc2ddcc5,0x1247923cf94ada325591a85a25aac22df61c81a40ce4ce4c63d0369149bf33424ba6d25bb81c6d3fdb680870f023c94d24d21ad1f56516bf40870f4706228a2da,0xde97d96d4aaea5545c0d9955e89bd0b692e1a5ab81a6fcada3350d5dc70f1c68c7811808f023ddbe7448ab2a701e4c044088a452eda22c0f3460118a04380,0xa963ef2ce3c2b5f023009d858e48391c0a4028ef940aff380231dbe7fdacfea89d43503011148a40b44581f68c02b440870048f2479e03c156b2a56d112b093,0x1023c2a05552c68c87d655e9f4e116985d9ec1eeab9339bee22eabd1bb955e7585449a1c935d1e4911cd2c2cd839c87da77e396c78e5b7dc41c87ac770d1f347,0xbd4391e91841e5d929094d1c1c6e468e440881db55112d389061877a5f6ddee0d21fa7dfa62b91c8b48a6dfd1b466a180bd0122495c39f80a68134690023014d,0x16e9cb927e47a6723cc325fcfe4df9f37f33d90c92dc2dcc55726726528ba7a57a90e0e487c8ff4cf1dc8648103041f9996e61865bee3726721f4e79c0eb422d,0x133931e6416a904f5ae422ab81d64a6929be5e5e5e59ec92ed457ae4ce5cb99772e4cdd39724fcd7a77a97cf9bf8e4f91ff19e4392d66a76552e4ce5cb9335d9,0x19094db7b7b7b70a81255676e6472e5fadb969a92faa72e5cf66b172e49f3deb98a25fcfe4deb7adeb7adaa7c6e4afecea824aabecf92abf533daab7af5627b9,0x11c1c253494d6e5757dcf4125ac96d52d6b17239aa690d55619d5bee2aeabdc3704754caef6f6e825e60553024b592d41041ab5c8e6fb93497eab89baaf6ec512,0xe967b3cde41baa14054546f32fe7c91ee3dd34c7bb308af3256080268c00b4579e830400345ffd968a6a66fbcd86dbeeba06a17d1cd91cd9ed5b66d448af34c5,0x27db9e44a9ac0a98d7c54fc8fcf155e57c77a035de51180602ef60c56f068acc58207014c56e9ba6eaf120455e47f9175e3fcaf738f230c91ea00a1fb5512d97,0x37cb4d849a5f73c937d557c9ff7cfe6ea9a6d3cb9ff63d887d144595c3a0779eb24515454afacb6fafaa8e51378b2d15ba6e9babe48882ab73edcfbe7dbdfb7,0x3d69acaf0c78d310b0fc9104cef351fbc2c8b09e3e30de3ed3a4d9d3a44d028fcdbd3675eb268118ca4dbdf523f566ea9bae3169b097ddae53ca251226ea9aa5,0x322d6b48c7595d050c9cf89c4478ed0978413b74148dece04e051fd5832abf3658276ca2c8b09d15dd9050c9c61654f6c26f979489b3a6ce9acb36732d937c8c,0x3fbd29f3b3327df63fa8fbec73e1ad787656e88e237bf109c0a38833afac5e8cf5f8fa3f20f1642177d515210b5c6931fc2414f07a904cdcae146c635d2faabd,0x7f7e34836126088fdc85d09344781866e66fb90372b95cae572fdfa5efa2cdc6fe8c10edfdfbf764466ecdd90888812e230c1f5e1dc71bf8a3e2578678afc60b,0x2f2fee3ab302308d1a6df3cd34d2675575755572bf2ffd2faabd315ec831f2fae77f4dd5fabc12e906c24c1063c43575cae5fbf487fefc23f63da7eb95cae572,0x6f0def1820c97fcaa31769f4faa6e9f4e6d4166565c24f1065817025c62ed40fefc65eaf4c10653e804bf82e6ea8c0ae2109ab461f7f363ef9b9613fca3e455,0x6ad56ab61260810fa4ab5693d171a4a5da7d3af53ca041063c6b3c4bfa5cfeca08b84100b3c633ccf3bcda99e2d98bbbcc5c678a662e2ed3ea9ba7d39fc87de,0xbb1ba88d275126a2341c5ea0d19ccd24ce80d0d40ddd74c6e83f16bb86460f4fe13c732a21a1a6df3f36a520bd09cb957b6944192e5bfbf7efda7d3ea5be882e,0x104cfc6495c0a78395a8a7ea072fd220a7f4fe9331533209988c6691fb2edc73ee0bdb73a6be09d2dd0f5fa83f263d86063da8a83430332178f7c15450f15a8a8,0x3de098f2699849823d3ca3d4a3c730fc5898b1d4544939e4d9e64d423e0f8e56a72bf2ffc67f3fa65c419792678728e264c277a5328e9cf22f533358ad8624dc,0xd928b1389d8ed62f6e48d36983c3f0fc3b95aad24a187dfdf83b7f1bf18c04c90406fea878f1ec8f38c9245a593f29eaaba3ce915e46a69d46f7ba5fa925d491,0x1af25d3195b4a6669915ac6356d6d6dd67cd86d6d6d32f2ac529164ab3ff0eabecfb6640a4266ecddb2dcec453a761988a6e72be475b0ec7b8d4818b1c99b92b,0x4f46ab487e553a7634b5b33a74e9c26367c3d37b56d6d3bb970be17c2ecb0be17c2e7742417655da76f6570bb252d725b997159970f150e1b816cd813a66a16,0xb232f30e89797687e0e510db3a74e796739dec86cb9528dbe53650af97cbe9d3a74e4a598d1595cb913891d34dadaa5ec469d6850621db6b571a52e6d318367,0x2bdb5b6ffbfeffbfeff77177f99142ddbecafce3ccde4a657dc9da3bb6452e94bccb42d09567c459fae52ee0caa1f8395081b1b5b6512eb1d9d0a72d84742df,0x1057c94be4af4747461520a5ac62e3a59616da19ad92195fbff640bc3f4b6d6ea14bd1a24533f3a74e79b739de997cc33a52bee3cd315d8bb770173bddbfeff29,0xea1415f2559fef1d1ad1b5b58d1c1a3b5abe5edada4ff7865baffbfdb5b5a335453de71b29ef58cd8b65c07d10817114587df58cb0dd4d868b1421e0d1b95a85,0x1d5c35dacbf0fc3f0fc3f0fc3f0ef3ef870fa078d57579e6c6ced245864dd4186a5da33f2e8d267f198d5d43cebeb16dadd5f093c81309eb197cc35a3b09421ca,0xbd43f16be997a772191bc61e99c77a56dadbabd235356631c3aa09f70cb863d1b154d1a1e0e9f59377a27ff7ceb8f7a16a68c5b2e1908f9a7a0669bedb072dca,0x5dd5b2eb7fb011a53680751af26169df8b99b88ebad6ea9bae6a5da33fff0c5eadffdf2bb1ae3d53aaed515ea5c7eac78f1e4adadac72e0e59393af6d6df1f1,0x16553662ba2a3254b1e3a94464362c7880656cd5156d6ced48ac0d9ec71c7a9d7bb4ce576c4a82dc0b6436924187760a78cdd2c8f2644359bd7808f4d5c698a,0x2748577e1c6e3674e9d3908b44bca954f4a8acf2b90b8892b836585be547d143265bd22f23223b35b1a47d1731ca6cc598afc77c38ed4ea45111d4b1e6284fd4,0x2e5ccba5d995925d43d7b2340d56dc8181d037025670c663d730e2e3edc2dd8f5ad919998f9832f58d915c952bb4e910bdadb5b3a74e9c237eb2d6c6fd15a6bc,0x1922449b129fb08e97d705743afb24cba5f5c15c8b522b23ce9d39ec1ce7ceb85570577cafb0b7ad223ec94c0eaf9d3b1abe74e84073a74eb31b8d5f5911aec65,0x9993ddc164a8aa8bd8b7226082f369b1e5e40de41694aa73cb2b273bf32bb6254101bdaed8c4fbf4f4f4f46486da086f4b4f69eaa7d40cece2d3e849e9d27487,0x15ed4507f0b70b09e7922df8e68bd8576be45c0f15794c50e56a108a40a457461bfd65d8cbd9418382f3ecb08ae0a4e5aac54d8a26a3ed19f9d3a73d939cef576,0x191557637a3d1e73c55e85e821e9d27422a7d3d2bc9143a3fa0dec2bb5fb3eaab1e68a46a38b1ea98f66fd1e85e7a1d0bd3d109b3aef412fd7d73037bfe73c5,0xf0b70b584c968c37facbb5f22e183d83c2b8422b8c395abe1299031230dfeb2ec68e07b5726cb00f68fcf22644af8f9396ab3ce64b63e13d65d8c151769df31f,0x3225796c88fc8ab225de196767929b5b75652cb2a99ab7dedd814ddaf7b5ed43c23343c3fbeb6b94ddab736ae6a6ed94d8b65c002842dc17acf6bdabe3fef4f,0x1f43f31ef9684f4eec7d6084bd34b505745f4f4d6f9e2840be9af5bea366d6ea4a5a16ea67fca1d558f5457b8722644af6d6d654708ac9c9d7b6b6d827cbc489,0xb46bed6126f45b9f355f753c97facaaea0f90f78e4aaed8d704bd10d03e88ba093dfff763f1bf1b5aa2ba2bddbd6a98e8af74fbb776eedc2dc2c2915a097c5f4,0x402a3848ad786a2be037c167d8c84e82caeda02105d10796ff5959d44921e3dfb290662e56a06129783716e82056a0d5d431e53fce9e2aabdeb8e8bad897aa5,0x1d4cbfb00ff07f950c4b0985dd5ec1e20ca74f44cb0e13da8136ad6ea9b00753a7a2333766e690542d45d6c77470a2e698b8d254e9b57b8506541fd272d486c7,0x1f48e858f2a16b9f9d3d3d1950b68994c277bb34bd107ebe237505e3af6a4d6111bbddb55e883f5f0d9e638547a9fadf3df09820425e8cb12c6a84bd905e094af,0x1640d64187b1ddf77d5db1d8d418925a42e615a3a3765fa79d54f5c96532b87ad6ea9a1f6cda4bae572ca1d0c5ceceeccacd31e62f56e2654ca9953299068f4,0x5dbc64fb6d6a9fcf58e7e8c6d2fdbaa7ce159852f52a00d00d2a9f4d3cdb0db359d307edb9189a795dd9d2eeecaba23759d9d9d9d95576e85acececececece9e,0x16d6d36600f01e439c41a832e095a9b1c66b255fbc87d106335fd6606df1396ac5ae279a98b4d84e9db63e0b04eb625e88be5a6c27532f26185fbb1f8cfc6335,0x3142e5f30f96cf0fa65f290fa69becc2ccfc7d77a70d19f456b97efdfb548e7823c5add5df55a2e90219f76874d65d559a632b2214ba1f5cad5debe4ab3f67f5,0x7119333daee5ad19f97554d26d76a5aebbb09d73e7b9af9c4f9321f5a78f9ce38dfc421deeb23e6b3ef98635aebba43e6392c88f1cf135c69bee56ab0eb2e259,0xbbd79adfe236b26b98751311ba5c58b577baf4ae89abe75f40852e89abe757cbc5add5375c5c89ed6131f6cd5349b1294c8357d2788c98cc4e698f7681e3e8b,0x2655c6dfe36ff52c6c98dbfc6aa5537b1b7f371a26371b8d575966371b8dbd571b7f8dbf576c098d131b7e871b7b1b7f371b731b8dc6abb162c6e371b79d075,0xb699abe75ef])) (by decide +kernel)) (f7 n49d7_6 (GX 2595 n49m (Y n49a 805 4096 [0x7f7efd7244c898f1d0fefdfae572b95ca3c78e5a0e126f449d246a5aec57f8dbfc6b972cb8de971b98646371b8d650ab5d8dbfc6dfa1c6b671b98646371b8d65,0xc947d85d725d35f394995a16daf9cfda147d464b9be65f2ee5f55cb4a326bdf32f970397d4738f177eb95cae572fdfbf7e9a0111c27513503e9bb95cb95cbf7e,0xdf3a4e89c1f33bbbd3e0a4c3035406a7ed7d0bee171afa194dd270bb7135f42fb3324be1de4953a06742cac1e383d6dc8b2db97c74abb32b25d89a3ec2f347d,0x730408405c68b202d84db1aed899b1b0fbf943a920f077290942295b277e34d8dbf8d79609f4b62203de0b613b4aed8d87ddb2edef1d6d9e937e4aa0b9237f7,0xc5a2d168b459f36596296749c29ca904f18647e3e3e3e2d86ce1384e1386f7f2ff2ff2ff2ff2ff2ff2ff2c8dad9eebbaeeaca267c12e7e74bd7af5ecc360b982,0x531dc52b7d865dfacafb2cc329baa69aa82c80f216cc705ad9a8afaef820fb2730ca2e858d7e687d67173062283e2c88730b20a6d862c5a2d168b45a2cd88c5,0x1a7d78505a8f02f67ecff029e1afb948a53a83eaffab1c4c799be5ffdeca6ffafb2cfec97766d15bd80a48a12acffabffbd325ea2dffc119594c8264390902e,0x331b3e77f3b6b6b6c523d45f4f4d5953db0b03db8ff3b95a8a40bd9fb3edadadadada525456d6d16e253a8b607b2af72b514817a7d164a483653c229d94ebff,0x1384e1387bf536b7c41c2708e9f4b62203de18ae0c4220a7b0fbb65dbde3a3f51e08aae371b8dc6e371b8b6b6ebca8f8b8c79aae7b83d83c53e7c1ec1ec1e65,0x186b6fefefefefe709c2709c2709c2709c270de6cb95c20fc1b5e21b9cf978f1579d55b9579b94415e3ef5ebd7af0b78fbdc03ea7290956ac2314e1384e1384e1,0x1106d60e5bee33cd5dcc526750da89a98fb6cf539a38c718e3d93c172b537c3cc79a411f485cfd4cd514e3c03ea728878128dadfd6287da6f082501e0c55098a,0x16d6d420d6ffd6e3716e9417ae81d05b5b5b5b5b5094eb71b8eacaef6f60f106310b2a33c0b95a9b186f6da03120763a07f55e217dc41d50ea73c88ef77506a6,0x3ae6041846635bfaaf312086f6d7af58457aaf4408dcff06afbaf807d4e56abe3a11b16ddc18931328944a17ea0d6288b37cdf37cdf37cdf37cdf37c5eba0741,0x7955820b85b858f02f2559fb3ef052f0efb94d852e8a9e9e673d7b5ed3fcee5394e532803e1f0f87c3eca16128f0de4d199bc454387278e13db0b0ce20d7f6a6,0x7bb1e4d9ece9c7f9f879d3b8003e1f0f87c3e1f0f87c3e1f659d673d6095e1bcda33b788aa70e8e7c654f6c2c0fe16e163c1155c6e371b8dc6e371b8dc5db1d,0x2450951f2efe7c1ec1ec1e65516746179db5b4f2a7b60764f1fe72f62a7a4dadadada6136b69bd3eb0eecbd10221cbdf79a0b54d511e4c2c94908ca78455b29,0xbaed3cf0fc1cf0eb39e0e787e1e74ee1d673c1ccf8ec966c3eb0ae66bc5140cd732ed6cda499548cb973fa7afbfcb975b3645b506c1c8e19a1c9cb9b45706029,0x270c95cb93cf35a0b99eabfbfcea4c8cb94cfe972ff2c9d5741c30e3f99aea2e687205b369368d9b60b992a183f06bb6264307e746c145b72414ca60a5f3741,0x5b59b9a21fa40c5b7d919919f7db66cd99366cda4c1db369a7fd8d732d8fdb363f5c7ac8c4fddab086c2a76b66d24caa465cb9fd3d7d32ae75b3645b506ca59,0x5f89cd0fb8afe23f6b8409f98182fabf6d62d3393484bb972e70d035117dc183d6cd6c35ee7e177b913ca15c41c118fc079cda862d6a323441f81da03b0d6d6d,0x4cd4c7e3772ecfefdfbf3972e595cb2b90396572cae595cb2b99f1dc6b972cacacacacacacacacb5f0d944a2515e512888442207d77bf4249a2fd58d10d4cd4c,0xcd3f5e7ed2a9a3fe07e30d707bd3d25ca1a698feb993f01fda1fd7b43127bab82bc515efdadd4be6801c0268e547a4b9434d35cae572b950b5a3e672672f535,0x173c1cf0733e6367c3d3686406514442bc95e28afef6bc95e288833b3dadd534ff87620f63c0ff81fd7f7ae0f7a7a4b9434d333aab87bc41906197eb3b39396a,0x537d133b386a6d703a484984686d0ad0a4ff0d59162da27b1d51f37ab8afe6dfc9d6675699cee48bdb366747723a66bb87bab82bc5110d8e1b135cf073c1cf0,0x4f65ef4dc7a88012e26dbd4008aceed369dc905489b96cd9d389c51d286b6a9bca9bc2a126ab685b8d63447567cdeae210fbc5a7b8cfcc2ead0a69375436d4d,0x31f3f0c1fc741568e82ea9d541824228efcc7163c74de71ec8f39f91d604b555ca92f82c4d9d389c0bea176572be4696be157cbe5f26eb5f5917cd7d8db37d65,0xfa0108cc55fe8f40ad33c386c6a08da717708ed7ddc9c2da11a15df5c3f3aa6451330c9c0df999e67a320e9a6fb7e56bcb45050e082c82cfeed41d5d4f4f4,0x32109f9dc97162c468e69d38fa6ce9c7c54e595caf91a9af855f2f97c9bad7d67ecbec68a9e9eca44cf2ca6e26730020f40ad88a18944a178a4e260d879043fb,0x3a9d493d8553dcca7b99753353109fa59fbec78f1c4a53ebce98d4ea63f9cfd4ea5954567d94fd4ea45f38688ecb17653eb08eca7b2b2b2b2b29a5964b8b155,0x74f2e5dfcf3165512b594c2f3b6b69e5f41405589966b28257dadd4be51454c8d10676752ce9a8a7d5711a69ad6ea7524e9ee9eabacaeb29f67ea725d3cbdad,0x3249a97cbe2a88443579ae2c58a3f88b4d54f9de47f9e74ef3b3d3033635ee595cb29f634fe5d9fb457bc6bc239b46b6f115ede2c17b52fff1919f4ddfad9fd9,0x328fc6fc6aa8af34926bdf72fdaccbcd249737dcbf639baa6c81075aaecececf5e3a2a8178475681b01d6f4ca251f8df8d26a5f2f8a90b6bc358a23e5c5a62e,0x115ca2dd81646853f8aa9bca93845bd614d57e50eae572b95c815e1898feaf27efdfbf7e04c7ca9864c33566ea9b2042aea18ae0c422009ba5d5a06fccd5db28,0xf043ce6f6f6f6f27272746c7c22c9938c37f36fe6dfb7ab91caec588fbf9b7f37308a2ad17a123a14110447143af9d2b6802a37ea9a43d919a7ef738552cd02,0x3fbb9f5aef4310880b31d87529b0b57c98630c66b3754d4a6ad6aedae2c4220a7d5a16c06aed3cb7b7b7b7aa1b14d37b7b7b7b3f33a42a1b5f09b3a74d6b81d2,0x38db31b62b9d5dcd6be97a22f0c21154fc910929f04078fec18630c66a5e8abd0d155e488442433501cfb1fd831130c66b3754d4a3a370c278488029e1d0e8bd,0x1326ea556ff862e54e155898b221da16414fe2aa6f2a459e16f0e8758d149e20993e3a696ec2186e6a9c6aa6f1d33272727272708635afa56ad778fd554de54de,0x4b6696a1e47f91525a2cf497bbc7466d29b862ac4f1b26371b731ad3fe35538d54bf2e36f0bb0b1a2e35f378cda456a526291a7f9aa9bca9967a6defdcae43de,0x1106681716accd64d536c22110d7f6b65965829baa3aecfba2110913a471638afe0f9bd13ab2eacb5595966ea8e1021eaf86c78f1cceb1c9d0ffbf8df8d5454e,0xea66a65c8b675711a69aa9f3baa5ad64e40eaae2cf3d92c8106b072075571479eabbf7e90391f63a1e623d90e92ab1b3e4abd1e3c3aada4846d716aeaaba43cc,0x27eb5621103ecfeccff5615deeeab10886a26a8e427f57344b8b162f462131971fd1e23188513f531d46e3f9bc469baa6c8bcd21e669a099ecdaeac4220e24cf,0x4b4c7f97a962c41094577ac50b2bdd4cd4c7f86f3e665eabb99cad899c9b5335325cfdca6d4b7db0ab5f0dfd3353109fdd8558b1621294fab5baa6a7acacb575,0x71a6634c46e716edd9dea58b162655f4dcc1af4b233233fe352ce8ff6cb4fbe799e19a0ddc7fa756bb96d57f2dbd70b4c7577a962c410bd56bb96d5672d945c,0x9aafe8f47acafb94129cb7f533531ff9cd0fb21fc97f529041b162ab10886a0ea655c58aad772daab0ecb7695c2d31ff5ea58b10436955aeecacb55cb2b965,0x711a698c8a362a442d49c9e43db65abdd91d2dd64045c327f9393c7cb5d53eabf5fd15000e19e769e4f71c8074168570dec8840a7757ff65ad061a1182e577,0x600da279140d6005977b1a91a56c38b8844028005000a04b8143c0bd88e64718cd49cb54dd456be8d10a1a1a19c3838844140db4e30e121af1691509e01c453,0xf7deb51520a53b5438b343b5f00cdd06a881103bdd9106a88b00af506b72403a82ee835b8017506bfa077bb3a0d5100b008c9cb521b71a93f4f2bf547543c013,0x1f5ac7d5a3e215c81d7c89e01e23eae404bc48c9aa6a2bddb658d10dbeaf86bb57d12878077e2f2c16a29103b5aa5b7cbe021c8a954b62468241173592e3563,0x448876d075fd64009af7dc0443391a0ebfadf00b014c9c9f626ec0362211c61d8726e71ae5949c9c9c9f601b1080c2847468deec5f6744e8ec58dc6fa331b8d,0x3a962c45b9ee9c31d2d5884435335123f88b413753a954f3eae0202ddc90dc58b1236972b95cae572b916840f91a43fbf7e88440defedcbf7efdfbf5fd41adc,0x4a65ff39726c17d534d6359914d9f72c254d15c167ddbf764a4f3c132b1c4d34d21fb3b3af5514d9fb7a7ecece7e63f29f7d4b590ed2dab10885c3f5474063,0xc8535e5d1d9c06b7339ccd77be23dc61c87dcb973c17d9d23ab47068783b2be6f35cb965ae0d62d688860bea9bef9ef8e6128d7a5cd7c3417a4dad9a94a303,0x1923a1f9893faf8682404200ebc2fc511f9a5a6b95cae5723374dd02629301c99cabd72e4da99a9901cee5d9fdfbf7e72e5903de128f74411ddd70572904483,0xddc4e4308bd65779f4e7d58fab1f56d7112b9ed7b57d42ecaeb2afa176575971b7f8d9be7c6a38bbf8bf78d5f21c6b2f59e7d94f6565656565331ccb26a9b17,0x4fac191965c3f0fc3bb63bcaac10546346326c24cbebc4978755248b25d153d3ccc96404b82ac88107e20b62c410367af6bdb1fcf82fc305e6bf3771ef6bdb61,0x9e252ed3f0b857d97aab5df85c2aa85a3d5160559fc2e170a3c78fc2e15f72e7b3a71fd6e1f839e09eb9e0e783b63b650ba3c3b2301bb8e13db0b0efa8c68c4f,0x1f4f4897712cf8783c1db4aac1b155f87f7e1e269f0fc3c1e0e94e0daf1132f9537cdf37cdf37cdf37cdf37cdf37cdf37cdf37c7a4d56bbf0b852e859daa2c0b3,0x7d1e7a7a57f4af8693fe8dbe9e912afd1b44b1db2cb2741730598267902057d243f45b625182db5c1aedb1005b6c2a9e50e89f27c9f27c9f27c9f27d515aa23,0x136b7fa568d7142c9c9d7c7c440cb4702cec8c1684a7922e572b95caee06414e75fbf7efdfbf7efd1c4f29e5a2674659acacacacaca61062a577d24f4f4f43f,0x31f97918e27fbaa7d4020c37aa79790ea77c7d082f2f0acbc8b7a214e0bf46fea05bf53ca2512f23bcca00f5ef35c8faa7fbd51fdd4c871c0112e6114ea09579,0x16576e371b8b759f9078470ff87fc3ff9efd5ecaeb4c43294b2c52b6565656565675f7fa32bbfeffe7b9e676767f74c86081879879954fd2b4736fa51285ed9,0x2ed426565b888ad2c456471c0ad0c1241b91ee27fb4db78e5e22e22088c229ef6ba7af15908975073c004bd740e837ff3dcf14b3af05b5b50c523bff9ee7b9e,0x156662ab2b4a08d8485b2bda4241175ef1d2f04bd3ca1a17c76d6d7413148dd049f69d3451d5a4515ad5c98010342af3c80d3158d16937db5e9dacacb034c19e,0xc0ebb5be5e44e0af0594fd52b2b2b47b8a576532d94cacacb038c19ea2744cb1d949fcbc94e098851b977696606dd33c86c747448da2f8a847ee6e7cebffc0d,0xc7140e81d059571032aa503ceb089e6d31c00a3cea54256c5337857b0ebcf58e8e5e7b4f504c2057896c1bb5052abcda45c31171ab8d3a89e4f2cb44822d5dc,0x1656565656507901dae835441fabd1140e81d5f156c0caa940fbac3b4f20f2013a16a0d6e022e1da03442b4e82ca059571022bc1684abd941e4076ea0d5107eaf,0xe17ceb0bbabe76664fe91d58df5d7de371be97dea2ddfa96790fac74078f1e3c7d48a62ac3c5418515a53045dcbba2be3c0704c53b04b2dc0a3cbf57b2985a2,0x19a4e4ebd4a08bb77777eb0e4e4e44a505c228ba6451e3c7151a2081d6379671c02727272727c6809e2e593aa4be5466bd7c8e8f8946f6ed61d276906e9f4543,0x64aa229e3f2f37f7ed48c9b258fd50818eaee6dbd32b93fda45c7434cdb95c8311cb5b1975f502a2ed3b663059a5f7497f992f3847a68e7677a9625f3418b147,0x1755dc2fce5cb965fb85c2e13973fb1747b7247a3d0e0f83784ff347a694d2921ecd05b36055d06c1b06c1b108378558d623d98a9ebbcbd59770579ef64b65c2a,0x31a2cd25cada1601cec1b3d76c4ada364f6a0c49063618374b2539e41548725903fd94bea7b54d05b36050a16af25d3d953f3725908683d3c7b82f212e53a59,0x10619525529aa4b931a6e33dc9e09ba4851b8dc98d36692763a8674ecac6538c96dc8f8dba4baaf0dd92ea0f9ca5a6a2349c62b927eacfd1c68b8c4717d535fb,0x3a96a5245d67a79ef3d6a4bb233955eb94ceaba31dba8bd4a2e85abc91ef0a6b2322d9b493f53b4fc307e8d70c443f4ea5a28fae4829dac14ec6e82efe9e413f,0x5b126d35b366cc9b366d24ffb188363f6cd8fd71e76ac663aef2544f3db6574bcdfd9bfcaae5883934d72ae3ceaba321ba93])) (by decide +kernel)))))
  have e7:1790 = n49d7.length:=by decide +kernel
  have f8:=S n49cfg (nx:=n49x7) q7 e7 rfl
  have q8:L n49T 8 n49d8:=(A (f8 n49d8_0 (GX 2595 n49m (Y n49a 805 4096 [0xcc6ac986f24bcfa8903e8a5cc21b9bdf2979cf5ed7b4f7e4f7b5ed3df932565adbdd775dd09e7b85b3e0aa59d274d73fd63cfa9f917f65f2fe71bf9cee3e9ad,0x48d3ed5e8979eee7e4fb7b7bea2b3f7cfb7b717cfa216fc5ef9f5862bf340f1a6fd6088979f44be5fce37f3a38d3aa7be71693bbf3771e56d6d04a7be7d39f56,0xc997f38dfcfc481e25fce8ef5e7df75e996c93884e219109cc9222403993b2467f498394eb12b2c991ca75a02d89603d8965fd19ae081d75facff0c4aff4cf8c,0x6ceebba02ef10936dab14b25967b9ac312626bf94a5ef00af8b2c00a92ddcfc9ef6bda7bf3771ef6bdb610d0308a9ef9f4e7d58fab1f56d74f33ac79f528b440,0x51c223fb10532a62b40f841c669aec00a32f62bbde8674e9cf93446f996381a3b3407c06142671ce39c22a5e5de736fbc8acb35e12c66c31262597953928dce,0x99f3e2789e2670a758ccf58a343629953e1fb1a3b340666ae30694f8366c4c06dd8d09b766ecdd9bb37614b134462b4676cce98868cccf1b5c0cddc60d25f0ef,0x574da8cb0713c4f13c4f13c4f13c4996332b7de672cce1f0f3a7703336664ccc5998301a2b019b3e065cccb5f03486682f819a3e2789e26758713c19fb9f04,0x66822351669ec069cc88d4180132c6656c5352629f20bcbc8f01a8b5e65cb2d61943d41d4ca9d80993cb8cace3ac015150979da22908bdcc05454640b43b8,0xcb4b2ee203b3997332d6749a9b2b2c749ccb5ec8ca78c4d8cb53a47ab94cd52abe0ca9aa33be0ba1293256bd8ca65a5a58e967673475e6669a00c80be8d91aab,0x1960374b159642035f6074cc1e747d60730cab254bc9ca074e55ba734dd6cdac10c84a79dbb3db9a7d95041e0e4bcf240d34c066404f0dfcf5cee028c80dce596,0x172cb4b3965a5a95198b3b9d8d65a7b9ef46aefd1b33f52cb71ea951d8ec7636769ee7806c8c06cac12d2d2c23cbeb9afb9f00c8dd9b23b9a735e6c6ceebe6896,0x407703a446c0c06bcc054cc98a6e2ca8a7d6161ae3696161ba5a5806c2ca9b6b3a7d558f37367956c37585eddc11202ed58c89ac1917c1f4d6b78b5fb6bd3c76,0x1f46b0fd1b7bf46377a3686290a429371b132a6dcce935b7e8a9ba335c654dc1ad25a4b48afa36b7e8db1faf836066bce9825fc66eecd598b8aadc79a7b511b53,0x3e5e5a9ca35fad9a9972ebfb083354ab8eb2a6f8d9534a58f712a6f6cee6753796663b86332e6af537f6290a4290a47774ccd997b3726e9aeb35a6290a42915,0x662bce0981d2f488e058040ba8aad3eb0d8f2f2d50fa8ba9972bc2edb0eb6f6018e74759d51fa7557eae37808553e501dadea03b9bd34f1bcb9602837878e,0x1155bb1bed8583159db5ba135e5e824bd2ee700cbdf58bd1c3bf531f42c39e565b05dce2197be8e15fa3867e8e0dab44d4e05b640ed8f53897ac683506a91c23,0x7541627b6737151ba7d3b51f13c7b76f316297c401a01a7f8b1629299ac58818b13debc58818819ee38fa17d87415f42e0ba09f5858051a80e058a3287a9d6b,0x60298960418965fd19ae793f5fd3c181aa3e31e8eeb5fcbaf7de6dfe8f240d425bfd39ac32e35765da7c58b16238b67d8a4be5e5a7d3e20e4e532662c5a9d2b,0x2a8c9b2d0a00af8b2c0638bfd635a7e8d65efa64d4d9938e667d1c03eb3c1bc33346f071ece35cf866c0c9c833ccfe9337d92f91fe47993fc8cf91fe462a5d6,0x15f17ac1180c0a8640a8a95ec20146bac577bd08b3a74e9d38e45ce9de5e429c53144565820cb944e27ca9d114e758a8a8e8b2c10d47b2c88b710aecb03f7ec54,0xd9d69d7fe7c588fbf059d9c1d72f8aa2a119c3158d7981d5f3a74eb0e058355ef06f2de0e4dcf93a779795822c37e761cfbb0cb95de90f4e8cd7380a8a804bf5,0x7577a5645e4cc933d8328dd748fb32481992e621834c36ab533552e8d9ece9c7a3559d9e74e44d8180d7da89a80c8033a74eb00702c137d6654c13b46724db1,0x19696969696327f3dcf7001c13f3bc1bd33366f074cce59e383eb0b0349994c758f3c1c901793964527ac8951517aa1f4d6cc646be5a89aec57fadfeae533ae61,0x65a5a5a5a5a5a5a58ccee7b9eb00706fcef06f6ccddbc1d3b39773e194f6c2c253dd63cf0783f9494d62594e62554545ea87d35b9ef3dcf1fe7e7b9ee78c8a40,0x999d9c391b87f265c268df597065c3b2e0cb84d1beb2e0c9e08a7c764b361f584abb2a06ee7bad2412acc06640546405eb9dc67b3a71fe7e7b9ee7b80a409696,0xeb3e6b3e1e99727b1c1308893c25bdf0548c1a30373d26646591964064659196465ca1c993c4c67c7757299fd3341f2caea9df05d0c93e58d9e1c847bf9fd2ad,0x1002672cce18a752c574d359a5bb0ecd9d43d6cf2864f332f8eb0027c9f02f3c722975645318e5d18258c027c9f3f05a1dc17ae58c39630cb832e0e58a1972a,0x4ea9d9a9a6b34c767ec754f5153d3cccc3b54af2de54c794986625fda619fa94d6520933d0e49f45eb3b8548d45911e9b9e03516bcda980d8daf2a6597001c23,0xbc7ec756f5783466678de0eadbc584c7bac03f6fdbc7ced4c3304c337e6539dc4fa7a5cab33e8c0677082f2f23df936b603646bd9196467d1c2b3e33b6674ec,0x4e41c97162c47c7cde3abab3d9af75412026f9c9d69886d1f24f3b92acb9e4f93ec8f36a8f320a851d531fe5e47c546d8c06cad7b2786467d1c333ed4ca9994b,0x13476680dd39179d1c6bd8c423d1823d4ea3d83a069850ce3b74e79b45ad07dd3976adbfa9c9bbe8e85777e4b606decf3667559196464f387757533530cfd9d73,0x6595ace773486682d3c71cca9ee5333c0ca9d1b3be0ba19dd6c8e8988f0193c149694cb4b4b2dc33b39b9bc2c3326106c1ceb8c2b4e59b2d59192f73a393731,0x781aa3e0746f84eb2f2d803887e7e06f8cd09f03b56740c61b13db0b02558514c3b2298f64529ec3fd69ea72aefad19acfa6b4eecbbce85cb4b3965a5a5a6896,0x4ec76148ee763b1a2b4f3c2163eb0b034997e4de78a990295577e5b8ec763756773b1d8d119d93db0b07e6bf9e2a1357e73d9d38ff3f0f3a770370603676a2,0xba76cdd3e477a8597e819ece9c7f5b87e0cb80a40649eb2e0cb83b63b601d050b9a4bb0ed9bb8e13db0b09ea7585eddc11502f3d0c8a7a5912a2a2f543e9ad,0x9b93371687d3be8e999c39d1c2e9c271eff6fdbf6d8df4e3188f4716fd1d73f470a1f5422c303b5618060180601802f3414cec99d8b68ea980eadb403a77c56,0x1d6ff5bf43a89ad86f28234de4cc92bd8328dd748f332485992f7e860dbf36aba5d56a65e42a8d0773287aaf3b0675eff6fdbf6fd8d49af3a9668ef89340677,0x5d32772c0eafa1732e992f41abf3a9dc3bf3ba7adfa1d4c9f4d6a08c9e67f4998e333caeb1e7d443cd1a66419a65d7a11bf9f5401041b512b158f98d52f6f3ae,0x985ae954ebf7d8daf96ac22a83315a585e740d512e99c545af0d785d3d6e78cf9cb8c9e7a4cd608891153ed114c8b22c3415cc3ea817912cd6e7be5e47d0b99,0x453bb6792c5be7975fac6a5fa2f730192d13647cae4fd2bb33b85d56a34c02c8d968ef1ffc45f1fca3cd678aa95bfee6848b5f123f23f0ffca4dc710f30684f7,0x2984c48445317f47a3d1e8b7b20681691695d76a36daad2be5f02036035ed7b5a5f771deb0495e780c052d02ced7a179dfb685f4347d60beb7b73d097df555f,0x1b0b080d80d80d0509b1f47a3d1e88c3d58582b9b12b159761a8e35f01b1e48baa453777a1309880dbbbbe8b949df387fc3fe1fe98f51cb64a8bfa33d1e8f4be,0x106c780782fd15429f660f55558f2d9e7ea95baa81c3c7e873ff43f129e7a2cf555635111f80c7e0ec46fe7680684ee3dcfc02e017e7d02fa2037cf5a59d9c13e,0x17b5ed17ce784c12453c462f5b587d39e21a7fe786e341fc5a2c00e0fc53ff410f8f3c5679fd6088927bfb2f681644e8966b5bc9afeb5e092bcfded3f3d78b16,0x197f57eb82079d7eb3fbb12bfdb3e10dbec11b12980de252425f47a1b23a902dbdb9e873bb62b57d557d09fffdaf9b4b8de02154883a15dbd8a170780ef5a88f,0x37d54d91d26e388704496320af1a2eba131e2ec20f477ccfac2fb57cf1ddf6cb421e331229148a5fb0be790cf03c66fb25b73edcfbe7dbdfb73edcc54bad593e,0xf12873ed61fd1e8f39e2af8f1cfb7b713cfa28f7d55615d9379d397b51b8da046d3e0be381c6db2243897514ee13710efdf79e1310f05a127dbdbbe648879ec4,0x16c9e839157ea4dd469ac9f2e621834c348c3bfd708d7470bbf32f3225cc9b42ae6986f47a3ce7dbdb8be7d10be8aa10f7cb421f5813e397a17a8f378462098af,0x13c0780d45cf73dcf5f045810957cfe7b9e17ce5229e53162d168b5f4f7ce5d7cf03c69bf582224fccb2fba5163e8d96258f26259adf47a24b5dcb843c4beaa,0xdff7ff3dcf111f822d168b458fc0bc6db42771e7bb81007e7b9ee7afa8acfdf3f9ee785f3ddd7e2f7d3db0b0ac1141fce1a2bc58fa3698963cd8966b73de7b9e,0x4fef9fdf3f04a5502501e9bab05cfe4b3b387dec7b1be078ffb1f7a84f32b8c0295e7f6e7e52445367cfca4fca48a128fe3fa7a7a2a84f4550beaff2955494aa,0x13f0493cc7173f8e7f168bc5229148a45229148a4528b27aaaf9392a2544e47e1c4b5b8bf63d880fc068b9ff631811c229148a199e2ece7f7cfef9f80fef9fdf,0xd66ad65a3e5cf653d6d9558dd67c7a33ccae379d30984c020681241920bf3771e984c0be70d08fa45c1eb260f36917075c05ebb5611b8c4ac56670e0fedcfcf,0x16aae2ae17e885423c675711ef9f7cc3d064e384e523538ce715e883f7da421c851bcf45aa102fb50b4ef9f5de4ab98aa7f7cfefc7aa29e4392c78f1efc779f,0x9f80fca59ca6cf9fd9fb3eaabfcef1dfe78eeff29555ff7ffdb82e5b2d67cd252abb18df684a4c530b6cc7dbdb9e776d79e73f468851e233ca67f7cff8adc56,0x14c2604f3ddde8aa113db0b0ac1115f3e897c5a2cbe381913a259ad8d124792381a8d052fcc72d8e7a61302f9e3968bdf45c54f6c2c3cf5c1a28aa2a3fb73f29,0x2823d467c9d63d9679ebbaa7aceadf3dd679ee3aa29efb3c4aae2ed39f3cfd66ad65a3fb3565cf653d8d9558d767c7ab3ccae379eee0401cfca4fca5445367cf,0x13da603d86a2be7aaef9f13be7dbdb8a7bcc8851edb14f858b148a452f9f03ac794b03c0f1a6fd6179e49f96bcf2e447cbf9c6fe78d860d4fd44b35a151e93aa0,0xd2a37b21f532d14773e8677c73a067d3e77b07ccf60f959f5b3c4484c2848dd4fa9b45ad07dd3e96adbe6f430d417cc99c2e3be8caab6f6e780f4dbf27dbdbdf,0x1c3415cc3aa116a259ad46555c71e7c6d44773e460757d0bbbe3aef99c545b02ba2ab7ca28b4e7d58f4356d756018e244579688bf622975e846fe7d502f2259ad,0x7c566df8b254542568b34c191679c9342a325776a959059695bc72fbfbfbac23ec6a2fa4a25d0ef42e2bb7f97cf45f2ff9ca6f9f7ee9310dfaf8b09a2232f29,0x379f47a36e1e1f8327f93e3ad0b6d10c87e8cfcdc8203a78f8ea056618322cfb2d3394c58dbd35c8fd69ad2d8840fb9a9f8283c1c307e0fbb2910b1f7b42a7,0x50536ed0537acf2dd6ad663f2f213e4fb290daa3e85dd52ef21ddb901049fabce9309943eb82ee7e4cbd53874569f8beb8bc9210091a2318d2aafcfa6bcc2fb,0xb7c787f2edecdd5685aa790ffdc8802e4ac9a4fdfbc7c7c7502b2ec1904a672bc5706f15e1c7e427156bb96d53f665a6a26432430fddea58b10426cdc39b26a,0x92fdf8facfefdebf7efdfbf7efdf8c7a3bf6a7ebfbf1f59fc7c94f49d5f5faafe96d590aa63fc6ae40067fad5da90402a93ac5a6729f166cf8f967d0cbab5a64,0x2deff8dbdbdbcb124dededede4b3dd47a27c88fefdfbf1fd3fdfbf7e6a169ae572b95c81aa09fdbf1f13fe7fbf7e3566e572b94ddf66c87abd9a69a6b91e48f,0x6aa03b7fd7b7e139e4e80cc9e3e80adf95f949efca35021df6024e6329011eab2cb7b7b7b7b7d1b6593e05d9fea6fa6f6f9aa59bf2fcaf36bb7b7b7bf936f6f,0x6cb1ab4d53bda1677f619ad35a76e0513ffc674eb42d53c972c8fa0cb41776f7c5659f8c8a8a84ad16518322d0b2df7348a8a8ca437c4959059699bc90da96bc,0x32f71b6bd837b8da678f8b96194b7ffac47296fcd6209b2179d3a74e76a0b341568dc923a5f9953bf4569d188e758a8a805df184fbe948cb19115152bd9644cb,0x45a516dc9050c7c7c7c7c64fff8b3b3ce9cda828d9d9d9d061b3b396b6f75dd775de654c441a7deda5b8e0fb4e93a0963fb7dc9c4acd57273f2d9295c1295724,0x284ed07596853c7c4cada1ab52c8846e416c1788e48d49de66ef7b9649aa57bd43a78acabf1915150916aca306402ceb04810f7348a8a8ca43356f4dac9aaf,0x1d64d50cda12bb7be2860c9f49f49f7c4542f628240218b15e2133969910c9a14b90ee42362bc31e2adb7926b2024a528c343865be3e3e3e2296a17342d7220fb,0xa6e14420683cc521430a5755d5755d575de658c44367dfdf0a858c542275d5755d78d84282215b11085f7a1a3105f1f1f1926085cd0b5852bc8550a9c8848c5,0x2ca8cb5ab5a8e9e43e655a3220b37bbb1db871d48e62a2101de0cfe900dfdfdfdfce9673256bded9d0dd2ba57495bef1e3c78ebcecc1fae8c4ebaaeabaaeaba,0x4ee643d6644366f73a50f1953b247b3b36b6b6eafefefefefefefe9e83b6a2036d4426db74ae95d2a7fdfdfdd0a7cc3518dd72b0783b483ada4446d373beebb8,0x2146a9f9174313314b0731b867f7f4c56902dfdfdfdfdfce905782ddefefeff4b0d122e63193d993d72b88de6eba32b1b8854ec37f7f7f7f73b19736e3b21fb,0x44308608ca0c430a3744575d0458ade8d7f9a33344663741e68a4cefdd86fefef4ffbfb8dfdfddb8cc59983a5524ee894cafbb70888ecaa4632b5fbaee93c14,0x512188ea2d3745453703c0f03b77bfbfba28b428acd0a273428b2dd1113188fe8b8d135bfbfe3145778c718e31c638c718957f15ad58a01402a0a3166218227b,0x1bdff42a9f28577962a0781e0781e0781e0781d081a0fbef45568a8e0781e0781e0714666ccc9997b1516d8a8a0c5b8ad44f62a25b81e0781cad85125888b0c4,0xc965867d0fa8af26e68b46a1e45c112f6189313414b1e39bbcd3618cb2c3779bbccb2c6ccc4518484e387354388157933ef058f79b516fdd59a6f8e747ee4371,0x31de238378646d68e3eddf22deabd889153058b61f6686116e239ae1e61dcfa3ae7e74bf976acb5a894a219c39f0d12f380c3391b1cebfa7ff4b3a70e252cb9f,0xd821cc4f313cc52f86bc33c6dd63ed580b3da39b8a8dc47bd9baa0b4be200d00d3f52a1195d4e31620c5e0e474216f0c788dee3f0e386448688ee42373321e3,0x23a27d27d27d27d7c96e2c251f9be52c5f7a1df59cd128d126a2bd1ac892e247e47e506cfa5723fbbfd55acf5dffbf58f1a44968e4da780cf62c48e6d8958816,0x8118091a1a33b0246b77fdd77405026c4f57fe94a2566e3c97b986df93f5ee3c184d55c125d1cca5f994b7ef80dbd4a39aae0137dfb650f5a3ab27d7ce728f9,0x552fd8a8a8259be844de77a3cb4786896d129f7a3bb7843f687cde23d378610cd1888f6fbcfb4f86a251f5dcfa3e33ec8dad1b19f61c10091d1813c7851c5be5,0x229209b6a148906e46deebf70226131275133e3293a4e93a4e6cbc347dbded76ae4f9621f954e9d3ac2ca493e4e9c38d99c204b27a6744339d62a2a3a2c2f179,0x361b93a74e9d8e7ca34b6ac52c963584b76bf4569d186e758a8a8042a3098a04673059608963222a2a574a35de0efe27bee4ba1431bb908dddd179d39b513dc9,0x10fdc915152e36aa35c092fdeebc21ce37fadfeb26b7fab74ce37fadf985d2a1d730ec0d6f4a20d246f62fe8d7cc8bf432f7ead36ab30995c6148a0c577bd0ce,0x193ffe290ad211fbfbfbfba323f7f7f7f7f7f7f7f7f791b7baeebbaeebbaef3356225abef3ed3e087da749d2fec9307dd5c9d0783c1e0eca497ba264c5a96c,0x5e0d280e6924439a534a694d29a534a0efe2c9f314028054186da1f48b6914fdfdfdfdfdfde7b5fba563e1e5c3e904f819e0c788606f12e18f8f8f8f8a133,0x60f07839a07f7f7f7f7f7f7f7e1ff6fdbf6fdbf61466cc54b662f06d6d6d48b6914d209bc7bfbfbfbf0323bbfdbf6fda0fde29e11c9bc244bc708dcfdea593,0x5b6bb6cc5e0ddb5b66318433e1e92ada376d6d1bc61d7f2adadd076d6d67b92baee21ecaa36b6cc505ebd8c99437edfb7edfb7edfb7edfb214342762921da433,0x9e93215b49075f0dc370dc370dc34cff6663ef55b2751bf6538bfcd78a354acf56e21ecfd27a94fa962f6b214b48d75c0abb6d76daedb31906edadb5db6bb6d7,0xaf05a498738cda4a172c648464f93e7e95acd1e398c8616642c6922cbdafc2bf01bc606f18afc06f8e358c0812c9e98c6affb1c130b3f09717c045d28c1a3037,0x142d720a926038d49a2454690cda8b24d368a98af0f309819c34b8684930eee41c6d0b71ad6c4787306844956262324fb3474b372f0c30492618060180607481,0xeee0549162a3cb984c261ffb0b4224a3122c22483111bdf7a5a3105493618060187fc500500a982694cd259a42b9942a57348d62a17798243131059826ed2173,0x8b25ec1159e7b9b3f942cc26130984c1376aba42e685ae609bc59155a2931490ee2d5da8b574996d4c26130984c3bcce588974fbf56906d8b712e5ea92ec5,0x17e5b1fdfd948867727414311485ec59056a2ea2c93015a1488ac5af86fb8bc1101a523ee8433d76141c7de58be5b6c23a9977ff165294bff44a1ee0320054ccb,0x1f14936924fc7c7c7c515dbf8a4887c3f0f3a736bfbfc8ff2368867cc44be7dfdd775dd775dd587d86116749d274997744cd1ba249774a59a27724930670dc6d,0xc7d161a44b88441105f8f8f899fb4bf6a59d3c7c51f1f882d60a685cd928d90f998756431699259ac9a9a4084bc84f93ec94ad78cbc93685dcd90c18a183905,0xe1b22e8cade9b388bb0940cbd782bc4986ea45304e38d01ead7126a0b582d89a27b1263808b6665c93a6e40fdf91087497dad6dedff1f1f1f19057893cde24ab,0x1f28bbc7c7c7c6b8be2944fc7c7c7c643bc7224d3f7f7afef74fbfbfbfbf8f89a0b75b5b86f715b2241b91d05ac13affe3241e0ee82d679277dc862dba5ba4810,0x114d22d643114870c59054c05690c58b20a45d62d7c37dc5e1de884d2a1f75ded77962f93436d96db08ea68d9e22a4f6f7ca48765054e9b164c5c5bbe7bdcaeb,0xa1bb16414938c568522f316be1bee2f04dd10da54bff8a470a4c368796258961f4a3ebffd850e6994f99a47345a3454ce315945ea5fdd59165c500d00d729497,0x6e7c20a1c345a7db269060c6cb10e1eb277dcd5a148bed5a6250f7a1c76a9434468737a290ea8498c422cd2bd8171de42a675fee1014bc2a1359297a40a188a,0x19a67e22aa56e2b1896afb35157054cd314452043def89bb8ddc1ff9429dc521dbaf20dd275d768540e3743a7bff613456056be474fe54583c1fad1533cc57d2,0x294add04a45be15f1c5dd09a3b98826e4e93a4e85ea52cafad12adb35b8282d678f8f8f88aae8b50f2230b92bc95fde46def4447e3e222353efb35b8d991f23a,0x55152e36aa5c9d2c3b9874a77f4bdfdfdfdd3c763486763b23d34f41cc8eacc952cc094706ad33fa7a0f22523912a1c986989ba7dfdfdfdde9241b7416317a09,0x7c7c7c7c50c9c82c895cd2b5d76daeda88aeb8a4ab6da37906edbdd775dd775dd779a5311311f79f6c707da749d04b1ffbab939bb822aca4f73a267bdd12864,0xbc11e25a34b36e99d322d374cea59332132134a5294a5294a5b1a9dc3bf4c37adfb6eb7fab57e875332804d9b7aaf51d3a4fab652ff53ece9b5572fccef65c31,0x10a210a23db2c4b12c76044767de986d094736225fb10288444be78c718e31d81680da5eb16809a1d0698b794b56970ea62375b22ca5294a5294a5294a52921a3,0x127c9f3f4e860c78f1cc863689625896258963ff0c4d11b7610b12c4b12c50e9a1cb6d15712f1b4976d0d9a1abef4ba6970cee8c0e6296edd45b6ef7a5b30a21,0x1f8f8f804d2da7a305a41b6d0bfb84fb6d27236a3d80c5c14d47f0d2703c57e9c4efe3a29d4d19767f09befe3e3e3e3e015e0c90c1a15a5e2ead272396b8a6db,0x22ccdbf84e17f1f1f1f1f1f139bc5948500ba8b72c42b966a9cac164ba6e3e15ec1ba74be06b3446bf32c475f9ac68535f13a734992f44998d375b5c1399f0f8,0xb5c139df0f8f8f8f8f8f8f8153458a69ac550062a6d39c84838f827e34e56d70545454e09e4f87bdfa6abf8f8f89dde2aff13c271b9f2fd349dfd45fa75bbfa8,0x31ea1a4f96856917053cdfc7c7c7c7c02696d3d182d20dbd147f8693edb49d8c192a06e4831e3a6c347e3e3e3e3e274e693258a6b879d3b8266b4cb629379f0,0xa7e3693b5fbaa28234f07ef507f0d365d47c7c7c7c0b4a7b342f8bfd51515344994eee8b832414cf6184ee60c01fdda4fd7a24d67f1f1f0985383a24f57a2,0x15469329b4a04fe3e15153dd341a673f750169defddaf74fe6d26bbf8f8f854a84d37509feea1aa84fa6d7bd4278ba84f87f1f1f1f1f09eecd35a8034126d20e3,0x37f7997b864237b8ecbb58af33a5fcbf7baf08738dfeb7e6f7a543a9b5bf5288cc3b157162bc9a489ec5fd1af9917e865efd5a66ba537b725d5ff8f8f8f8f854,0x65e166166166167c7c7c7c5431c8248a20d43dba674ca1add33aa1ccc84c84d9c6ff5bfa2446243a98fb4e922bdc420cfedf73c47355c027e512655880900a5,0x738bc6bc044504708a45229148a45229148a45229148a47cb4f499be4c1e0f0783bf2c9324e48240495137253fefef5cc3b5c229148a45229148a45229148a3c,0x2d77d7b8a1ed4c815ed1a685465df37c64bed4ea59d08fd9d0b7bf0b85c25e9685be5ef767672f9241e0f25451c926451572574f7f7f7f71bfbfbfbfbfbfbd7,0x105ca8e017282b1af8264a8a849ca664b10da6522cf3910b2a3257f6cab2ed5a968d7cd4185e6b411e35a331b42df0ccd16b5a4d084ced50f33b3f0992120eb,0xa2a44ff54d9a2c985985a343fa3fb297b0489991a93b741754a5a0a304d207f4e41949c8181729819605cbc10209368c8164081cbee0b9416409a7305079a923,0x4151d6840d07da9935266a4ad485eefbbeef5845481fea99bfd51f6a3cd15356a62d131152b68a973ddf77ddeb0cbdfdd152d6a58d15346a60d152368a953,0x16815ed1dc8467298b4cd2aeb32fbedb5ba253e665b8a6e375c327f6dc359977c6d2a23ddf77ddf77ddf77ddf77ddf7701deb2252f60eefbbeefbb8269ed7a943,0x9a83b4ef75099ed41856c6d0b22cfb92d0ce532f3026189fed0c77de54aa6e2e9cc506f286de10d5c06414ad044884a7cda51d6a78d4a84a76ca3cd29eb28f6a,0x1d7210b782bc15519f37acf37e6f579bf37e6fcdf9bea5d9a34c8693394c4e0c9baa6c78f20d4283c37e7e2f579adcb1e1aa98d281ccc91e8998a90cd3e8f4474,0x3a8f4253bc54a6f152dbc347cbb7d3f5688b9a463a8f354c7211f428fb56f5539dbdd4d02bc1ecb94cf1a78647cfd47c78fa732a8d89e3d737869a5c7d1f34c7,0x27ea0c014e61017d2624b83fbf7e07d7eb44f7f5a67ba9151f6ed54d663f51e8e9d13350c0ac4bf74eaf4f31f1fd5a7017034e62e78655a6f1a78617565539d5,0x124a8ad51509565555c81f3c3235d1ae899e3f8355267e4de3ff3553771e5394123acaab3787cdea9eefb37a27dfaa40d4fdfeac3503d6064f526dc7a0642f,0x5e434b79d6fdfa4271e8ef9895555c8290bbd2aa8da91ffd3e454eda1138faa8b550666a189c2ac3a725596aaee63ca8cc15b57a2489278495259a40918929d3,0x1e25210a787287c5102c803695e5df3fe70ceef973c53bc55c634b53c0415a3f22f76b94c63c5876f15598d205810596a1c7c18fad3b2d9babf5e1729de4343,0x2ac4f0b8ba9f83d557d890fcd5e9aaf310fe5aae310ee4df442e89495ab036b0bab4342423720ad2b3b3bb5340afd119ca62d5506773422b3310c32c1332fbed,0x9dc9be175266a48c52b0bc2efa6c31f9ff565618f7805077e1711591884fa846c55516771dc777fec385c45636d914cef583620b8c718e31c63a2c2ec8fb9b2,0x3f1f1f1f00af425e2487734299ca62d5527f0a94d5ad98658466f8f8f8f889d6ad4c5703ef7138f81fa33f37244d3b963c2c62699637e7fee1a1e23b8ee3b8ee,0x4efdda29438e8bd5c58ac67b50614fdb40c8b42e405a3394c0fd3c9b19e1c0c010d8997603ac693d41b1ab41125756971d4f47a0556a6a4ed5a5da2123904905,0x19145d80ee6957d99caed4336f1095bc55f71f553658aa5b57d6a8eccb0ecc4f8eb5b204d5f1c82b57e60ff4282ff1134fe22698891065a0bb91ec802e1a5bd81,0xbc1015aa9a69c1a6eab5b59586754d06c1af0c88b11605889042c3bb97ef2fc43cd6e5fbc2707d0c33d69d9bd1e857e6af8d4a5abdb2c4b12c4b105782d28c3,0xac4b048bdfdfdfdfdc134844db56967eae42405abdb418720690fd210d4e425fd1e83d619a95b585673e73e73e73e0af05a50c720922c0368445caed4346f04,0x7dfdfdfdfdfdfdebaaeabaae815e0a9e3428684ed62dab0b5607efefee655475d5755d41fd02bcca9ad53199631ac5357a6196159aa3d51e83c1e0f077f6796,0xfbfbb290066418efbbeefbbe42a6ac4fbe7283df325382e5b4a1e83c1c307e0f650b7bfbfbc4e342a735755d5755d5755d5755d00f01912c4b060f07839b77f7,0x2ce23ca26d9026676742d1842df0ccf259d9d91991990191991991991997650adab1b3397b29c66ea6767673f67ec88f3d442def50dc35530326d1912640b2f7,0x2b32d4e79057c380afebec4eb909026df0ccf259e497c640640b251472395639b4cecececbdd51510b1ab2b545454545454ebeb94c4e4a8955ad8b9fb3cb3b67,0x6453da45c18ef1619bc5f261300b4b22e4aed567afaad4e415f1b7c917c984c02d023ac8b048ddb502bc152f6d8ac4b2173516b1ec142d6d22994d14c96b46d1,0x5a90c5bf8b41203b354ce59227dc9206e497926d0cb9b219085a6ffbfeffbfeffbfeffbfe3a3766ecdd9bb3485cda16947be8b82aaadbb3766ec9845a8f22c83,0x21c1d245138a0725e43a5ff1f1f1f190f4d82402cbb0643f55590f590688414c5ac536466469034819501f8f8ab6b53d7e3e2accd55df887454e721e5a69baa4,0x223c690206652216b8c50b436f6f78f8f8f8c87c6c12016618327a0b5a27d8fa99358b6c8cc8de3e26a4d691a102cacee3f6089c72442fd8b4402201724085f,0x40cbdff54cda1abd114ab0eb0ed3cda1fa8faca9c0868a8c823437c7c7c7c59cfb1b3b3b3acd36767672d0833b3b9420c9509b9551e2b43d2cf8f8fdb249462d,0xb444b1ed4e18190192a00cbed17b3ab8b436686ac55a46289579aa93f9795ad98c605936058f6bef1ac6b5e14402ea0d3141bc7975e012029df9457fea9bb032,0x25a29f5878dbdbc9a2beaaf7164905725f90ba4644990206c5ca0afb4ddc85dca080115d7db4020a0f077fba4d8aff7f7f7f7150b7c34685ea30c122f59260,0x1271625539d64fb58f31e63f51f59590689388f824329e456b722beb929c47d6a1bc978d0d2ff1f1f1f12259160694e58192ff70197b39682a86cb55d1a9f3,0xd85878f8f8c95c1595eb22db190578afce3f217487ea47c7c7c7c5e00f519e03d681d5d4653577a5631b50b4c7ea3d1aa8aa0b33c7c55bdab733350cab2c19e,0x15b37ac8eada3b88f165197012023153b56b5a9d6d9a1abd114b60eb0869e4fd48b5faa2fd72e4c2a320cd4e61702e01f3c547f8f88be75756a2ef99d9c5b0,0x1023e3e3e3e359f3b535196b1de95b56d42d363ee3ee3ee3ea2bd15ae686ecb56c9ad8b3350cb5ef1f6c4d89b1266ff1becfca8b48f1664223235e4ae8cbc4c3,0x1220f87d5a691a5bf6adb9219e201b790d6de1f17abcbd7e572981725f9d6e5ab5715a15ead1044850e9a1cbceac0fab1f8e3da02e4bf3cc4138c754397d6012,0x15c76775b76e81d5c361f421f91087c3f9c40eae0b42870e442b80d6fdab56f1d2a954ad83e5ef16edbcf522e5b93d3c0fa178608f4dfe25ebf2c8d2e3bf3d664,0x43eb80c421c3f4804d6f9fa67d02f9d2dd37a4b8cd0bf21fe7d7e603efb60a25697781c0b94d44ad3090e9ebd6a552a954aa552a954aa552a95e2a30e4f3ae43,0x183c1e0efcb2340912359069f30ea9255b72497fcf21b1bc978d0775b86eaf5c461fce2075709ab56f5d2a954ad8df43e87d198ef54aa552a94b90d7a8c30fa1,0xd0ecd032d2d0a142bd631e850a106820e006483c1e4c9e70574f7f7f7f740d3bba0741750ed96ae83925f173dd7c839815ef1739bc91745c86ba4c4266f9307,0xd0eca3fbf50a142bfafd428503f74d425e85033510f1c73a577995b595b78eecf1d7c5c78f1e394f66850a142f5ebc866eaa0f22e450350a140c4d9428563ad0,0x1749fa7eb1a7dea412b35d2df4f92a7e81a84bd0a0643d6bbecd425ff7efd2f459a2cea753fa5ca7f2f6bfd42850a16b2f2b43f9cfe9ba8f06aa26a14280942b1,0xdf0fcd0f07a6fab6211ab41209334acf4834bc4e42bbd4a7fb2e9a9b7641d43f687cdd5e16d1a9f4fc5e469f8bc6f5eaef318f6bdd7a9e80674ffaaedd2e9,0x64b3af7329333b38dd9d9d9d9351878c77057a266636085454b06ececf214d9c6fd7dae54ece50f87c3e1f65476fdc14a0ba0bc07aed155e1677bebbeefaf43,0xaf93bd32ec8ccad69a3b2e53478eeaf534416d1b825e37c17663c78f6b329ba8f95e75595ad3413ecbbe65d964dd5d9d9d9d9d770cecececececab53a9676767,0xaf939072672e6d6bd32ee5c99d8eec8221b5e866bdcbc8ef7767f7efdd90a4bb9733751f2c0d172e5cb95ee5cb9728d544d7a457358b9b5a86d99c98be481eab,0x59f457baf776374ae95d2ba4aaf7e12aafba64add5eb6888daefaf72f13bdcbc0ccbe4cdee7e7dbdb9ffbcb0b3f95f6bdabfd88a7fdf1fdfaa7f82fa9d4b7c29,0x9a62caedd04dc5082412092f9207acd7e5de99764665d99a3b2c9d3f66eafc33704beef82ec871d9175a8f95c75593d49a09f65df32ec99bdd7baf75ee426767,0xcc5ad9a1d488c87530a9dae2090482552a965525475c96057250826e52a60269ed8b8c02ee3023b926e301b9274ba4b525316866d0ad08356c46098ea182b75,0xd0a142850a0af60d31e41cda146d0a12f1dd792701f85acf3ccd42819696850a15dba32850a06b1d81ef04ee02a761258717d44ca54e92d4921d7e3e10b32b,0x32369ecbbce18558d692a1d96146eb0b356d0d518f61867d0915cc61a6650a0e9a84ba197a140d40d21849985511d9d2c1ecad3e9a5f2ea90bff4931a6d98a59,0x1554bc78f9fe9f11fb747f6b3dcb32a9ac5d8d784c6f3b1af9eea3f5c7ea157661366308b31d44862b0bb2a2b083476aa9fe1518f344499469a5f732b334b5bb,0x4383fac4fd89d9fea8c7b1633cfd86d975792c8ee4aa9192798ffb25d2eaa31f98d5db12332aad633255edeed52415ff95ef63d8f65925a1319497b2734fe8d,0x5899b12b92892d8adc9cfc1b862d7aa973de13de16ecdd9bb3766ecdd9bb17328b2e01700b988597765929b11b74b9d628661faa62d67b14b2b82b82b8247fd9,0x4d428184b61abf097f7afdd9a142850a140d40fbf19f97f33d341a354efa6d17d568be6837543f7efdfbf18157a9c73dd52547da8f3d3b153927ea3eb13587a7,0x11a4348690d21a43493d3fa62562167d5677f1a515e7b1a32b82b82b8248cba2c66d16356889418c9d0fdfac6ed197eb0342803ea81a818f8497a140d40de81,0x75eebd83c1cc67e00dd3f022e9f6e84fd3edd0dff8f520999a9ffe3d2b6fba7553ffcab55aad56ab6aab2903129e09fa843eef63162300b118d989bed8580d2,0xb1f3aec80ebd635d8f5d70896427aa24c3ed8759264864aba27c89a9f97c35ba19f97bee9acbf4eb1d345d44a6eb1c335d27b864469f8c86df2ebd60f6f0ebd,0x5ecf0dc3719746467cc3ea86ea42cf98fdd626b4cf98edb1e36026896d905b1cb08964679f8c8ad9c30839b8d5e9e16306f0bfbc2c44de16006f0b073a1e25d9,0x2ad0e21c5909f05aa2f8566e18dd844b67b08962c6112d9ad9c198619f316715061d919f86e661d94dc190356129133e64e6749adbf455935b2632a898cab25b,0x32ead4117316586e8be8be88ad30e933bf495203825035fd61235513a4d719e55955a255135956546c3ef8261e7c12c297cfc3d86d9e814c7ad7acf65363d30f,0x3258e1950fb94430cb46b33106cabaa8a8e872cca9951d90707664d58ed78bc84392add55f72d0e386d6e53b291b14cb6ca9d9969b2cb4f22734f1da62b48077,0x8861597d93e93e93e95641f0f87e4b28be742b2c316bc9689726b88c96c464d92d951b2524724efdd9b83e1f9a03e1f641c218bb2ad52415e1c1a2e23c6642d7,0xa92b14cc0e4ba2ba28d758a65e62a144f62b3136e0c0300c0300c0300c0560b6280500acbae4a1938c513d8ac72c300c0302b61922330b922a114c14c23473,0xb70256d0d7d80eda83124169e60f76eedddae96e968c8f27933174cad75454026c62d983182c30a9623ac69bd46ffc8ddba0374ea9db43ad14218f129ba4a933,0x82c0cc166f60f76eed74cb4b4b4b371afb2ac74d3d9c90624720cdce425ae946a1d6126ad5399ae61cc3ea81aa8a8e824ae733968782d9c18277eec0a7e5a581,0x167672121d67e6ea2622645a45a26059c9de5bcb794ad79696059b1bace8dd6596859f1bb1046ba201a8d745931feb65345d4f1d86f2d2c3796966e3b1db399c,0x7e14a1a2784c567b62b39b44ee84d8180d79af4f0a545f8f8f8f8f8f8f805082c12d81da0a305b01b3c365d609131e3f8f8f82a8b18b46a1167a68d448312b90,0xd433bba86136c22cab3fb2b50c1aea19add4338bbcb796f2b7336b2aceacab2d36e67d656bcb4b3a01acd4ebb26b959d6cb6caaddf8f8f8f8f8f8f8f8f8f8f8,0x58c9fa7a23eb13b47d68b68fac32f3a3674ba320a2190b6e826e930ff1f1f1f07775141bacbcfe3e3e3e1821a09b6796cb8d691b0335e6c76fe3e3e0ad43133,0x412cfed9f9cc5169ab66e13cf3e63cd220399e919e902413069d94a9fa7a34536e3b2d201dc034034eea10d41d9dda21b43b4f1d99f5b3e34f22cb654c7ace9,0x169572586dc9a8a86a56d26cd25851a1a892b7c1206c597492c74fc9635d242dfd2a1e70dcc6f273dd47a95b90d24d9521d4ee5815ad20da3dab5435cc5a31a1,0xd0fb4555ce4dd254b5a96392d2eda51c986549965ff609206976692ca9d36266c2dd66d6cd8d0a28b4325b9775aee36e6587258f9d7c2b50c66ea1a59d449a8,0x658155027e8aa9c9ad2bda1ad0d8d828a4e48299cc14cb6e82eda2abf4f368aa06561dee3f27c9f025518fda0e25f9c9554bf62c8c0f63d893e7f218cfeb2ed,0x133231b3366e6e98eb33b350f1990df05d90e29f6565cd6546b94cca4cdc99342d37ee49a0168b595527d9374cad6a20667282be4deed48b292bcfc13f040aa,0x1bdc6644758ec828014b21473d69795a7351a35cb9329e4a9a3326d143a3e88fefdfbf050ce5c97cfc7b0c07aec0d3ad169c7fb2ec8ccbb27cbcd1d99a3b2e5,0x103383f4550bac39eaaab4adb3cfd52b7555d201f80fda2d3f439ffa1ffabe7e7d1133d541614ebff40e4ce4ce5cb95ee5cb9970195e29af499c99d5e881135ee,0x9545365597d9dd8d1bd9a8dbd98a5bd9a89bd987df3930ab42f6c2f43d256fb94a7cc3b2fb3c44c88a49fbda7e7f62bfb18800caf17dc0aaf73ff7757b41b,0x104c8b5db44c8988b49345a85c2cc2cc2cd60fe5a5816947176aa724fcc0aaa581ae8b2db45a29a2c9cff5b31a27ea5ccf0db5236a16b08a9b433696559c5b393,0x152f68917edfb7edfb026d4d7b39b064a2ab4546d50d981c97514d0699ed335a6636c66d8add6a76cbad163f7fb7edfb563f5ecbdec0b153928b55b6a668b10b,0x959598d5cacd66e5662e72656959af5b593345e566b1725859a195be97b8de4b18de4b1a069877f002004e92a5254bd8244d52c1fb7edfb7edfb7edfb49616,0x16b16cab164d16d96a8c7b66b3d957c58527dfdc1240d68e5a4f04dd254d1a98392d68daa9c93b1b7336d6559d5b3a36e4116820db9999c96e4566dd25901d7c,0x9f589b7baaceed9d9bac14cc3dd3d9a5b34360368b0daf1b30b645791e0891b862d6ce18b5cdc4b9e63ccd44f2e32e32e0932ecb4cb69875cf6bd67b95a55b2,0xb1b3959b05cacc5ed5bacad2b315b959af1cacc2ed3c760f9dcec763b495fcfa34f7f3cfe99e7b4c07b2cf01ed74dae5b5c3aba8f5356a62eab55b6a661127ea,0x9718f7875cd46c2c1272f51169668b59b44547d11f5fad9ed1729e3b21d4f9180eed7edaf9d2a5326788db09b54377189d8dc99b8b3a4eccc4db9905a7b6256,0xa89abd81ab9a8a03bf33145b6875153db0b06e3b13e857824122e00bd5d47ad6351356b0299b511fa857544d04c88533d3158118ad82c5646758f560fc98f,0x80f7b5ed15d5134232214cf6c560562b61317ca5828b4e7b67fed48e341fdd20350307bfb81a5d9fb5a33f14ffd04f5563db419e7ecab3d5a4bcee7adc302dbb,0x13c56da0db319d26e8cdcd956cb6d94caa2e32ad92d881f3905354d9edb21b0e340b6d9cdb1db0634358ae8c82837a1e661d96a86ff6785c0b83c0c2cfcb54b,0xb912b6f33e0b0a75f25c99c997b972e65f4b26726757a26bdd7b8cda6eb1d905022321473d6979557351a35cb933a9252d199468a1dcfa3933b429fbe96129b3,0x2370631099747267cc3987f42e00bd5d47ad6b5136db511fa8577ce2b6bbf85b498adbac56d4758f560fc9aaa27a3ae6d96160939ecbf28b6c345b71a22b9f4,0x1f4621f5f4b0d30e61d9f5446ead79dcf5ba605b96a26e5606e46a2e7d7e6628c0d5a9ed8583a09358c857824126b2c25376bdb699ddd03adacdd45e6eb6abcfc,0x4f5fd8fbfb80ffac7fee7feeeaf6eb7df2a853eb03ededcfcc03f3ef7f7f73ff7f7439ff7c7f7ea9fac25386bdb8de713756075b89b70b7517dbadc0e58717d,0x7d53e7e630e61cfc5c455e3e3e3e205396fcb77301fe3e22baa26ec6a26e665a2fab0b00e9ae3fc7c4ffdfdfdfca7b969f8a7fdf1fbcaa7f1a089911493ff13f,0x18e096f56ad32795b5b4f2dc0a1e7cc9e67f4a61bc92bcc93b10da0bb841af35cc2a2442c25396bdbb59ddd03add4dd4616eb74b6e875f0aefadcefd377bf4621,0x5be049b7b7eb289457d6bba6d4cb249bdbdbdbc967bf69e0c8073afdfbf7e56de3ca7975572b95c9e7ef1f781372bc92bcea8435319966f4abde75c20bd0d1a7,0x1751a1a33b6f96eb7b3424f28a35beddf69437d33e5128944a2508ec6537b7b7b7ea6f6f6f6f25286f6f6f946a6f6f6f6f6fa34f80267fad7d37b7b7c00b6f6f,0x756af1ce46b18350a1aa390995d4e23ea5e8b4825bfde7420f29e5b8775383a292ad4c3792579aeb4420d79af79f8d5ae2f2a74eab7c3600631e7651a9eeb7bb,0xc732a9549970b6863dc70473751e8d547bcd4281ab373ffbf5c91afaab5cfdfb575c09eae02d894143803d8b8984cec7db1dc39c771e71e3c78f1e621c828,0x93ba09dd04ee82732849c9c9c9c9f1d71ff5d13e94baeaae35fcd7d6bba6d6b371d35cfc13bb9f6f27f9f6fd5805b81b3ecb678cb823324ff693ff31cfedb8db,0x18727a9dcece1ece93b5dc2d2ca4e93e1e9b0ef0fae951dabb5cfaa76da7086d301374cbae0eccba65d33a9bc3d5c199f6690ea668970a773ee12cfb3803653ed,0x1549910da2c3dcf990a2ee8fc7a287d6d2b75047e310ca6a7771065441bcb1170a9da4a963ab760de5b833d87016ec732e26ccec0e6a0afd6c7a538ee325ba675,0x132e28ccfe9702684cad25a4b49692d25a4b4b58fa6e24c1a81c55b7fbd43ee1eca6e371b8dc6e2da6d43ee40f530f8deac7c87363e18aa12b5c4997b00732a9,0x4ce5378f8995d595a4b49692d2bfdb8a54f194b8bb2934a694d2994f425193a4de9957106dadadae40f570f65371b8ea65c1dad25a4b48d299703665c599929,0x6e4e86428d6ba8fc7ac7e3e7d155bad083d594d6d6fda4e7f6cf6db8fb71c6a7adafe580db8a35499548723ec84e12ff1ea263c78e663999ba8f8fb755a671a2,0x6e2e32ccb0237167ac775c45d122b853867a89704771c11a94cf9ff726ea3e3f9a3717eabee6a8b48d544519cb93566e195c62f45a66265537171879d38abe7d,0x9954dc5c69f9fec0adc5df9fed6b735b920b20ae10d19e705665c7d993ededda90071feda8fd6bda157d557cb6fd5be4e5f693a956b9c771f71dd6d26a932a9,0x330984c015fad96191bbc582014aa5398bc58a1d1992ee5dde47791db5b5d04b90374127da749d360f2d083115f5d129674116b7ed274253e6d29f3d13adccdd,0x208e6d143ab68d1ed1821b03b6066e56dca5da391b37d6e5adca98a984c261307246e46d059a0abb1cc5b51ec298b949bf337d6e4ee60e4adcb1c7a872e75130,0x660e48cdf9b99b98348d2f452545ca5ca1cc261304c543933a8732751a292a2e531ea1cbdd437a61692d224851eba6811c01a2398a6bc7ae5268fc4b5ac7d5a,0xb9bb74cba65ae0b5cd9c3fe898f1e3998e645d6a3e3ddd5b8ce2e352ed19ca62d32b8d30984c2617729fbbba2e5324a5825c92992e60ca63bbe68a3cc26130,0x1bca61fb63aa038ee76e3825ce1ab4c9e5529e5b9f9d0cfe98fd717925798f87790512d5e4d7935e6b984d7179b5bf6939fe33dc6e78dce9aa0b7397fcb053,0x75ffea6a140cbb759309a534a52a84ca5d0194ae971b8dc6e237b8dc6e371ae795b5b603b74dd374b1e58f19ba530de495e63d9de4020a5a30a5cef4f9879cff,0x37af5ebd78c7dcfbaf17bf6ea63a2bef3f17abccbffab75d76fb21d746a29a5d159884574543ade7437b0233eded8fb57674d663abb32f2a5537af5e0a356af9,0x64037af5e54aa6f0a84cd53a3b9bf6cdc589a8fb46553c3a732b8c66233579ac273782eb89dcf7ed3f5cefdb79766a5e90bce88e2c6aa2c4588b11622c05578f,0x801e0a1ea9d29886d5bc9fe7dbf5f2875f682f90448e825d75cbe6fdb35f208889a85031f4b83fa43ee35a6bdffb58ba332ec45d899c62bce8eef5527fb49c1,0x138067c23a43475135110eb78225d31e7e3a5b003ba237436007fb49dd04ee8277413de75d04e4e4e4e4e9ed53a4311fc5887e4f5814625c74ced776b886d4fb5,0x1ef1d5ed8fb75151c40abcdf72ebdf33afbefea2df9a59f57644c46f2a55378d2985d29ec238e9084c4c39c50fa8aadd53de7d47bd1ac5dbceba4bbcede76f7a,0x154aa6f035539e6f6c0e6a2ea28266b89a83504cea2dfa5108bb05dc15e0a1bca954b64757828d45bc8a80fa8ac6287d81756ca1d875090a3ed4a03a8b7952a9,0x136a5e8259f4bb82e46c175160cc6cd83817b0e90d30e2bf75077ead74566129ecd4f2d706b9bd670610b7e145a0a05d53ba7bfd381604c3f682e48c175a60de,0xdc75bce92c300c030c1e6cde746779d49debd7af7a304d5d71eb7bba774ee9dd3ba774ee9aaa3a7b1628d8a7eaf593f62b7fbd6f5eaeeaa026d579530bfb5305,0x238186a3da4bfb97760a15a6a0bb295a6b1dd32a8cbcc09860c0300c0300c0300c03007bc1c1ec1ec1ebcedc6e371b8dc6f1dc0704c89d3d825442a25c6e371,0x25ad19ca6aa6577a2f41901842290aa6f2a6e22cc6c23abc65e17388bab4877413ad02310f3605d41ef75364e9b8600090b9c23b4ef05345822ea0ea869e499e,0x1571ad6fda4e09ef330f7598eb2d17587fb0acea4d53795378f38767ba83d7ffaffdd2dfe3c112e8ef54e8ed9c7aab37ed9baa750716ae2d18bac9a99218a5d5a,0xf782ea6dd015015b882f5847522f4816dedcf8f16946a415abeaabe8481d00538a45d02a40a9b8a9f522d5f4862e98ffe869e66fdb351df0a22a2672e5e15e6,0x15f151d2be2a3b9145474d858581855c42f37b408c41e56547a321104bae356de37a0e7d3cbaa0a1e7ef1f7af5ebd7a41bdd51bd9f67cfa63ca6161c31efb4])) (by decide +kernel)) (f8 n49d8_1 (GX 2595 n49m (Y n49a 805 4096 [0x4f2e7e0dc21a675c5e495e7542910815abcccfb1089af35ef24461089821103a00a7148bbfabdd8182f28b5ff862ebcffeed3c8bad5351d81a88a899cb93010d,0xb57d557fea17705782ba5c6e371b8a1048108261585f45f6f53fe8ceb8bc92bcea8c23015ad5e6681de6b9876e97932f25dd15e8e757a5d7db5119044de80c2,0x25ed85d8588ecec498fa33ae2f24af3aa148840ad5e718de4d79af79349af265e43143aa1b43bb33740eaf76460dc7a34116a873e8fa13205b7b73ceec0d905,0x89a89701309f843053022a10b1c534ee8fbf4418a121c3402cece3aff862f9c62d0a102df72f07cbc01b22df2eea86cf9d95825d8de758e37a04c28d4cbbbb13,0x177660b40b3b4fa7bce29f7bbab11a15de18a0b3b38aee6c5214852ffa208a05a45ddda20b3b3b6456fff92ff92ffb7ffeee12b20805d413035c1ae0981f8135,0x1bf28d3b8937b7b7b79260d6869a668e3b63a2efcd4f2e887bf4e9c38643b3910e2cc8c566191b99f5618677a60a4290a4290a49bb40b429a6767059c160b618,0x1bf091a6fb3a1e059f7e5f97e5f97e197d9d0dededededededededededededededf8ca3df9d9fea6fa6f6f6f7e66dededf02adbdbcc976fbf2b984fd76f72afc,0x170068dad1b1bc5b7896f08e158c48c785e0dbc2808de17826f949191d113094e9ff07ae9ff2e35b46f38545721dfdb073d7b7e3e6fc9d1addfbc032712fcbf27,0xdc9d39e11ce77badfb2cb0d618cb0c9d3bed4a58d478f1e231c7b2cbee503c632c30d618cb0c10a8ce43c436106c1ee43c3b32ef333c5333a23743721e19bc2b,0xce3f54d111ec795761a8509d3a73c2b9cef75cfb91d3a70e190eccd319ecd30decc8c666194267f4997c7358698f8e43f0422d91e3c7d66eaef91608350a06,0x26640c9e39618e8acc72577383ceb78c630997867163551622c4588b1163be419c464f33fa5f73ee7dcfb800f2184598ea6f38705745666b238380be0f1ac61,0x13138333dd47ebad630f707eae0bb7070268dcf83cbb78f7c19c9e1dbc3d94e29c75cce4651a697dd0e0cd3282cd36b27130d9e8e1faee1c70cb09b31849aecd4,0xeb9d3507864237b8e2c78f1d349c7b1e71c7d783c43e6f59e6fcdeacd34d3737e6fcdf9bf371c321ddc804beb0478f1cc8f1e39a5a8f223c79a871cd3694caa,0xd0b4a525a53406f7af5e439c4cd5e51c61d78f7435a06ce266af1ad9479ac798eb7de25ec5671d8a9ff1130f0d1d3aad1d44b45ad5f0e0e0fa2239a66ea9a647,0x645f8e35a6b7a0791d113424f9c512d478f1da32fa1bf79a04a84da065079672f40d42850ecb535a142c4706f13cf14cad3ecc6f1dd9f9bcf0bfcdd50e6f01cc,0x7f7e6ab3fbf7afdfbf7efdfbf7e97e71fbf7efd3e0f5fdfbf7eacfeac9964bd3f16f0c78f36de69bc1c8ef244752bc7472fb0bb7643cbbbf9d5f76fbc5b47589,0x16f9a9c24dededededf72b95cae57703a729fdfbf7e6217fbf7efdfbf7efd1c6e572b95c81d3e2d162fdfbf1ab372b95c808dfbf7e36234d57a798f35cbf0e12,0x169f293df946bd4b403bd43c653c13403b7b7b7b7b7b7b7ea6f6f6f6f6f6f6f6fc651efcacff537d37b79ecff976fbf2bcd81f75dbdbdbdbdf8db7b7b7bffb6f,0x80162e78d311b7ac737169ec12b9eadcdc546e2c4f54f4f6f65d558b113fc7313cc4f3176713c42c58b1488fe2d7162549755a6227af6fc273c9de9d93a38b27,0xe29af323c398815f88390dccd820cb98b1358b14873c58bf62c5aac559422e8e5da7d537162a70f34f6b2a8d89e1713fec16a422ed3fed3f64b9e19e173c2e,0x713cd3e205a5d54692ddc1d2c10e627989e620fa8715cc58b15dd8a3f8bf5899b12b6246f5aeb1c5a7c47ea9baac4d47da32a9e1d3b38c58b119ab34d89e3dd3,0x129b5b54f50fd47ba33d3d62528e4dec594bc3af75ebddb7cbaf75e9743232e01480bbf471974e31c6151bd636f571c643dbd7b30a4cf76ccf1a6286f5ee6ea,0x12e30b4c2abd1191eb2d1ef0a4fc91fc713f8e27f1c55eaa8cd4718e31c638aab1074b05f6c71791c5e47157a7e37c463f8fa18e2ca38e7ba8a5535aa63d3bd83,0x10e9608709de34f1ab91f0fa1cf2fbc111f428e5b9e8e235969192388b15376bd835398f1c3d1d3a3007345cc0ac05fba7369cc848bd43cc798341702383452e0,0x4fea94bc29973f368bb2dd2ab13c2905ac17da52f0a5e7ebd7af5ebd7952a9bcf109496bcd535e1ef1ed5bc6a3ec56dec59f98fc3ee47b23c716dee1c78f1f42,0xe9f4f7af5e358d6bd20baf2822e2ed5374f598fe9cc5c62e422e8eda2cb8fcc7e62e369dd75e9f1074b056f6e5d592ed3c01c3e973cbef0b9e18f0b8fc91fcd,0x74fd8f63f8bb4fa7fd7af5e54aa6f1884c645d25d3addb2e787bc68ba3e9eb12e3faa62e31769f545da7c48e6dee1a7b8aafa27f2f22e8657a7111f5d3b5a7,0x63e5da78edcecb8fea98b8da776171fc40b582b7b76ab3a7d3e9c3eaa9a31a78616b394bae733f7955a3f8fa7d52a8ba5cfeb1ab88b9eb5bd42ed3b39174333,0xdfbcc7d1dac71125aef772a73bba3f666ea3316b93a77bb66925a68e5a69bab13a3bd3e28e5b8a396c9345cdf8f5dda7d3e298f4718e31c7162c58b14974f59,0x97adf8a179bc06203cfd8a9c19891d1cd8b30ad04abcbc362bce713f57c978b13af8ed5b8e38c66f63ec3e2bd8798e37b4e0b639777864cde3e0b0562d6afa1,0x30bac7a08e201efe8e29c4c3dc1eab4c8e34fcd1c570e47791de477472fb17b76fbaf90efbb7ddbf9c716b8b5c5ac743adf7c66c2d4e5625f29d396230afb7cd,0xb7b7febf2fcaffabb7b7b7bf136f6f6f8006dedff8b124de48f894dfb55df6cd7852f0a574ec99f57aefdb35d3dd902af0a94a7e6bd7cc69f8f96d9cb5eebd,0xfef4255bf5860a46aa2c60c63d21fa793a24e8e8c9df35df9204f7e51af9ed00ef9cf194f06c729eb537b7b7b7b7b7b7b7b7b7b7b7d965bdbdf91b7b7b7c0b3,0x82f9044c4646e67d580ebae0e423f2edf97b6577dbe83ef7d1624dd53415e8dc10d428083a30ddefb8c49a66166166166167c9ff31315f72dfb0459eacf5f84,0x1f4af513f5585c0d88fa8c4b5938afeca71f29fa8dfdfb7dfdf8fbf7efd4fa7dfbf7e33f7efc0fdfbd02c62ed1093f53b5c99a2fb4d1350a0f91d186fdfcd91c,0x18517eaf3e91d597dd60894fd4180238f40f7829a6c111f6da2fb2d1b0fc6fdfc089470112c7b43e063cbdffc0fa3026fdb71e8190bead56ab55aadaaac2506d6,0xd0a10a4d0fe73fa6ea9a09f1f2bf4fb0c17d77dec6cdf51d0350be51e28f1f51223e8b10159f75cc789c709f31ea159fa11f8419f9f05a2d16b57c383afc29b,0x135cbf7efdf8fecaffdfbf7efdfbf7efdf9f29a66d025426a354197a06a1428765baa14044756fa0e5ff7efcaf68b3f6fe97f543f7efdf86ffbf7efc525bfa850,0xd8197912cdf2f2f2f26f12d8201b12b425ae25309446b88ae572b95cae572b95cae572b95cae572b94547ea440bfefdfbf7efdfbf18fd42ec270462beeb14cd4,0x27d35af52e9f29fbadeb497efdeac385fbf1f7efdf9034fbf7efdafefdfa9f079015de5e537acef9795edf6f3b79dbc77df44751d988fc0dd10eefbef2e37db0,0x17b6c2e0ae3e2374dd3757fca583f0b12d81f6f6f6f6ede25b0fc2534dcc579b5de18f9e6b34d3d6075a05775bd6cd05782ba5acba3bd6f5b3415e0ba23a217c,0x60a9801de118448dc419b8297aabf67f88e87cd6e84056e869f2ba2fba1bd9ba2ffed6f6fd7f6b7dfaa2a3a016e0575bdbcd4f66dbdbdfdf6faf038fdf3ded,0x5befd515009545aa83ef7ea6d31cb6387defd2de1785b57dfb9bf63bef9bfa25e1fbdbf6b7eb7ca84773627abff423f436a8933c5778aef06114a2044c15bcfc,0x2e4eee23036dfcdbf4344c8d746ba2644f9e02260c1e7e417b003bc3378579f8371068e0b9eaafc08704024409019813d3b3320046409bdd815f8e37b7e31c,0x13eac5c1da3bb8056fd2c63d06cd3f20d5ebd78769f9af75ec1e0e647bd163b6c78d8e9febfb346b16a3c483c3a43104afeac47066f0fe8e7c33aa74868b943,0xc03b7e86899a86271074e9ca0edc1cbacd8983f7070ec4bc430561cf404881203b026871bd0258e37a26900230137c30277f64f93e04aa8cfa011ea9ea3a4b,0x2044e4edf2c9c9de0193e3809555a2258097eab2aaad112b1fbbd3008da869046ba2646ba26fd3e45a47968f0e021bf536ae229aed359a6ab4d47042e081c0d3,0xd774dad7d4c86fbb7f538f671ae089eafe8cfb3c7ef6fdadfada1d6f93884874e1f19be2be2cd8984074e4f16de25d390e1381138e37ea4b56f270278044f7dd,0x15d1ea3a71cdd906eae97393e851e9bc75fb9bf6318f424b4fcd7b084cf70f14c63daf75eebd4f1f9377d1f33f4f2065c0c37878cde404352bc6416edf76015df,0x7d3a8f6c48226e88875bcfbed3d10c25b0bd088cfbd7af5ebc675af123ed496ade4fe4bc9fc89fc89ef3be57bc84189eaef3d53f038ebbc3c76f240c67ed6,0xdd32e9c6b15d09fdf5fd9a2e88e889f9af4893f21159ee0c4fcd7baf75ec1e0e612adebf4b78f7d80d7ea031efb58faaee98fae21bd1bca3b79dbdeb549ebfab,0x6faf138fdf7627d611fe5d85c21c7c46e9ba6eaf9f184b096f7db07908cde01e33acf096fadf9edbbcb73ef9f6f7edcfb73152b7361ab9ed7480e75e417a3aa,0x5cd9a38fddc20b82d7058dc25a3e38407054e158c48c9d927ce69c4e27353d43d49c7caf50df2923126fa649e05f5ab29ec04bf4dd0fd57f4605701bd193d,0xbc2810de17a96f94918937db2461feb3e067bee12dc23b83e6ab2d55d9e438467076e0e5f65915b21b3422b835665f766843665e3668426674b6720e111c17b,0x15af6b60c1096c1078d561af83a6da8db4daf837666466c88d7c1b332f233424b33af3472f8317064dd31af8306e14d1f5c24382b70ac6d40d4f9ef501f2be7b,0x3e5e4677d32bcaccc293333bcbcacdf78385b47e7c214dc28b184ca7b61617fe50a0dbfd4ef2f2d425b0c2ebbf9684b352cfacfe6bd95f87efdfbca5fff32e0,0x6442a33351f353fc56bac428fb43098fb4e93a5fce84f6df7270e6ab804de2c26b164014af0ca579abcece1b657e06c4635c3c33cab55aad56ab797955bad56,0x6ad6f6f7f7db3f7ead6f6f56eb6884bf17bfe52c2c2fb7a62dedc97ab0cc7efdfb315e3d729308f40c4d63ea25b00c5e0e34ab4de18f2155b5c38e19929b24b,0x266161999be5e5377d7870c68fede2165c2bb9f0cbef36ff537cbcb575ac1a12cdf33e13f9af7f5e6ff3f84ba9f585850a34f4c9adab55aad56ab5bdbd593d,0x6fb57e16ddf3ededec2d090b4c48a452297dbe6dbdb9212d87e12984b98af56af3731aed44b046f2e37db06bad6142acf8882c2bbcbca6f5a6f97919df4caf33,0x63e69a39df22fee47e7c33e036fb9347355c026f79f8490052df9a89d66f670dbfaf365cca2756b817469651e50bb78af4c650d21e058575bdbcd4f66aa57f7d,0x1074e0b51f68ccece66f2ebecde0fefdf815805dd9c341ae5d2e6176af352eb8f38b3626c4d897867860e2b8726aadb7922189c30b9a3866506c9ee4430332f3b,0x25c644c8d7795cba5cc2ed5e6a5d71e41231a54e4f3f02b3cd3bca196f11fd31e79430e6fafdfbf176a05e6a6816b4ed027ea3328b6767678646cecf1f31fa8f,0x1e170b5e170b8504af82974e3436e5dab5938ab6fd3e5da95daa6bcd3a337519949de986a6d48f9a6ea9a8e9d170d71f867666a18690d2becdef3f7eacd89780,0x12f8696d6fdd90a765ee5f66881f67e9338ecbcf334c7b34fac290ab20ba5acba1ddd3dd9075201bad17c6fe16a7524b85c2e17ee170b840e170b849c53899c2,0x3ac7d6e4e93a4e93a35fcac246aa2ba764cfdac64eee9eea2ea40b761b597c7a57c13d23ee50ab79f4fa7b47a063466fd9fc24503640224c9a77470f6099f046,0x55c666996a6999ad19fd334c232207c32c8689117fb4cb2b393221c1d9f3265974d7221bdd137747331732de98fb49689e85b5200851cd3fcd78f5ca7f99742,0x3aaed7af4dfb55df69eabaeab4efda6595dba65d873665d32e99ce27eb0e4d94d5a4f196f3fe7dbe6fe9a03c0a53cc9bfc9a6a17f2adfe4d34c2fe609de3e9f6,0x1fb4fd743bb30ffb6f2eccecf799ef1ff68b20543b315c398b0f0c5bccecf7a47cfb7fd440e66968cbd7ab9a4c69d4d211235ae8f5f8d282bc7debd7af5e34de,0x19748ac099f6abbed9bae77edbdf51dbcede3beb9d14a8a77905eb79a5f7207b34b48debd5cd263497b7af4143267800f7976abe8ff5faf5ebdfaf185ede0a33d,0x64981ae25704cf1f1f084fd0eae2ae2ae275f8229e344f07a7f586bf475f9ac65c642f3a74e9c186a3da43db87a6d8ce9d3a70e08eeafbe608991b8a9b4c55c,0x2e59d3a74e1cb1dd58360234182cb04194287b96580b2c3bacb1a9748ac657cbe141bb8115179d38165d618879767de274e9c94b34430d8df38958490ac14aee,0xf2a28f7db61d15fdf7289a29f2c9bf6b650a7cbeca74b052ca3cd9bfc5caacb2cb0ce54d597c532f31628433a721e74e9d0f8e74ec73e5a8f659120e225d965f,0xf07e975715715719cef157ca5e2201bc1e931e0cf1226de331deebc21ce37fadfe2c5ac7d5cb7f5bf52a61d5df22fc41a0d834cca3bdd8b2cbcdf30d34cf9,0xdf27d0f87c3e1f0f87ca787e1f399c4a7070f652904f844ab8827102e28be348690d21a4348690d215dd98a0e00161e594dc5c3d9487c3e1f0f87effcc7ba413,0xddd8e0f4df56372595f657d95f657d95f657d95f651797d43ab96fcdd5359eac9421f44783e9a850c364df03c078c18dff9cce14ab0b56062a1fd94e73399c,0x97acb832e0e58c4d11d97072c964c29a130b3f09737c041898c216886383d265646d327432e0cb832e1345f72bc34cb83964b254ed9cce7067e12d0f821372a,0x6494b303922a1fd94b2929914c7ffa6131610d1ab52545c50d0282381a10a7592012074229b3f1c306847ea757157157098b0e8a4a8bb64533be451891d595c9,0x71f71f4ff98a8876accdacc330b8806cafb2bed4473b966b6345b11ae6ea3ddddd5694ba23394c5b054f1f4227162c57e3df9b7e698314c261311f18a14929,0x1bd9c45d88887b09bb4acec535658ec40b7a4d6713917ac3e33ed2675b038d3bc36a759b5735d15f0e0ebe5afd6f63108bed5fc46bbf8e21e357e455dfc7dc7d,0x1ffd850f7e5a4432f98664e86452c8a591495ce670a55a194c4a329cc322911e8f01d20dc877fb4a59ca678994dc64a42858b5fb1952972df6afc47392af48b3,0x2f6b42921c5a665092d0c44c27e55f32ac60a188a5b262ad8b14d0b1c536ab15dbec83e2cb48a5e87124ff744bb166ea15de98a5f600535fbae0a672e5f4c15b,0xeab7ec435ac7ef6e07ab2d592a6b7c521d841479790aef2ff76757b18d8445f32f197831158c45bb858e2210b1db7d8acafb20f8b7c535126d0f659668853ded,0x87c5be29a894687b1a2d14fb7b715df1a1d7a10b7d54d91d5f3b8a5d071772b4ca38a27d72a1e623a4f75bd68aef6c508f35f0839d212e5be618cbe5ef7ae03,0x4abb933b241b2afdccef7df41df89277e689f0f4df2f41311edd04c41375933e9772ee946a8956d8a5d87ed65ef78abf7a43ab031158c45690f1dba58acafb2,0x4a55b77233c2d3426d094a8579ef90c77ef6348690d2d878fa2de44bb0e8d16c9485e68a7c5b51ceee59891623c1f0f87c3eca8ec76ce670a5dd194c49b29,0xa94167ed13cda14dc2bd95f81ac52d8fe0fe3e3e3e3bc55fe27889f73e661b0cb0d7e8ebf358348690d21a45eba7cedd89662d371a91dd874a5989ba52ec4ab,0x645d8868ff1f1f1f1f1f1f1f1f02a275f0f3a7706646cc6c544dbe0bd2f8450be13a74e15d39a1e265d8a5e1144e2818c367c7c7c7c7c7c7c7c0a4282cd456ac,0x10c6ee56c777473bb32b7457628d94bb25218e9ef8689d508eede98c712428e290a08e0428f31314ab4c25c12f28423f8b87fc3fe1ffb161d149485b22982184,0x235b1137f98bcb796f2de54007222b1ab738aa798668714ed7e1df8b077d948b27245732d9ba8f770756295b292ed19cb7d4b058ef2844e2c5899c5f175599a6,0x3222adc54be1fedbecd2d99dc88a877d7a9df8af77e77da2a458a5e1162e2b58c37dbe77cfb78aee2c5d74533b14b370d5998af657e1981ad82d68e0038dc01e,0x6fcd06c1a6310934f7883261a6999ada9ca3c3886e246331ba922fcd20d55feb64d1c76b97346465a9ccaed05cca3cef6d315fda1a5ded9233f22255bdab6b,0xb3dc5d3d82e60dca5a0c306521c5bb87960aa2a2a2a2a0266722961c5f45f45f643f998f7ea05ab641d44d4443a99ce2f99889adfa1d6ff1d9c6fdcbddfc923,0x10e574b743d267f4fe9fd2654545454545454546714cf9cce670cde5bcb2d2d2d2d2dc3f0f9cce7074f609145cb03883e1170f84b4b7054545454545454545454,0x135702ae0d7fd0570c5706b835fafb1d0a9db399c050c9065b182676d7fd96969664a73c99ae66b99ae0ae66b99ae646e1cabe3843a8dcc9faa6a19372591c9,0x20d91aac1d6cc6787030d47b498472f2c16b5b4b96846da3568655180793c98bd1bc606f18afc2bf01bc515f1c1854fa61112784b83e06263174c1a692c9e9,0x9faa6ea9d41b9fb73e6e7aff4864ed33e331c5338a576345ad19ca6ab05efba044e2c5899c19ab36e4d3547bf4545e3a8f26eed002ce6ed085d7c5db140a6d3,0x830f6e1e98316efa5b1c58ed19cfb3926fe6e9588cc66332f18e351bbf379232de774ee9dd3ba0321db58d62ceed9d9b3738c8758ba65d32ea0eac63bd4cd6c,0x4e4dbfa3d8c420cbc6bd51cf2469bca552a954a457c746796cf0d9bdc65b8b775ccd70c3a8b39271ace3299506b659652a954aa53ad37517307317307317724,0x167676767a7e5a599d9d9ca9dbed6767677416cecff4952ba324b4a6e964df1878c9841b00d962b62e1ab4283937d710f8d30887357ab9a368b5abe1c1d7c30d8,0x2e66c59ce62cc7bc74befc87af00080a71488116d660ae0af2dfacf4d4faf9d28447ea9baa4a3993167358a672e5f4c183ffbb6d088cda2ec63ba20ae0cb4b57,0x13bf5bd683716c648339ec133e3ab45e6576325dc52e13157058a8bf62c5f357162a2edb70bd6bf7aa674be2e581d0a04bcf7afc70bb02a1d81363cbc8576b694,0x1c57f18eefe628ac2862bed08a2f1b75303380acb00cb3db119c1f78e8fb7b715dbda51a2d16faa8746576be7706700d88dc16714cf796e996969696117da2f,0x4ed9cce035ddb982e56c18cb60ae822f2afecd3d9cebebd6b908c86df01315aa7325dd0825b89ab4138e2ee5dc576c7abb4b15ca98b194c59888bf61fd597b61,0x6422e9974cb3fb67e684cba256265d32e99d40b5ef900d6ff5135110ea64fc75fde5cb1dcbf9f871a8efcca132699b879f32799fd3ae374bfc9d8ed795b8ec76,0x33e7a33a58e177feb5c8ebf37fd7c55571c7bf2ce299ddd87418aa85c17413f1c0bb6b03b5300805cb5a0d30683dc6b38e9ac3c55a73d10508269173d6e3d1,0x5a01af8d97c1ae11bef8713c4f13c4f122bcf621591bcda186c6f9c4ac2539bc4d45f3eaac42b966b1bcdab0dc2bd95f81845e23fbbe2789e2676fad3c46eb,0x400e370868d6c44a26440040538a45b5dfeafac40650fe70c66ea9baba8e44d19d06a77d3064ffe793c9b89e2789e27899d39a5736ae4d7c6e36b879d3b8340b,0x112faaaff94bf5dafc44a2bda8388b41376d62d446411ff8e0af3f07117c23918c265be70e0e37a3aa39f88b4e42ee593a2e38db5ff3235d1ae89911ad83168e,0x114dc2bd95f81ac12bfcb3b8ee3ba76fb89e23a9cf9e8ce963b9dffad723afcc2862bd5d5815d19147436ec606eb6be3998381f3daf68b1547cfb7b7135425a2d,0x4ee3b8ee3b8ee3b95d5aba33e8e971cef879d3b8342368367d1caf82f5be11daf84e0b138575ac52f08ef71d8c61b1be712b094e6f13513adaa1289b2951d6da,0xa31f6d105083f81323250d1302f1cf1c89775766bda04c793ce99f6f3e7d56b44de5abcd7bc9bae0400f2b45ddfed97bbeb5ea3d1fa98fa30de9f18617a3b8ee,0x16e681428fd6d02776866d0addb47418fa60b40bad5755d17ade0868ac8208fd6846055a604bd10728c40344eb0fada568801ca311aa05ff5d755d575b0a705a,0x9e4b9057204c13202f3a67dbc8028ae828a5528c268c2af7936c1778d278e4af6984bbbff32f5ecfa4ded208decf5cded206decad79f66f4c6f6baaeabaaeaba,0x16e9ba58f2c78de98deac2ef9aef9a5d03e1f0f87d7467dbc82f3212f5a255b2e21037ae109d237412d6ad5730f0ac2fa2fa2fa6f4b12c4b12c4b12c4b12c4b1,0x168f2938b13624c2786788e309e17757f7e9e9218d740a05028141b85028140a5767dbc80c2973ba8535096779076d375730f793cb1a6ef2960cc21b9bdba5ba,0xf95e5d95b799f4878d3150b7316af35ef2637abb084b1620f2f5ac2c0de9a41bd2eef1a78d02643dab6fb3ede417990d7ad137935e6bde4dd7020e95984851f,0x1d6fee7e6e06e06e1a03c647cc23afcd1e388bfdeebc21ce37fadfb299d6b7f63577c8bf1068360d35ce95dbf52de594bf1198762ac78e65e9b7af37cbbeb9df2,0x1bf6a6df9ad3c4e3d370f11137e166166166166ee5807774976fbb7da31bb7dd91077d0df437dbd31f6924211bf98808e042bfa2730adcc050f9d6fc3408d521,0xc8a36a6fda7b47368d75644ddf6afc8b3bedf37e7dbe6fe3e4004912626b373069ad5fe62bdfd79a6126fdbdf22fd4af13e2e455cf97e2260cda39ecf3ee39b8,0xdfa1d4ceb800e37082327fe9fdf8f01e8e3cd571c66635738d5315a26b7e87532f3f7e7df9a0d834c0e944661161d9c5feb56bbde4c99f6abbed9ab06d609c8,0x1a7f99fd9f8f74e6e0cfe0e5f8cc44a39e8e1e0c805d32e996906d1ed09974fac4cba65d32de7923c91ede7de5a3ee5fcecb3dabffe55bfc97a20c11aad6ff5,0x538a71d73d430715c39351aa8cd1c45a45bb6b16a199032df347071bd1d51cfc45a9b7119da67b48991ae8d744c8cd1c9a8c8787136f1234e7c33113068d1daa,0xa7531359f37adf82b559a69a634d38367ba8f585722471dacea7e6bdd8fceebab13dbd5eaa1cde252deb220de13897aeb8f5335ac5e354b26f13e4f5783271,0xdf586722475cdd536b2b0ce4349391c6e9a0d784e7ce7ce7ce7c15e0c75106a1ec497b6d471358faa893511626b2f4f56a3886553b52d1a59b127d189aa75b,0x1e7afbe9bbf254efe8afc59746a399a9626d1a3c7437ccd534d3597cc8eb74c834d0698c3055a99afd491b665feb8b8b5abeaabfab663b9f7c88fc8ab3641976,0x98691c662f9772c43bba3f390de2d168b45aff0b85c25d1bd30dc490a399a04703598e170b85c2e15730e749cab2b16cf44864806d3e77312d6a851e00dd7c,0x8a42902bc129487690ce4d9c3fb296ff7209ded3b9a6f34dd73f4e7e5ca3b93570f2e425a5a58d008c5214852ce7eaf33d8329349c393466fc09a4250dc83d4,0x1eca717bb72ef76ed64e2799067000dff9cce14ac4b048a4dd805214852148521485267f75896ce459cce670d0b32d2d2d2d2d2d2d2d2d2d2d2d2d2069014852,0x178f7acf93d6fa9675e9ff8f01e03e509d5d47ac6358a7564e1c9a3a7dd53d44e27ea3dd49d5ac5ce1b9bb30f94b67c5438a76e28d225ca238806ce506ade1,0xcc261b1a9d3339673f6f58b86e40ee2eb9037522da4538957104e20587c3e1f0feb7e015cc2613034b7df51df94977df21be3b36b296f5cc3d8bbf288c0f3cbb,0x66130984c26130984c261302a7eadd01f4306b28ce515cc26130982c5b3ca7294e4d9a45bf748a6694d29a5bee87c3e1f0f87c3e1f0f87c3e1f0f87efcc26130,0x5f98b9602a96cc59fb6545f4f4d6f27b6161602e00bd5d47adab5149d3f3a36b6a8065ef50fd42bafb51563f0b8b3165258bd9bd06ceb14fa032fd7baf75d30,0x1ce0aec6fce2c72bf85c5d8b294c5f7f7f7bfe5144651175f3c0f1a6f8b802f55b8f5c4605c36a293c6093b6a2e7b9ee7af378b0051785028140a052f1dc171,0x545d9c34065e64e27ea15d81a8ab1f85c658b2a2c5ecde8377587a8880cbfb29c77dd70b802f57399c3c1eefcc9bb0673399cbede4c1eebfdfdfdfdfdef9f9c,0x544e34cb45f7f7f7bfbed85801e34df67d02e773d71981715a8a54d82549a8b9ee7b9ebd5d0bf2adbdcfafcde52dd9e54f6c2c0ec2e00bd5d47adb3514a83,0x523195883676e678ccad332f64cccacb32f4aebe153374bc8342645c455e3e3e3e20f77e655183399cce5fae0f75fefefefefefefefefee7e73382bb23514733,0x16e5406ecf7394033af9075399a34af337e04c8cb33465fdd74791684cb1acf2dcadb95875f0c956f2adf5f0be17c2f85c6f85f0be17c2f5f06e9e3986562e995,0x1a7d4e2b0814295f68543d0783c1e0ede0868ac82095f72fce54ffbfbfbfbfbfbfbf0b84ba7bfbfbfbfbfbfbfb8dceee9ccb7417523da47376211b484c4aedb,0x27f7cfefaa80f2aaf9f87d74f75e2faa83e81e03ccececf266ea9ac8383f31f98fc07e63f31f9955d9ec7b2aa31f9954e9a81b879241c5d3c5c978764bb24caa,0x7384b44bb4da0470214730e1f0f87c3e81a61f38bc6af144886ea89786e9ba6e963cb1e58f3c18f4dfc17d5362ecececf259e49fdf3fbeaaaebfb10faaa01fdf,0x1ce67338de0cd0d2ecb51360cf239696d034f987541bcb4b4b4b7d254545454af205e88e022b1d786bc0401e258717d17d17d44c7a4c97cbb9639ddd1dbd319c,0xdeebdd7b8fc07e0c951572554d473faf17516727b1aed33b3b3b3c5ebf0f1b879245c5d3c9c9e1ac9d6409f27c9f27c9f27e4187954658409e6396a60b7f0f9c,0x62ecececf259e49fdb9f9fd8af3fec65b9cb6b5500fe5a99fc87ed2abdfdfdfdfdd55ee7feedd375af0d78374dd374b1e31eaabecececf249c9512a27641c5ee,0x652271a28e79a3fa9a69a694870f21a2b28b52078e3b4dfa7fe9e4d1cc97a68a4a36914f968a713a0568cd83460e1ca486e8a3bb7f3b5a8e606b36b49512a27,0x5a8e8cf9b465294a5294815e89e387ac83464ab24bcdd534b44b55a99c9a33f31f9a40d2066466468e64bdb8a96d24ab9816849f4da4e3740cda9ba6d41cb,0xb41824bb80393e39a5996d7c2723d1353b93567e63f33b7175af8f8f8f844ea1cfeb4744972da4977fb84fb6d2723d102d40601dfc47465e9a2d4c036ae4d83,0x11c2791a5066a0af44d50e4d99f98fcc56f875f9a5348ea5cff3d124c3d127e369395ead156a021cd28e697b666a605b57e6c5df8f3e8fe3e3e3e015e0a14c1b,0x94badf1878c7e047e090bdff7fdff7fdff7fe733818f7f7f73f0c5dd5ff7dda0c35014996d029fac14e66e82ea9cf2d4d29a534a6902bc14298572060930da27,0x144088a453fda22d05b46729a3074eb0ea1e4d687e047e52cececececececf7fdff7fdfff694c7e2d251fb39f949ff631d55d8c421295452934e4a4fe6529cedd,0x40b1ed7b71b01f80fc9f0197bb78d6bd68bd9e2eda5d34b862cff317550069e8c5d67f5ea2d8552ebc7de001014efcfe911fa91aca9d7b6d301f80fe5913caf,0x117d3159e69cf44baf9f7cfc08fdb1555a111fd6f5a0fbb62be165b12175502004502a02c115d05dbdc30f1a342f5c8605c76bda04958f6444e9b93ae9b02e93,0x1170bcf7b5ed6ad1645824223ededcf5d56068b57b76b01f80fe58066a96092be4dd80a59c16704fef9fdf7656be39dba9b5f178da16615a12813685a0c6d4e5b,0x13cd1a2ee59170075d76bacd097dff7fdff7fdfeddce4af954767ecfc7ee9dd3ba7747666be3a1b42d31fbe8b94c04bee9dd3ba2637dfdc49517791de48eb7958,0xca5294a5292203c0821c46b2b20d1129e3866ab77a64e1b52aa9cc78e1e8d545ce599562adc553693d5a7039ff7300da3350d076e52a72539b4489bf5ea1e6,0x2692a2fe8cf523efd2f8aaabdaf682bb0c0ba8d7ac8b6767059c1228aa3a1ef6bda2f9e3a5f9d9da4f662d00398360fa33b38225b03cda33b383ae94a5294a52,0xc75f17299252d58e4af939767e3d78e629ae5268f796f2de5bcaea8cfa2f5a124dbbba3eb1fe1af842d50a4a8b94c053bcb796f2a637dd14c43d147335364da,0xb5aa12268b9a63d626c4d89300080a77e505aa6d67f5448b6db53ca8344f2bd1148a63b445a0d68ce63460f1d6113c9e63406822426f4c128e490a3d65a2242,0x1c62976cc2153db00010114c0e47448909bd3038490a3d651224292be2e3866ad7257c9d3b3f86a2646ba264585985985985915e8b4938e00e990da4c66d5073,0xfc35aa14756c06381e0781f637d6a3fa6a62dddd1ccd4da368d2521f4621f51a1797ab94c0b92d7c545ed280b92fce85b91ab6549a15e091044212f1a5dbe7d,0x3314bc6094f6c2c2c20781e0781e074c051a25926d11689bd318e24851eb2d112147654d5cdd5f276ca50cca29750a3a1314a1347ce20762f9dcfa16ba2651a,0x57b4776af6e81d93c7329d994eb59c41ac5fba26805ead2b6035c0f03c0fb1beb5ea629fa99487d1823d33e8174c34a02e53512b5b95bd2953685f9ceb9f5f9,0x124851eb2091210261e5a5a5a59034c39ddd03a0b493af451d09896b5428e5f2039d7cce1815e6d14c7368dfa39919b668cbd3fe8c42681e0781e0781f1cd2c93,0x193e2279a97beefa22dc42befbbe96f7718107fb7edfb78f59e3de3786926f9c8678f6ede493cee4f571f52c6fd19ea481fa067000a63399c8e0912137a63399c,0x1792686fc687e5909789291bfc6b32759a9757e3e3e3e3275a5d5897f6f1f1b8b58369a6be4f5dc592f9b3495e4b8dc57b196dc7f6fdbf6fd9d559f46036535,0x65f9c930fefefefef4ffbfbfbfbfbfbfbd3fefefefefefef7ce939a656305b75c91b9524a178ec924be408baf99c78faade4c9b78f7cde1a49bf721a3e5b7ee9,0x7511a12e09332c4059d9c58137294a5297fee037055c13f08610c114af66ee4cc3b80b3b388f30fbe7d588297c7e590eedf2730092090d264ce6724acf379264,0x65294a525946089334c4075040263111a6767059c16b561893e60d75f575c13035c43496b333b382ce0fffbaeebbceb19cdb1280989184c4d44f84f77f02d013,0x270a19109c29eef3ad625023efd44b826a234208104087781478c718e31d8b0bdfb10d2192183a1c285e3ccb17627d9ec3c1411416fff92ff92ffb782a50652,0xb7dc4777571ed1dc9a1771fdfdfee3c9bb9246ee062fcb21ddbfc6e0801402ca42f8f8f8f8acfb905925fdcbbb654d6cdd15d93f670d75f6684d25790d25cce1,0x3201e1adbfdd37f74deb2acf35cd339786fefefefefefefeff280dfdfdfdfdfdfdfdfdfdd599ce39a57186dbfbaee9bd4b344e219bfbfbfbfbeb3b9348ee3e03,0x641c1c6f8e81ce4d74d3b8f20e479244734bc2397daddb4db91282efd78f98af21a3c72dbe659757722319a9731ac868ea52d88c71e15afc1eb474c7ac4d89,0xc96f6f6f6edfe50d56ab5bdbd593dfdfbf55adedefa7b5fd57f598af21bd6617b596dfab5bdbd5bada89751229188e36cb446e9ba6eaff94b0b0b0be6597e5,0xd893cd54c7abd3cc7982afc829ae61547c155681a321f5957a7d3845a6b867b4e3ab2066733233233ac33dce9d58ac772ac52b83e79ed77a706ab55aad567e5,0x4f597689f35acfaccb80f0563c7016ba6d72da75827cd633e509e1a09b0d04cd434818f1c3dd65a27cd5b3d1d4130fd4f8a668b8e349e7354e21d99a86acd89,0x146ba2646ba266a1a40d34726a3551d51326eb351c8b493ee6c5b466a2307ee52a7247f02b2377138691fd59b138fb8fb8fb8fb8fa7b79e48f247b79ffbf551c,0x7c7c4eb9d03bb9ff1f18b17e315afc7c7c6235c203f1059f29c934b4d1fb05294a5294a5294a43838de8fe478b28cd1c9a8d5270854e1a909a388b5db76ca1b,0x192dc902155919919d2dbea5d64d66c5939b15ce105ea4f94f52085f9354d90f926e5c8384f21f0b926a9985a20da96981698176f5af1ca23646657c3af8707d,0x3086e4af96eac87f2765912653591fe3376fc7c7c7c643e27233dac9c5a96b32321657ae5ecb74e527ddf1f18af7e311ce109f8f65f2db27a921fc9d9aef5dcc,0x6aae5b3e4ab316cf6bad589ec8cc8c79aabb79dbc7ea90518ef5335312fdd03b8447259a69a62ed39f5e0aabbc921d96a2bd64642d6b394cdd3949f76ac583,0x4217df2ebdfd56bd5af566d5d5fc0414d63aaba2d948e598e6c9a6a4beaa68a7dac6a93e7c64376affe1159f4fa5da7ecd5aee806eaeb575ab366d040414d5b,0x35458477257e17574e10be1578f8f8f8fe2d01682a98200414d6bab592d41041bbdc8cafb234866a9fd5beeceeac75373b75458467e20b3f0b926969a4bfa7,0x19456760a0ebda6168303af6cfb12cf62061ec3ebb9c16f92c422f82efce93bef34f5ab5dff0401566b9d5ac96d52d6f07232aa690d557e596df7687563c1b9e3,0x5281bb11ee221ab606591a4691bb08bec3fd9c37fbf813233b0d1322f6ad19b9688284179b6f28f59f77aa254ec7d4ca9d81a9f532d4a57b0940ee3523477,0x12348d2356618279ce711ce1306e02d1e73a54e036813bb5fb6be6eda3a8ca3346ba2646ba2645d05d06951d8339d7412db8110760c073afe282188d502ea52b,0x303ead3a0994779d0259f6f2766ef31aaf56b8309a7413b1034cbdb8fb2ee4e53b8f84cde9b56ae4dd3695af38cdedcd48d2348d2348d2348d234eede0de48d,0x3df77d120e225f7ddf4b838b40dba552a95e2f1f69bc9cd6f1f11bc3493b4e430748b3c9646f1e75bcab793f0e491bc0a0bbde4179234bd69665b5396da529bd,0x3e3e2b42e43cf724c239796a59295e3e3166c06d3ce2d39ee521c5abafd33495e48b4597b9c58b62d16a552a954a75a6768ce7dd07b9ce74a653590ee8eb6a5,0xb60b9496e4ce6f95c15c6a8e023b506b1c8d7d122c4bb1612195c1387dd7597dd74e2fcd34d379fe4e2954aa5529f96425e24a46ff1d6401e7b04846ce03f1f1,0x27f7cfddf1df1df3c7c759352d8ef7247635e841012ded82271c27a713754dd5175799335eece4b46721a2bcfad8270da3382e46a46853adbac3af8707e545df,0x54ae82652dab4137ef2794f2d64281757e6dfd6b356f9e078c2271c2742f1f1f1f1d4b405ba96d2820bcb6711ce132d084c2b083b2075f0e0fc97db09ca53,0xcb53f2d2d2d2c63bba742dd0509893ed6dca852ea53b4a26ec48bbfcbe40e3af99c539bf0264678da26928d376cd74bcb34260a0bb88900144ebb4c321f24bdb,0xdada59ecbbcddd906e9cb9152a5c49384977bbb3fbf7eecbe6372f51cb9af8b09612cd367299dc73b6c19701498a5a67fa52d2d2d2d2d2c3796969696969696,0x269154bcb6771cedb2d0833840ffb167348aaf755040fdd2d8ed6e80d542bc8946d7d555fc17fb6425dc927335cb9aebdcb97342779a2528d54642990a65dcb9,0x2f69f5c15c8ab886019f98b2f7b8b4efb8b1fdd77426aa2e254519cc17049d3627a0b2e2c512d858085d70fb87dc3ee6bbc7c7c7c643ff1f1f1f1ec579fd72d,0x13eac7a1ab6babe2c258559511944845f16118174a897477399c175512a0285c5745ba7ca288ca22ebe7dfba4d37c5c017aaf6bda7d2814a7e5a5eb3adf93ded,0x1475637d7b67ea6f1fa967bd4b2bf467a9267e85c288455c71f595134a2423bd70575118060362303abe85e71e75ace24423540d54544d083d4556f94511945a7,0x4fbd7af5ebc69bc161bdbd526f59c6a94be36f549bdb0db4fb5f298c3ebe0c3f3c0c3edea937badb5f19adc75a6034a37422e751c453c7fe3fe5c987df79b7fa,0x1f2f23d6ad816a9a8a62581a514beb01fe5e57ab82ba88c033f3797c5de9e1778cb20d54460180bc67b15c79a60b16849ceab15ba6e9babd094eb025b09ad415e,0x13eac7d58fab6b85c0172e796f6ed02b2a2300c05da01f6f6f7eb82ba88c030176a3f7cfb7b717551471351351f15ba6e9babfe52c3cf6f40f1f7cfbe2e00bd5,0x8b802f55ed7b5a0565450381a02e847bdaf69f5c15c8ab8a60180bb532a789b47bdaf68baaf17510ee22ef8d06234984c5a1373acc5f4165cd8be53ce21945a7,0x2e3efc7c456e9ba6eafc25bac7ab0511748781e3ef9f7d9f40bd5f2f23d735eab98cdecc6bd5a514c6f57d6b9bd36a67e55b7b9f5f910986cf2d805578fbc09,0x2cfa05d30d2b5a5288ef5f5ae6f4da99f90482413e50de9bce1d15a610b802f56dedcf05640b9f6f6f7eb82baf3eb9e60180baf932dbe7dbdb9faaf3f53d1ca2,0x2a574133e4c137d30883ba7a9e531e56b9f6b3626ff3e9ade81ee71af393734b44d7b5f49799743bba076345ba954dd68be40f3af8577d6bd4f5bf54ffa310fa,0xec68968da17c27dbbba2e0c905b158627e5832419367e3bb1ee3717745040fe3e3e130a7063a33f8d1d14ffbbbae3540ad0ad22e097a5de7dda61787a0de4fa3,0xa1a016d1ddb19bb71767e9dc73ab8bad410bf8f8f8d8b8fb6ee505bb8f86c45c6ae50336ae286e7c7c7c7c7c7c7c7c02750e7f5822d3400d092e5868f84c6c47,0x38e2eff05de825f5c73eb5aad235f3fcf5c62f48133f6dd04c1132f7d3f03bca7b79f4f70fd503bf4adf8f8f8f8f8f8f8f8d4ecdeb410fe31cd2d1b6a831b4a5,0x2b096a59e8ba22743ed740a05028141b85028140a1c27774eddbb43add4c56ed0e32f8f4cf9ca5c28147a3681ae885d0d3ba7555ddf5b7563d719c430])) (by decide +kernel)))
  have e8:477 = n49d8.length:=by decide +kernel
  have f9:=S n49cfg (nx:=n49x8) q8 e8 rfl
  have q9:L n49T 9 n49d9:=(f9 n49d9 (GX 2595 n49m (Y n49a 805 4096 [0x133f7e8cf4676fd27aba51a3ba552a954aa552a954af4771a4302673342664ac09accd0d994b04b4b19eb96ae027eb9a5333e660270ce999cb37a477a4637e8c0,0x4cbd997301a4b019e39632d72c68ce5a954aa5528cd599a33336690c0674cce5999332b6654cd2d9a2b3386624c49a039633774aa552ab1be99b3f4688fd4b7a,0x1ddcd9183773606d4b458d71c5ab813f1d736566bacc049a66b0cc998127d9acb3296037a3277e9191fa302954aa552a954aa5528cb1af34174a54a58cc59983,0x9aa33536bcd6dc59a8b1b1b6b77ddf77ddcd55af3576d1a7b3626d47e47e1afb8b1ab3ddf77ddeb1beb5e8d85fa8b7a35e7e8cf46b4fd6efbbeefbbeefbbeee0,0x992bb89e4ce499babb89c3976720e5bdce19fbd7b84fd73996710cd7260706ce099ae23ae232bb86b9bbeefbbeefbbaa4d1a9335166a0cd9180d81b5bbaa516,0x9cbb3906706ce09989312714fdce05d2a954aeeae1c03b8726ee1bfbb871eee7bdc389770df99bebb8734ce15dc4da74a38e74aa552a954aa5774ff713619c6b,0x34aa552a954aa552a946eecdd99a7b3966718ce2dd2bbaeebdcded9bd3f7395670efdcde59bc3f73986722fde954aa552a954a37c6656cca99cdb3946708e89,0xd64ed9d64ea1d64ecdd65389c4e271389c4e273773b96770f773c26780fdfdeb9b5bae76afdfdd20d9d8336d66d8d2859d9337566e6e9c1b8b36f68ceceb5d38,0x7dcefd9da3f73a37ee778fdd389c4e270e9d99633be6762ce999bbb3766776cebd9d7354543b77ee758d389c4e2a564eadd64ef5d64ea99d4bac9e0b3ba759f7,0x4d2cba1e53426e086e54953e974e9f4f375dba2e84fd3e944c6ec8d4fa3431b954e271389c4e271389c35266a2cd419e133c06772cee1a715153dce959d23,0x7e913f4fa51b1bbb5935d2a02d1a5d3eec329a3a36d1e8b6b9c86f2d2d2d2d5f85f48eee996b74f39ba6f2cde1ba79adabb3dce4798cbe18f2d98f4199a31e7b,0x2379696ae74997b32e654f8d9f132a6f4ca9f0300dba65a5b823db75f20e63d9663eb663d7663ea66965d3555cf55a1325cbe0a9f2a4f92a7ca99f4af74fa6bb,0x27b0f547e0f547acf547cef547dae0781e07e0abcb4b4b1f43ae7deeb9efbae7cceb9eebd5573f567bcebac23a466a6cfb19f4b865151e59a7e5a5a5a9f9696,0x26b87fcee235bb86d60781e0781e0781e0781ce959aa33f467dce0781e0781cf51998b33067e6cf959f233d366f6cfc59f0b3dc703c0f03f05aa3da7aa3f27aa,0xa02b695a808f89e27892b7100ddc40b771ab8812dab8a1b8804d0dce2789e2789e2789e2754a0680ecc99ea9e8d029a00bd66080ada33b5f5aee9ae27103595,0x5d4d9683ed005ba676bbb5dd36a772123d59c1ffbd846d6830cdaf13c4f13c4f12dcd1d3369031b4773d3656e255021dc5ab8bad1df53327aa033a2503595,0x9541c6836ca9be32a832cee82ee0781e07d8d520b3d5210bd520abd52103d55c50ea9051a09bd508debaa81e0781e0781e0781f54e20e341b6908d0699b6b,0x31128d8c6b53d98d6a3531ad4db7ce0c361a657474b82b73881e0781e0781e0781e073a766aad089a0f33b9ea376e2ea0ebb8bb7176e2773356668cccda123,0xb4948d0f1a39aaca233acc449d4390866de1d463d667aae4219331e53321ab31965051a09b90862d0c1a01337e66fad0d9a1a342f70ac642e68ea72b12af4982,0x98b12c4b12c505599b34436876da37f6880da85637166c4a233271624b12c4b12c4b12c4b169199a1d33276d27bb442686edab5b0d6aba1f33348c2d0e59ff3,0x3e9189fa3717f9371fa4377f8dfabfeaffa5d181fa3ff7f9295fa477eaca28bf4589625896258ea68ea99d4b69115a1fb69e1d463d867aecc888d0f599a3220b,0x91a4691a4691a756cf9139bc3a8c7b4cf659f226b31e5b32283311a4691a46a0b33e44c6806ce01a27b44b70ac6acd8945174e5624c4691a4691a4691a46fe97,0x98f31991699905d99bb45b68acd0119c0b45968aae158c4e117df165179d3921730567ca650de144a6f09b937850e1be524624800c9216b2348d2348d2348d,0x6bb55d1d599aa51c1b38268aae6130982a6a912dea91edea9ad523c3683faa4747aa42f7aa4727aa4734ce12a1a38b334758cd59a2eb45867b8cf6d99171a2bb,0xb41f48168f4da984c261304196670d1f5a3834056d1c1b3826904d201a3cb545447661f984c26130984c260d215b42a6652da4f868f8d1bdb5c4a02b683e1f,0x2876f5491cf552daa48a7aa4316860f54930d221ea91c858d9c255b4876ce26130984c260a8a8d1d7b3ae6d23fb4776d4c151503e7c2cf8187d1f9a39b0f9e6b,0x51c1aa2a2463964e271389c4e271389c81d071a0db40f681ccdd59ba34eb691ed1bda37396965454ae916e5a5a94674cce5a2b34e27138a9aa44c7aa4927aa,0x29c4e271389c4e270ec59abb495691ad38a8a92c7cacf919f1b3e272c92ed251a44b963ce72c922e59389c4e271071a0db33a6672d265a4b3493680cce11a483,0x13bb60ffdba69acd31a7cb752a9a54b3fe6e9d0b3a069dcdd4a7694ccdad776beb2e5ea11b74cedba930d221ba734ce15a7eb751c9a1d4dc59b13624cb34e49c,0x65a5a58c8aeebaaeaba8399135992cd990f5992c5abd432664ac663b8ee3b8ee3b8ee3b8ee3b366b4d2b9a56b74ce98f9dba6752b199d33a63b8ee3b8ee3b8ee,0x148a6e9c4b751d19ae9eca714e29c538d755d5755d5755d5755d1da335b696ad2c1c1e0f07340f2d2d2d2d2c6aeabaaeaba41d6678d2d1a44b408670ed2c9a39b,0x34fa5ebfa52d2d2d2c3796969696ba7389a03d5231ea714f547672c38be8be8be8be8832c23b666bcd2f1a5db8861384e138499f97fa5d933f6b53e74ba67edd,0xcb22c3ddf77ddc9faca273aca63baca1fb6ab2998d309b486edaa709bed30599a96aca5dbaca19baca56bacac23b766bed301a5fb86553e69ce9f4be74f9d13,0x1964c96960e59a964c66d576a5a5aba62b335bbeefbbeee83ccd05a64348d6d1c6338b6988d1ddb4802da39f673cce759ce34ff69fcd3a9a61b46f6d13e4fa5fb,0x99179a709c58944674e1119f166c49b77ddf77ddf7727c9f68ee59dc33606d266b4cb6994f77ddf77ddf77ddf776938772cee1eee6c0daddc9f27e58fb99f4b,0x14cc6984d9cb518fc19f533272b4b17869e93361a9c6e5cf3d9938999389c4e2710819a234e4691cd045a083471b734ee69c2d219a42b409671ed381a3c3856,0x4daa773d69c2203aca703ac87d0d650d9a1a3d53f5eb594e271389c4e271389c4e271389c37166e0cd9d9b334fa69ced379a6eb4e271389c3c16774cd85a733,0x1743eea5930fd774ced774c843ee87d389c4e271398e34b668ad401ec248340d7c4ba81add3976720d209a4034796ad45969c4e270ad6513dd653b1d65121a23b,0xa783785125dd2ca5d105993899ae9435684c9c4e271389c4e271389c4e270a9b6b2a6d2cda1a7db2a9d2d3a1a71389c4e1ddb36269dad3119cbba51c833b9f8b,0x6c49bb945846d4ebe277be723bc66c6d3c5a63397fa52d2d2d2cba4b4b4b4b5c6e27774d19ba922d049dd2549f6e3986722caa40b47a65f1169d7c7ca8a0de1,0x9815c12c96ce5cfc99f5b5e966cc7a0cc9e0cc589625896284cd095a3809f2c0938d26da10b5e924d02d9c9b4ec68f6e158c8becb198f228ba708a2eb3624c14,0x7d2293f46027cb01b7d4437e9391fa0a21f4608f458962589625896258a3289c16258962589e233c3664ec09f4c09a0d33d9deb5e98ede1d463f867eeeb9fb3,0x9df35e990cee7f4cfe5d774c0ae027d2dd98a9f9b2abd2d1850a850a850ee848e072a848ca9a43f4932d259a49b2a736ce51a8032a8facee8b6cee3b8eed8,0xba8fccbe22e3af907f48a6ee9f463e5e6444664e566ba4c4263b8ee3b8ee3b8ee3b9194690e9403b8ee3b8ee3c8678ecf199e2b326604fb604d469a6d349a68b,0x1f46f49f4fd1b7d4457e9399faf7f4978fd19e92b9fa865232a5f9c8f25ae89aaeb9dfb5e992ee981ee996969696fa477427774809f42692c0ea4bb4946e9cab,0x412c970fdfdcfd19f635e96afdcf45fba78bf7ddf77ddf774296850cc95813ed81279a4eb4226bd255a06339669dad1fdb74dd2603f745d7bbeefbbd63d22a3,0x1ddf77ddf77ddf77ddd1946c8f77ac6efbbeefbb9e134e1e033c26780cd9181335a65b4ca7bbaa5ee7facff1d73fb66057])) (by decide +kernel))
  have e9:27 = n49d9.length:=by decide +kernel
  have f10:=S n49cfg (nx:=n49x9) q9 e9 rfl
  have q10:L n49T 10 n49d10:=(f10 n49d10 (U 1024 51 [0x303c0c30caf2a0c33ecd430ca430cec304110441104cb725cf733cb327ceb32c0f03cdc30cc50441104c0c00cc000cf000cbc00ce4000c000cd800cb800cd000,0x10441104411044110441328c9b3fce104]) (by decide +kernel))
  exact AE n49B q10 (by decide +kernel)
def U0:=0xfa3b88aaf0330022
theorem B0:baseOK U0 n49R [(0,0,1),(1,1,3),(2,24,28),(3,1,9),(4,0,16),(5,3,35)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0:LowN true n49R U0 11 :=
  Br (show Ag true n49R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],false) from mkMap (m:=0xca8753) n49B n49L (by decide +kernel))

def raw:Nat:=18031155800863604770
def wit:Circuit:=⟨[⟨.and,[4,2]⟩,⟨.or,[4,1]⟩,⟨.and,[5,0]⟩,⟨.not,[6]⟩,⟨.and,[9,7]⟩,⟨.or,[7,0]⟩,⟨.and,[10,8]⟩,⟨.or,[3,1]⟩,⟨.and,[6,3]⟩,⟨.not,[13]⟩,⟨.or,[15,14]⟩,⟨.and,[16,11]⟩,⟨.or,[17,12]⟩],18⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,CK legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):13 ≤ t:=by
  by_contra! hlt
  exact BF (T:=raw) (Tp:=U0) (V:=13) (p0:=1) (p1:=3) (p2:=35) (p3:=55)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_130306__k13

theorem PEqualNP.Outside.V_meta_130306__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18031155800863604770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18031155800863604770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130306__k13.upper, PEqualNP.Outside.V_meta_130306__k13.lower⟩
