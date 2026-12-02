import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127851__k14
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
theorem Cr {u d} (h:allowed u d):allowed u (flipOp d) ∧ flipOp (flipOp d) = d:=by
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
private lemma BY {u target k S} (h:Live u target k S):∀ a ∈ S,proper a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma Cv {u target k S} (h:Live u target k S):S.card ≤ k + 1:=by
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
theorem Cx (a:Sig):nrm false a = a:=rfl
theorem nrm_bit (a:Sig):bit 0 (nrm true a) = false:=by
  cases h:bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a:Sig} (h:bit 0 a = false):nrm u a = a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a:Sig):neg (neg a) = a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a:Sig):nrm true (neg a) = nrm true a:=by
  cases h:bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem Ci {a:Sig} (h:proper (neg a)):proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem Cj {u} {a:Sig} (h:proper (nrm u a)):proper a:=by
  unfold nrm at h
  split at h
  · exact Ci h
  · exact h
def prime (d:Bool) (a b:Sig):=if d then a ||| b else a &&& b
theorem Aw (i) (d:Bool) (a b:Sig):bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem Cy (d:Bool) (a b:Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [nrm,Aw,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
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
private lemma BH {w:List Sig} {a:Sig} (h:AK w a) :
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
  rcases BH ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases BH hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem Ba (a:Sig):nrm true a ≠ one:=by
  intro h
  have:=nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem CN {u w a b} (d:Bool) (ha:Repr u w a) (hb:Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)):=by
  cases u
  · have e:prime d a b = bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold Repr
    simp only [Cx] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=Cy d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨Ba a,Ba b⟩)
theorem As {u w} {v:Sig} (h:v = zero ∨ v = one):Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=Cj hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w:List Sig) (i:Nat):Repr u (w.map (nrm u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact As (Or.inl rfl)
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
      cases d <;> [simp only [ite_false,Bool.false_eq_true,Aw,bit_one,Bool.and_true]; simp only [ite_true,Aw,bit_zero,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (As (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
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
          exact CN d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact As (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l=>exact repr_neg (get_rep w i)
private lemma CO {u target} {w:List Sig} {z:Sig} {k S c} (h:Live u target k S)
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
    · have hp:=BY h z hm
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
    obtain ⟨l,T,hl,hu,hT⟩:=CO ht rep' hs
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
      rw [Aw]; exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [Aw]; exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l=>exact bit_neg _ _
private lemma CE (gs:List Gate) (i) (w:List Sig)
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
theorem BD {R} (a:Wire R) (xs):mass (a :: xs) = cost a + mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem CK {R} (a:Wire R) (xs) (k:Bool):mass xs ≤ mass (kept k a xs):=by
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
theorem Bo {R} {a b:Wire R} (op) (h:Constant a) (g:Constant b):Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem Br {R u} (op) {a b:Wire R} {bank}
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
theorem Ca {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
    (ha:AB u bank a) (hb:AB u bank b) :
    ∃ q next,Reach u roots q next ∧ AB u next (combine op a b) ∧
      (∀ v,AB u bank v → AB u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
  classical
  by_cases c:Constant a ∨ Constant b
  · refine ⟨p,bank,hp,Br op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:Constant a <;> by_cases cb:Constant b
    · simp only [cost,ca,cb,Bo op ca cb,ite_true]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca:¬Constant a:=fun h=>c (Or.inl h)
    have cb:¬Constant b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>AM _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem Bq {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:AB u bank a) (hb:AB u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ AB u bank x ∧ AB u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases AI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,AT hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,AT hu ha,hb,cost_inv a,rfl⟩
theorem CT {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:AB u bank a) (hb:AB u bank b) :
    ∃ q next,Reach u roots q next ∧ AB u next (comb d a b) ∧
      (∀ v,AB u bank v → AB u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=Bq hd ha hb
  rw [e,← cx,← cy]
  exact Ca roots op hp hx hy
theorem mem_kept {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ kept k a xs):x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem BX {R u} {goal:Wire R} (nc:¬Constant goal) {s ws}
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
    obtain ⟨r,T,hT,hz,inc,le⟩:=CT roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=CK a (kept kb b rest) ka
    have hlen' := CK b rest kb
    rw [BD] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [BD,BD]
    omega
def observe (a:Sig):Wire Row:=fun r=>bit r a
def table (f:Wire Row):Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem AU (f:Wire Row) (r:Row):bit r (table f) = f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem At (v:Sig):table (observe v) = v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact AU (observe v) ⟨j,hj⟩
theorem Bx (f:Wire Row):observe (table f) = f:=by funext r; exact AU f r
theorem obs_neg (a:Sig):observe (neg a) = inv (observe a):=by funext r; exact bit_neg _ _
theorem obs_bin (d:Nat) (a b:Sig):observe (bin d a b) = comb d (observe a) (observe b):=by
  funext r; simp only [observe,bit_bin,comb]; split_ifs <;> rfl
theorem map_kept {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (kept d a l).map f = kept d (f a) (l.map f):=by cases d <;> rfl
theorem kept_nd {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l) : (kept k a l).Nodup:=by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem kept_fin (k:Bool) (a:Sig) (l:List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k; rfl; exact List.toFinset_cons ..
private lemma An (a b:Sig) (U:Finset Sig) :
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
      exact An a b U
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
theorem DA (f:Wire Row):table (inv f) = neg (table f):=by
  rw [← At (neg (table f)),obs_neg,Bx]
theorem CX (d:Bool) (f g:Wire Row):table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [AU,Aw,AU,AU]; cases d <;> rfl
theorem Aq {u} {bank:List (Wire Row)} {a} (h:AB u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply As
    cases b
    · exact Or.inl (bit_ext fun i=>(AU _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(AU _ i).trans (bit_one i).symm)
  · have:=DA a
    refine Or.inl ?_
    rw [← nrm_neg,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem Bk {u} {roots:List (Wire Row)} {p bank}
    (h:Reach u roots p bank) {T k S} (run:Live u T k S)
    (sub:∀ a ∈ S,a ∈ (bank.map table).map (nrm u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (roots.map table).map (nrm u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,CX] at sub
    have rep:=CN d (Aq ha) (Aq hb)
    obtain ⟨k',S',hk,run',sub'⟩:=CO (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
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
theorem Ck {u} {roots:List Sig} {p bank T} (hp:proper T) (nT:AN T = true) (nR:roots.all AN = true)
    (h:Reach u (roots.map observe) p bank) (hit:AB u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots:=by
  have hm:=Aq hit
  rw [At] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [AN,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=Bk h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots:=by simp only [List.map_map,Function.comp_def,At,List.map_id']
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
theorem BQ {u T k S} (h:Live u T k S) (roots:List Sig) (a:Sig)
    (sub:∀ v ∈ S,v ∈ roots) (r s:Row) (diff:bit r T ≠ bit s T)
    (isolated:∀ v ∈ roots,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=AV h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem BE {u T k S} (h:Live u T k S) (none:u = false) {r s:Row}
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
def Be (T:Sig) (roots:List Sig) (a:Sig):Prop :=
  ∃ r s:Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem BN {u roots T L} (hp:proper T) (nT:AN T = true) (nR:roots.all AN = true)
    (essential:∀ a ∈ roots,Be T roots a)
    (noRun:AG u T L roots.toFinset):Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=Ck hp nT nR h ha
  have he:roots.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact BQ run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem Am {v:Sig} (hv:proper v):¬Constant (observe v):=by
  rintro ⟨b,h⟩
  have hr:Repr false [] v:=by
    apply As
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
theorem Ay (w p:Nat):tbMask w (Nat.pow 2 p) = w.testBit p:=by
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
  (∀ a ∈ rootsW R,Be (W T) (rootsW R) a) ∧ proper (W T)
theorem Av {T R E} (h:baseOK T R E = true):BaseP T R:=by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess:∀ a ∈ rootsW R,Be (W T) (rootsW R) a:=by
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
  have b:=Av hB
  exact BN b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb:∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws:List Sig) (a b:Sig) (d:Nat) (ka kb:Bool):List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem CI {l:List Sig} (h:l.Nodup) (a:Sig) : (l.erase a).toFinset = l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem Cq {u} {T:Sig} {cap:Nat} {ws:List Sig} (hn:ws.Nodup) (out:T ∉ ws)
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
    have hz:=BY tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let rest:=(ws.erase a).erase b
    have er:rest.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show rest = (ws.erase a).erase b by rfl,CI (hn.erase _) b,CI hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j; simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U:=by
      rw [kept_fin,kept_fin,er,he,her]
      exact An a b U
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
    have sc:=Cv tail
    have len : (childTwo ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def kidW (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Sig:=W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def kidRaw (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem Bt (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset:=by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem Cd (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem Ce {rest:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem Cu {rest:List Nat} {a b z:Nat} {ka kb:Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length:=by
    rw [Bt,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,Cd]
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
theorem Cn {l:List Nat} (h:asc l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,AG u (W T) k (s.map W).toFinset
theorem CZ (u T k):LevelN u T k []:=fun _ h=>by cases h
theorem Bn {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1 ++ D2):=by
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
def AC {R S:Type} (rows:S → R) (a:Wire R):Wire S:=fun r=>a (rows r)
theorem By {R S:Type} (rows:S → R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (AC rows) = kept k (AC rows a) (ws.map (AC rows)):=by cases k <;> rfl
theorem BI {R S:Type} (rows:S → R) (d) (a b:Wire R) :
    AC rows (comb d a b) = comb d (AC rows a) (AC rows b):=by unfold comb; split_ifs <;> rfl
theorem CG {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
    Run u (AC rows goal) s (ws.map (AC rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,By,BI] at ih ⊢; exact Run.two op hd ka kb ih
theorem BW {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
    (nc:¬Constant (AC rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (AC rows)))
    (hl:∀ q bs,Reach u roots q bs → AB u bs (AC rows goal) → L ≤ q) :
    L + mass (ws.map (AC rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=BX nc (CG rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def Au (u:Bool) (R:List Nat) (T:Nat) (s:SliceD):Prop :=
  (∃ (f:Row → Row) (roots:List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,AB u (roots.map observe) (AC f (observe a))) ∧
    ¬Constant (AC f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → AB u bank (AC f (observe (W T))) → s.2.1 ≤ p) ∧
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
abbrev RF (f:Row → Row) (v:Nat):Wire Row:=AC f (observe (W v))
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
  have hn:RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,BI]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=Bq (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>AM _ (hP v hv),?_,fun v hv=>AM _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f:Row → Row} {bank P} (hP:PS u f bank P) (i:Nat):AB u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem Cw {u} {f:Row → Row} {roots} (cs:List (Nat × Nat × Nat)) {bank p P} (hr:Reach u roots p bank)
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
theorem BL {u} {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) {bank P} (hP:PS u f bank P) :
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
        obtain ⟨ih1,ih2⟩:=BL dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add]; exact ih2
    · simp only [hc,Bool.cond_true] at h
      obtain ⟨ih1,ih2⟩:=BL dom hP vs (Nat.add acc 1) s0 h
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
  | cons v l ih=>rw [List.map_cons,BD]; exact Nat.add_le_add (cn_ok dom v) ih
theorem CJ {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l):=by
  cases ka
  · simp only [keepC,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f:Row → Row) (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidW rest a b z ka kb).map observe).map (AC f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u:Bool) (_R:List Nat) (T:Nat) (c:CutV):Prop :=
  ∃ (f:Row → Row) (roots:List Sig) (bank:List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (AC f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → AB u bank (AC f (observe (W T))) → c.2.1 ≤ p
theorem Cp {u R T c k rest a b o ka kb} (hc:CutP u R T c) (ho:opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h:cutEval u k rest a b (nb o a b) ka kb c = true) :
    AG u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold cutEval at h
  cases hr0:cutRest u c.1 c.2.2.2 rest 0 with
  | none=>rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1,hs0⟩:=BL dom hP rest 0 s0 hr0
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
    have supp:supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (AC f)):=by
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
    have bound:=BW f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map,BD] at bound
    have m1:=CJ dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=CJ dom kb b (rest.map (RF f))
    have m3:=sumc_ok dom rest
    have m4:=cn_ok dom (nb o a b)
    omega
def mkCut (u:Bool) (Z:List SliceD) (c:Nat × List (Nat × Nat × Nat)):CutV :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(mkPool u (initPool s.1 s.2.2.1) c.2).map (cutNorm u s.1))
theorem CD {u d} {f:Row → Row} {bank P} (dom:∀ r,bit (f r) (W d) = true)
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
  obtain ⟨bank,b1,b2⟩:=Cw q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using CD dom b2,lo⟩
def rename (f:Row → Row) (a:Sig):=table fun r=>bit (f r) a
theorem AP (f:Row → Row) (a:Sig) (r:Row):bit r (rename f a) = bit (f r) a:=AU _ _
theorem Cl (f:Row → Row) (d:Nat) (a b:Sig):rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [AP,bit_bin]
theorem Cm (f:Row → Row) (onto:Function.Surjective f):Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [AP,AP,hr] at he
  exact he
theorem BR (f:Row → Row):rename f zero = zero ∧ rename f one = one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (AP f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (AP f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem CU {u T k S} (h:Live u T k S) (f:Row → Row) (onto:Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=Cm f onto
  obtain ⟨fz,fo⟩:=BR f
  have pp (v) (p:proper v):proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,Cl] at fresh ih ⊢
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
def CR (i:Nat) (r:Row):Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem BS:∀ (i:Fin 5) (r:Row),CR i.val r ∧ sig i.val (sig i.val r) = r:=by
  unfold CR; decide +kernel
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
  rcases (BS ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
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
theorem CM:∀ (l:List Nat) (_hl:∀ i ∈ l,i < 5) {a b:Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (swapN i a) = W (swapN i b):=CM l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [AP,AP,(BS ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem Ch {u T k} (l:List Nat) (hT:symOK T l = true) (s:List Nat)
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
      have onto:Function.Surjective (sig i):=fun r=>⟨sig i r,(BS ⟨i,hi⟩ r).2⟩
      have r2:=CU run (sig i) onto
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
theorem Az (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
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
theorem Bf (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=Az (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem Ax {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem AX (a b i:Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=Bf b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem Bc {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem CA {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem Bd {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← CA hv]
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
theorem BO (N:Nat):∀ (m x:Nat),x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [mkRep,Nat.zero_mul,Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=BO N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * mkRep N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (mkRep N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem BP (N:Nat):∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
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
      exact BP N m x hx i' j (by omega) hj
def packU (Ab Ac:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then Ab else 0) (Nat.mul (packU Ab Ac w ms) Ac)
theorem packU_lt (N w:Nat):∀ P:List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,packU,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=packU_lt N w ps
    simp only [List.map_cons,packU,List.length_cons,Nat.succ_mul,Ay]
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
    simp only [List.map_cons,packU,tb_lor,Ay]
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
theorem BG (w:Nat):∀ Q:List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=BG w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,Ay]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem Bb (w:Nat):∀ (Q:List Nat) j (hj:j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,packVraw,tb_lor,Ay]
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
      exact Bb w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj)
theorem Bh {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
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
  · obtain ⟨v,hv,hvp,hvq⟩:=BE run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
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
def BB:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (BB fuel mid (xs.take mid)) (BB fuel (Nat.sub n mid) (xs.drop mid))
def toC16 (l:List α):Index α:=BB 16 l.length l
def get16:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>nth xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then get16 l i else get16 r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem Bs {tree:Index α} {i:Nat} {x:α} (h:get16 tree i = some x) :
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
theorem Bj (xs:List α) (fuel n:Nat):Index.flatten (BB fuel n xs) = xs:=by
  induction fuel generalizing xs n with
  | zero=>rfl
  | succ fuel ih =>
    simp only [BB]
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
theorem CS {ct:Index CutV} {i:Nat} {c:CutV} (h:c ∈ cutTail ct i) :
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
theorem Co {u R T k rest a b o ka kb} {cs:List CutV}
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
      · exact Cp (hct c (List.mem_cons_self ..)) ho hn h
      · exact ih (fun x hx=>hct x (List.mem_cons_of_mem _ hx)) h
def goodIx:Index α → Bool
  | .nil=>true
  | .node (.inl _) _ _=>true
  | .node (.inr mid) l r=>Nat.beq (Index.flatten l).length mid && goodIx l && goodIx r
theorem nth_get (l:List α) (i:Nat):nth l i = l[i]? := by
  induction l generalizing i with
  | nil=>rfl
  | cons x xs ih=>cases i <;> simp [nth,ih]
theorem Cb {t:Index α} (h:goodIx t = true) (i:Nat) :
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
theorem Cg (z:Index SliceD) (hz:goodIx z = true) (c:Nat × List (Nat × Nat × Nat)) :
    mkCutIx z c = mkCut true z.flatten c:=by
  unfold mkCutIx mkCut
  rw [Cb hz,List.getD_eq_getElem?_getD]
def cutIx (z:Index SliceD):Index (Nat × List (Nat × Nat × Nat)) → Index CutV
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (mkCutIx z))
  | .node (.inr k) l r=>Index.branch k (cutIx z l) (cutIx z r)
theorem AD (z b) (hz:goodIx z = true) :
    (cutIx z b).flatten = b.flatten.map (mkCut true z.flatten):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs =>
      simp only [cutIx,Index.leaf,Index.flatten]
      exact congrArg (fun f=>xs.map f) (funext (Cg z hz))
    | inr k=>simp only [cutIx,Index.branch,Index.flatten,hl,hr,List.map_append]
def hintOK (u:Bool) (k n0 n1 nl:Nat) (cuts:Index CutV) (_kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (rest:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then cutAny u k rest a b z ka kb 16 (cutTail cuts i)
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
def chkBr (u:Bool) (Aa k rlen n0 n1 nl:Nat) (cuts:Index CutV) (Al:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (Ae Af:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  bif Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m Aa) then some hs
  else match hs with
    | h :: hs' => bif hintOK u k n0 n1 nl cuts Al perms nx (Ae ++ Af) a b z ka kb h then some hs' else none
    | []=>none
def AL (u:Bool) (Aa k rlen n0 n1 nl:Nat) (cuts:Index CutV) (Al:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z Aj Ak Ai kz:Nat) (Ae Af hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor Ai kz
  match chkBr u Aa k rlen n0 n1 nl cuts Al perms nx Ae Af a b z true true (Nat.lor m0 (Nat.lor Aj Ak)) hs with
  | none=>none
  | some hs1 =>
  match chkBr u Aa k rlen n0 n1 nl cuts Al perms nx Ae Af a b z true false (Nat.lor m0 Aj) hs1 with
  | none=>none
  | some hs2 =>
  match chkBr u Aa k rlen n0 n1 nl cuts Al perms nx Ae Af a b z false true (Nat.lor m0 Ak) hs2 with
  | none=>none
  | some hs3 =>
  chkBr u Aa k rlen n0 n1 nl cuts Al perms nx Ae Af a b z false false m0 hs3
def pairKill (u:Bool) (Aa k rlen n0 n1 nl:Nat) (cuts:Index CutV) (Al:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va Aj b ub vb Ak Ai:Nat) (Ae Af hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (bif Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else AL true Aa k rlen n0 n1 nl cuts Al perms nx a b z0 Aj Ak Ai (Nat.xor (Nat.land ua ub) (Nat.land va vb)) Ae Af hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (bif Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else AL true Aa k rlen n0 n1 nl cuts Al perms nx a b z1 Aj Ak Ai (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) Ae Af hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (bif Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else AL true Aa k rlen n0 n1 nl cuts Al perms nx a b z2 Aj Ak Ai (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) Ae Af hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    bif Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else AL true Aa k rlen n0 n1 nl cuts Al perms nx a b z3 Aj Ak Ai (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) Ae Af hs3
  else
    let z0:=Nat.land a b
    match (bif Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else AL false Aa k rlen n0 n1 nl cuts Al perms nx a b z0 Aj Ak Ai (Nat.land (Nat.land ua ub) (Nat.lor va vb)) Ae Af hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    bif Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else AL false Aa k rlen n0 n1 nl cuts Al perms nx a b z1 Aj Ak Ai (Nat.land (Nat.lor ua ub) (Nat.land va vb)) Ae Af hs1
def goBK (u:Bool) (Aa k rlen n0 n1 nl:Nat) (cuts:Index CutV) (Al:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va Aj:Nat) (Ae:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,Ak) :: bs,_ :: Af,_ :: sfs,Ao,hs =>
    let Ah:=match sfs with | x :: _=>x | []=>0
    let Ai:=Nat.lor Ao Ah
    match pairKill u Aa k rlen n0 n1 nl cuts Al perms nx s a ua va Aj b ub vb Ak Ai Ae Af hs with
    | none=>none
    | some hs' => goBK u Aa k rlen n0 n1 nl cuts Al perms nx s a ua va Aj (b :: Ae) bs Af sfs (Nat.lor Ao Ak) hs'
  | _,_,_,_,hs=>some hs
def goAK (u:Bool) (Aa k rlen n0 n1 nl:Nat) (cuts:Index CutV) (Al:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (Ae:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,Aj) :: as,_ :: Ag,_ :: sfs,Ao,hs =>
    match goBK u Aa k rlen n0 n1 nl cuts Al perms nx s a ua va Aj Ae as Ag sfs Ao hs with
    | none=>none
    | some hs' => goAK u Aa k rlen n0 n1 nl cuts Al perms nx s (a :: Ae) as Ag sfs (Nat.lor Ao Aj) hs'
  | _,_,_,_,hs=>some hs
def mkWI (u:Bool) (Ab Ac Ad Aa:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=packU Ab Ac w PM
  let vw:=Nat.mul (packVraw w QM) Ad
  let vw' := bif u then vw else Nat.sub Aa vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u:Bool) (T:Nat) (k n0 n1 nl Ab Ac Ad Aa:Nat) (PM QM:List Nat)
    (cuts:Index CutV) (Al:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  bif !(asc s && !(mem1 T s)) then none
  else
    let Ap:=s.map (mkWI u Ab Ac Ad Aa PM QM)
    goAK u Aa k (s.length - 2) n0 n1 nl cuts Al perms nx s [] Ap s (suffOr Ap) 0 hs
def BA (u:Bool) (T k n0 n1 nl Ab Ac Ad Aa:Nat) (PM QM:List Nat)
    (cuts:Index CutV) (Al:Index KwM) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl Ab Ac Ad Aa PM QM cuts Al perms nx s hs with
    | none=>false
    | some hs' => BA u T k n0 n1 nl Ab Ac Ad Aa PM QM cuts Al perms nx ss hs'
abbrev TabsP (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def Bz (T:Nat) (t:Tabs):Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p=>Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc:∀ c ∈ t.cuts,CutP u R T c) (h:Bz T t = true):TabsP u R T t:=by
  simp only [Bz,tbF_eq,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem Cc {u R T t k next o rest a b ja jb i} {ct:Index CutV} {nx:Index (List Nat)} (ht:TabsP u R T t)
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
        rw [← Bt]
        apply Ch l hsym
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
              exact hd.1 ⟨y,hy,CM l hlt5 he⟩
          exact hgen _ (Cu nk)
        have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le hsub hcard]
        exact hn s (hnx ▸ Bs hn1)
  · rw [h1,Bool.cond_true] at hi
    exact Co (fun c h=>ht.1 c (hct ▸ CS h)) ho4 nk _ hi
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
theorem Bu (u:Bool) (P Q:List Nat):KMaskCov u P Q 0 [] :=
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
  have hvw:vw < 2 ^ (M * N):=BO N M (packVraw w (Q.map (Nat.pow 2))) (BG w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw':vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall]; exact Bc
    · simp only [vw',hu,Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=packU_tb N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [BP N M (packVraw w (Q.map (Nat.pow 2))) (BG w Q) i j hi hj,Bb w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv':vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,Bd hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte]; exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,tb_land,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,tb_xor,etu,etv']
    simp only [↓reduceIte]
theorem CQ (u:Bool) (P Q:List Nat):∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_=>Bu u P Q
  | x :: xs,hxs=>by
    have ih:=CQ u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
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
theorem Bv {u:Bool} {P Q:List Nat} {z kz:Nat}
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
    · exact Nat.and_lt_two_pow _ Bc
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [tb_land,Bd hv_lt hlt_idx,eu,ev] at hm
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
    {m:Nat} {Ae Af hs hs':List Nat} {extra:List Nat}
    (ht:TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,AG u (W T0) k (sx.map W).toFinset)
    (ho4:opOK u o = true) (nk : (kidW (Ae ++ Af) a b (nb o a b) ja jb).Nodup)
    (sub:∀ x ∈ kidRaw (Ae ++ Af) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (Ae ++ Af).length) (hfit : (Ae ++ Af).length + (bl ja + bl jb) ≤ k)
    (hmc:KMaskCov u t.mts t.xts m ((Ae ++ Af) ++ extra))
    (hefin : (((Ae ++ Af) ++ extra).map W).toFinset = (kidW (Ae ++ Af) a b (nb o a b) ja jb).toFinset)
    (hbr:chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      Ae Af a b (nb o a b) ja jb m hs = some hs') :
    AG u (W T0) k (kidW (Ae ++ Af) a b (nb o a b) ja jb).toFinset:=by
  unfold chkBr at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.cond_false] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx (Ae ++ Af) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact Cc ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact Bh ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem CB {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {Aj Ak Ai kz:Nat} {Ae Af hs hs':List Nat}
    (ht:TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,AG u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm : (a :: b :: (Ae ++ Af)).Perm s)
    (hfit : (Ae ++ Af).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:KMaskCov u t.mts t.xts Ai (Ae ++ Af))
    (hka:KMaskCov u t.mts t.xts Aj [a]) (hkb:KMaskCov u t.mts t.xts Ak [b])
    (hkz:KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk:AL u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      a b (nb o a b) Aj Ak Ai kz Ae Af hs = some hs') :
    AG u (W T0) k (kidW (Ae ++ Af) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:opOK u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (Ae ++ Af)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk : (kidW (Ae ++ Af) a b z ja jb).Nodup:=by
    have n1:=kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ kept jb (W b) ((Ae ++ Af).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [kept,ite_true,List.mem_cons,not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub:W z ∈ (a :: b :: (Ae ++ Af)).map W:=by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub:∀ x ∈ kidRaw (Ae ++ Af) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases Ce hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold AL at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (Ae ++ Af).length:=by
    have hp:=hperm.length_eq; simp only [List.length_cons] at hp; omega
  set Aa:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=next.length
  set cuts:=ct
  set Al:=toC16 (t.kws.map mkKwM)
  set m0:=Nat.lor Ai kz
  cases h1:chkBr u Aa k (s.length - 2) n0 n1 nl cuts Al t.perms nx Ae Af a b z true true (Nat.lor m0 (Nat.lor Aj Ak)) hs with
  | none=>rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2:chkBr u Aa k (s.length - 2) n0 n1 nl cuts Al t.perms nx Ae Af a b z true false (Nat.lor m0 Aj) hs1 with
    | none=>rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3:chkBr u Aa k (s.length - 2) n0 n1 nl cuts Al t.perms nx Ae Af a b z false true (Nat.lor m0 Ak) hs2 with
      | none=>rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (AJ hkR hkz) (AO (Ae ++ Af) a b z false false) hchk
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) hkb; rwa [List.append_assoc] at h) (AO (Ae ++ Af) a b z false true) h3
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) hka; rwa [List.append_assoc] at h) (AO (Ae ++ Af) a b z true false) h2
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) (AJ hka hkb); rwa [List.append_assoc] at h) (AO (Ae ++ Af) a b z true true) h1
theorem CV {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a ua va Aj b ub vb Ak Ai o:Nat} {ja jb:Bool}
    {Ae Af hs hs_out:List Nat}
    (ht:TabsP u R T t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,AG u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm : (a :: b :: (Ae ++ Af)).Perm s) (hfit : (Ae ++ Af).length + (bl ja + bl jb) ≤ k)
    (ha:WInv u t.mts t.xts (a,ua,va,Aj)) (hb:WInv u t.mts t.xts (b,ub,vb,Ak))
    (hkR:KMaskCov u t.mts t.xts Ai (Ae ++ Af))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ one)
    (hpk:pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      s a ua va Aj b ub vb Ak Ai Ae Af hs = some hs_out) :
    AG u (W T) k (kidW (Ae ++ Af) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    CB ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (AS ha) (AS hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
          a b (Nat.land a b) Aj Ak Ai (Nat.land (Nat.land ua ub) (Nat.lor va vb)) Ae Af hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=AQ hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.cond_false] at hr0
          have hkz:=Bv (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_land,tb_lor,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land,tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=AQ hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.cond_false] at hpk
          have hkz:=Bv (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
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
          a b (Nat.land a b) Aj Ak Ai (Nat.xor (Nat.land ua ub) (Nat.land va vb)) Ae Af hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (bif Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else AL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
            a b (Nat.lor a b) Aj Ak Ai (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) Ae Af hs1) with
      | none=>rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (bif Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else AL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) Aj Ak Ai (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) Ae Af hs2) with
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
            have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@Ax ua ub _ ha.1) (@Ax va vb _ ha.2.1) (fun i j hi hj=>by
              rw [AX,AX,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=AQ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.cond_false] at hpk
            have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@Ax ub ua _ hb.1) (@Ax vb va _ hb.2.1) (fun i j hi hj=>by
              rw [AX,AX,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u:Bool} {Aa k rlen n0 n1 nl:Nat} {cuts:Index CutV} {Al:Index KwM}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va Aj:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs Ae:List Nat) (Ao:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,WInv u P Q x) → KMaskCov u P Q Ao Ae →
    goBK u Aa k rlen n0 n1 nl cuts Al perms nx s a ua va Aj Ae ws wsWs (suffOr ws) Ao hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (Ai:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (Ae ++ ws.map Prod.fst) ∧
      KMaskCov u P Q Ai (pW ++ bW) ∧
      pairKill u Aa k rlen n0 n1 nl cuts Al perms nx s a ua va Aj w.1 w.2.1 w.2.2.1 w.2.2.2 Ai pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs Ae Ao hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:WInv u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl:∀ x ∈ tl,WInv u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=CQ u P Q tl htl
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
        cases hpk_eq:pairKill u Aa k rlen n0 n1 nl cuts Al perms nx s a ua va Aj hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor Ao sf) Ae tlWs hs with
        | none=>rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨Ae,tlWs,Nat.lor Ao sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP':KMaskCov u P Q (Nat.lor Ao hd.2.2.2) (hd.1 :: Ae):=by
              have hc:=AJ (AS hhd) hkP
              rwa [show Nat.lor hd.2.2.2 Ao = Nat.lor Ao hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'':goBK u Aa k rlen n0 n1 nl cuts Al perms nx s a ua va Aj (hd.1 :: Ae) tl tlWs (suffOr tl) (Nat.lor Ao hd.2.2.2) hs1 = some hs_out:=by
              rw [hst]; exact hgo
            obtain ⟨pW,bW,Ai,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: Ae) (Nat.lor Ao hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,Ai,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u:Bool} {Aa k rlen n0 n1 nl:Nat} {cuts:Index CutV} {Al:Index KwM}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs Ae:List Nat) (Ao:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,WInv u P Q x) → KMaskCov u P Q Ao Ae →
    goAK u Aa k rlen n0 n1 nl cuts Al perms nx s Ae ws wsWs (suffOr ws) Ao hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (Ai:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (Ae ++ ws.map Prod.fst) ∧
        KMaskCov u P Q Ai (pW ++ bW) ∧
        pairKill u Aa k rlen n0 n1 nl cuts Al perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 Ai pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (Ai:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (Ae ++ ws.map Prod.fst) ∧
        KMaskCov u P Q Ai (pW ++ bW) ∧
        pairKill u Aa k rlen n0 n1 nl cuts Al perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 Ai pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs Ae Ao hs hs_out hwsWs hws hkP hgo x hx y hy hxy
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
        cases hbk0:goBK u Aa k rlen n0 n1 nl cuts Al perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 Ae tl tlWs (sf :: sfs) Ao hs with
        | none=>rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk:goBK u Aa k rlen n0 n1 nl cuts Al perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 Ae tl tlWs (suffOr tl) Ao hs = some hs1:=by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,Ai,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs Ae Ao hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,Ai,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW,bW,Ai,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs Ae Ao hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,Ai,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP':KMaskCov u P Q (Nat.lor Ao hd.2.2.2) (hd.1 :: Ae):=by
              have hc:=AJ (AS hhd) hkP
              rwa [show Nat.lor hd.2.2.2 Ao = Nat.lor Ao hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo':goAK u Aa k rlen n0 n1 nl cuts Al perms nx s (hd.1 :: Ae) tl tlWs (suffOr tl) (Nat.lor Ao hd.2.2.2) hs1 = some hs_out:=by rw [hst]; exact hgo
            have res:=ih tlWs (hd.1 :: Ae) (Nat.lor Ao hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: Ae) ++ tl.map Prod.fst).Perm (Ae ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW,bW,Ai,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,Ai,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,Ai,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,Ai,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} {ct:Index CutV} {nx:Index (List Nat)} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn:∀ sx ∈ next,AG u (W T) k (sx.map W).toFinset)
    (h:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs = some hs_out) :
    AG u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=Av hB
  unfold stOK at h
  dsimp only at h
  cases hpre:asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,Bool.cond_true] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.cond_false] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=Cn ha
    have lt:=(asc_ok ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm; obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=W_inj (lt x hx) b.1 e; subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let Ap:=s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:Ap.map Prod.fst = s:=by
      rw [List.map_map]; exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo:∀ x ∈ Ap,WInv u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply Cq ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ Ap,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ Ap,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc]; exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo':goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
        s [] Ap s (suffOr Ap) 0 hs = some hs_out:=by rw [← allM_eq]; exact h
    have hpairs:=goAK_ok Ap s [] 0 hs hs_out hfst.symm hwinfo (Bu u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair:∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW Ai hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1,u1,v1,k1) → WInv u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts Ai (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 Ai pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        AG u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW Ai hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact CV ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,Ai,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,Ai,hs',hs_r,hperm,hkR,hpk⟩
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
      have hfl:=Cr hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem BM {u R T E t k next} {ct:Index CutV} {nx:Index (List Nat)} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn:∀ sx ∈ next,AG u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    BA u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold BA at hl
    cases h1:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs with
    | none=>rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hct hnx hn h1
      · exact BM hB ht hct hnx hn ss hs' hl st hst
def cfgChk (t:Tabs) (n0 n1 Ab M N Ac Ad Aa:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq Ac (Nat.pow 2 t.xts.length) &&
  Nat.beq Ab (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq Ad (mkRep t.xts.length t.mts.length) &&
  Nat.beq Aa (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 Ab M N Ac Ad Aa:Nat) (PM QM:List Nat) (cuts:Index CutV) (Al:Index KwM):Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  Ac = Nat.pow 2 t.xts.length ∧
  Ab = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  Ad = mkRep t.xts.length t.mts.length ∧
  Aa = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ Al = toC16 (t.kws.map mkKwM)
theorem AE {u R T E t n0 n1 Ab M N Ac Ad Aa PM QM cuts} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:cfgChk t n0 n1 Ab M N Ac Ad Aa PM QM = true) :
    DagCfg u R T E t n0 n1 Ab M N Ac Ad Aa PM QM cuts (toC16 (t.kws.map mkKwM)):=by
  simp only [cfgChk,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem BV {u R T E t k next Wpart n0 n1 nl Ab M N Ac Ad Aa PM QM cuts Al} {nx:Index (List Nat)}
    (hs:List Nat) (hC:DagCfg u R T E t n0 n1 Ab M N Ac Ad Aa PM QM cuts Al)
    (hI:LevelN u T k next) (hnl:nl = next.length) (hnx : (Index.flatten nx) = next)
    (h:BA u T k n0 n1 nl Ab Ac Ad Aa PM QM cuts Al t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact BM hB ht ecuts hnx hI Wpart hs h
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
theorem CP (r:Row) (i:Fin 6):sample r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩=>exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩=>exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩=>exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩=>exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩=>exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem Cz (r:Row):PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he:sample r = fun i:Fin 6=>r.val.testBit i.val:=funext (CP r)
  rw [he]; exact ti_row r
theorem theTable (T:Nat):∀ r:Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,Cz]
theorem theEval (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:Row) :
    bit r ((execute C.gates AH).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false:=by
  rw [← b_read,CE _ _ _ (fun g hg=>(h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5:Bool):Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem CH (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [CP]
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
theorem CW (x:Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i; rw [CH]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem CY {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates AH).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x:=by
  have heq' : (execute C.gates AH).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← CW x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw:Nat} {E} (hB:baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,isNot g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes:∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k AH.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b:=Av hB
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
    · intro ha; obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact BQ run AH a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u:Bool} {T L:Nat} {E} (hB:baseOK T [0,1,2,3,4,5] E = true) (low:LowN u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k AH.toFinset:=by
  intro k small run
  have nd:AH.Nodup:=(Av hB).2.2.1
  have steps:=list_run run AH nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=BX (Am (Av hB).2.2.2.2.2) steps (AH.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem Cs (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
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
      exact Cs g (hgs g (List.mem_cons_self ..)) a b hle hj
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
private lemma BU (gs:List Gate) (h:gs.countP isNot = 1) :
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
private lemma BK (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
private lemma BJ (p q:Nat) (hle:p &&& q = p) :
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
private lemma Bw {wa wb:List Bool} {va vb:Bool} (hlen:wa.length = wb.length)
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
private lemma Ar (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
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
private lemma CC (gs:List Gate) :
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
theorem BT {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (plainOf T) Tp = true)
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
        AY C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (BJ p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1:C.gates.countP isNot = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=BU C.gates h1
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
        AY pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (BJ p0 p1 h01)
      have hpre12:∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        AY pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (BJ p1 p2 h12)
      have hpre23:∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        AY pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (BJ p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW]; rw [BK,BK]; simp only [x,List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW]; rw [BK,BK]; simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have:=Ar g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have:=Ar g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23:=Bw l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply AY post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=Ar g hgop hpre01 hv1
        have hstep01:=Bw l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply AY post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum:=CC C.gates
  have lt:C.gates.countP (fun q => !isNot q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=physical hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: hintWord base n (Nat.div w base)
def Ct (base width:Nat) (words:List Nat):List Nat :=
  words.flatMap (hintWord base width)
def mapCode (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def mapValue (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else tbF (xN (Nat.sub (Nat.div c 2) 1)) r ^^ tbF c 0
def mapRow (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if mapValue (mapCode m i) r then Nat.pow 2 i else 0)) 0) 64

def BZ (R:List Nat) (T:Nat) (R':List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=mapCode m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>tbF (xN i) (mapRow m r) == mapValue c r)) &&
  (List.range 64).all (fun r=>let q:=mapRow m r; tbF d q && ((tbF T q ^^ fl) == tbF G r))
theorem mkMap {R T R' E' G d k vs m fl} (b:baseOK G R' E' = true) (lo:LowN true R' G k)
    (h:BZ R T R' G d vs m fl = true):Au true R T (d,k,vs,fl):=by
  have bp:=Av b
  simp only [BZ,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,tbF_eq] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:Row → Row:=fun r=>⟨mapRow m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:Row):bit (f r) (W d) = true:=(bit_W _ _).trans (ht r.val r.isLt).1
  have hs:∀ a ∈ rootsW R,AB true ((rootsW R').map observe) (AC f (observe a)):=by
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
      have e:AC f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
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
  have e:AC f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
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
    · exact Am bp.2.2.2.2.2
    · intro hc
      apply Am bp.2.2.2.2.2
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
theorem CF {R T d k vs fl} (h:Au true R T (d,k,vs,fl)) :
    LowN true R T k:=by
  obtain ⟨⟨f,roots,_,hs,_,hlo⟩,_⟩:=h
  intro p bank hp ha
  have liftAvailable {src dst} (h:∀ a ∈ src,AB true dst (AC f a)) {a}
      (ha:AB true src a):AB true dst (AC f a):=by
    rcases ha with h1 | ⟨b,rfl⟩ | ⟨_,h1⟩
    · exact h a h1
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · have hi:=AT rfl (h (inv a) h1)
      change AB true dst (inv (inv (AC f a))) at hi
      rwa [inv_inv'] at hi
  have liftReach:∀ q ws,Reach true ((rootsW R).map observe) q ws →
      ∃ dst,Reach true (roots.map observe) q dst ∧
        ∀ a ∈ ws,AB true dst (AC f a):=by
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
      · have eq:AC f (combine op a b) = combine op (AC f a) (AC f b):=by
          cases op <;> rfl
        rw [eq]
        exact Or.inl (List.mem_cons_self ..)
      · exact AM _ (hv a ha)
  obtain ⟨dst,hr,hv⟩:=liftReach p bank hp
  exact hlo p dst hr (liftAvailable hv ha)

def U (b n:Nat) (ws:List Nat):List Nat:=Ct b n ws
abbrev PackedIx:=Nat × Nat × Nat × Index Nat
def WX (len b n:Nat) (ws:List Nat):PackedIx :=
  (len,Nat.log2 b,n,toC16 ws)
def CL (dict:PackedIx) (i:Nat):Option Nat :=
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
    bif Nat.blt x bound then wireRows dict bound xs ((CL dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: wireRows dict bound xs ((row.take (Nat.sub x bound)).reverse)
def F (dict:PackedIx) (bound:Nat) (ws:List Nat):List (List Nat) :=
  wireRows dict bound ws []
abbrev L:=LevelN true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=CZ true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=Bn hd he
def BF:Index α → Index α
  | .nil => .nil
  | .node (.inl xs) _ _=>toC16 xs
  | .node (.inr n) l r=>Index.branch n (BF l) (BF r)
theorem Bm (xs:Index α) : (BF xs).flatten = xs.flatten:=by
  induction xs with
  | nil=>rfl
  | node t l r hl hr =>
    cases t with
    | inl xs=>exact Bj xs 16 xs.length
    | inr n=>simp only [BF,Index.branch,Index.flatten,hl,hr]
theorem S {T R E t n0 n1 Ab M N Ac Ad Aa PM QM cuts Al k prev nl} {nx:Index (List Nat)}
    (hc:DagCfg true R T E t n0 n1 Ab M N Ac Ad Aa PM QM cuts Al)
    (hp:L T k prev) (hn:nl = prev.length) (hx:Index.flatten nx = prev)
    (d:List (List Nat)) (hs:List Nat)
    (h:BA true T k n0 n1 nl Ab Ac Ad Aa PM QM cuts Al t.perms (BF nx) d hs = true) :
    L T (k + 1) d :=
  BV hs hc hp hn ((Bm nx).trans hx) h
abbrev Code:=BinaryTree (Option Nat)
abbrev V (value:Nat):Code := .node (some value) .nil .nil
abbrev J (left right:Code):Code := .node none left right
def Bg:Nat → Nat → List Nat → List Code → Code
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let rest:=Nat.shiftRight w 1
    bif Nat.beq (Nat.land w 1) 0 then
      match xs with
      | x :: more=>Bg fuel rest more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>Bg fuel rest xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):Code :=
  Bg len shape (U b n ws) []
def readCode:Code → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    bif Nat.beq (Nat.land w 1) 0 then readCode l (Nat.shiftRight w 1) else readCode r (Nat.shiftRight w 1)
def Bl (tree:Code) (escape bits mask:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    bif Nat.ble w 1 then [] else
      let (v,rest):=readCode tree w
      bif Nat.beq v escape then Nat.land rest mask :: Bl tree escape bits mask fuel (Nat.shiftRight rest bits)
      else v :: Bl tree escape bits mask fuel rest
def Y (tree:Code) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (Bl tree escape (Nat.log2 b) (Nat.sub b 1) 512)
def G (base:Nat) (pairs:Nat × PackedIx) (tokens:List Nat):List Nat :=
  tokens.flatMap fun h =>
    bif Nat.blt h base then [h]
    else match CL pairs.2 (Nat.sub h base) with
      | some v=>[Nat.div v pairs.1,Nat.mod v pairs.1]
      | none=>[]
def Bi (stop:Nat):List Nat → List Nat → List (List Nat)
  | [],_=>[]
  | x :: xs,acc =>
    if Nat.beq x stop then acc.reverse :: Bi stop xs []
    else Bi stop xs (x :: acc)
def MX (stop len b n:Nat) (ws:List Nat):Index (List Nat) :=
  toC16 (Bi stop ((U b n ws).take len) [])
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
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))

def Wd:PackedIx:=WX 989 18446744073709551616 32 [0xecec0000ecec0000e0e00000e0e00000dcdc0000dcdc0000d0d00000d0d00000cccc0000cccc0000c0c00000c0c00000aafa0000aafa0000aaaa0000aaaa0000aa000000aa000000a0a00000a0a000008c8c00008c8c000088880000888800007777000000000000737300000000000066660000666600005a5a00005a5a0000550000005500000050500000505000004c4c00004c4c00004444000044440000333000003330000033220000332200003232000032320000303000003030000022220000222200000ff000000ff000000e0e00000e0e00000c0c00000c0c00000a0a00000a0a000000fa000000fa000000f0000000f0000000aa000000aa,0x3300300033003000330022003300220032003200320032003000300030003000220022002200220010333200103332000ffff0000ffff0000f000a000f000a000f0000000f0000000b000a000b000a000afffa000afffa000affaa000affaa000a000a000a000a0000ffff000000000000fffa0000fffa0000fff00000fff00000ffee0000ffee0000ffaa0000ffaa0000ffa00000ffa00000ff320000ff320000ff000000ff000000fefe0000fefe0000fcfc0000fcfc0000fafa0000fafa0000fafa000000000000faf00000faf00000f5f00000f5f00000f3f3000000000000f2f20000f2f20000f0f00000f0f00000f0000000f0000000eeee0000eeee,0xcc00cc00cc00cc00bb00aa00bb00aa00ba00ba00ba00ba00b300a000b300a000b000a000b000a000af00aa00af00aa00ae00ae00ae00ae00ac00ac00ac00ac00aaffaa00aaffaa00aaf0fa00aaf0fa00aaaaaa00aaaaaa00aa32ba00aa32ba00aa0aaa00aa0aaa00aa00fa00aa00fa00aa00ba00aa00ba00aa00aa00aa00aa00aa00a000aa00a000a0f0f000a0f0f000a000a000a000a0008c008c008c008c00880088008800880066006600660066005f0000005f00000055ffaa0055ffaa005500500055005000550000005500000050fffa0050fffa0050fff00050fff00050f0f00050f0f00050aafa0050aafa0050005000500050003b000a003b000a,0xffff0000ffff0000ff00fa00ff00fa00ff00f000ff00f000ff00aa00ff00aa00ff00a000ff00a000ff003200ff003200ff000000ff000000fc00fc00fc00fc00fc00a800fc00a800fafffa00fafffa00fafafa00fafafa00fa00fa00fa00fa00fa00f000fa00f000fa00aa00fa00aa00f500f000f500f000f0f0f000f0f0f000f0aafa00f0aafa00f050f000f050f000f000fa00f000fa00f000f000f000f000f000a000f000a000f0000000f0000000ef00ee00ef00ee00ee00ee00ee00ee00ee00e000ee00e000ee00aa00ee00aa00ea00ea00ea00ea00dd00dc00dd00dc00dd00d000dd00d000dc00dc00dc00dc00d800d800d800d800cc0ccc00cc0ccc,0xc0c4c4c0c0c4c4c0c0c0c0c0c0c0c0c0b0b0a0a0b0b0a0a0b0a0b0a0b0a0b0a0aff0a0a0aff0a0a0ace0ace0ace0ace0aaa0aaa0aaa0aaa0aaa0a0a0aaa0a0a0aa00aa00aa00aa00a5a0a5a0a5a0a5a0a0affaa0a0affaa0a0aff0a0a0aff0a0a0afafa0a0afafa0a0acece0a0acece0a0aaaaa0a0aaaaa0a0a8a8a0a0a8a8a0a0a2a2a0a0a2a2a0a0a0f0a0a0a0f0a0a0a0a0a0a0a0a0a080808080808080807070707000000000606666606066666060606060606060605ff000005ff000005f500f005f500f005500ff005500ff005500550055005500505000005050000040404040404040402a202a202a202a202220222022202220202020202020202,0xffa0ffa0ffa0ffa0ff0affa0ff0affa0ff00ff00ff00ff00ff005500ff005500ff000000ff000000faf00aa0faf00aa0f5a0f5a0f5a0f5a0f3c0f3c0f3c0f3c0f2e0f2e0f2e0f2e0f0fffff000000000f0ff0f00f0ff0f00f0f7f7f000000000f0f32320f0f32320f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f02020f0f02020f0f000a0f0f000a0f0f00000f0f00000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0affaa0f0affaa0f0a0f0a0f0a0f0a0f080f080f080f080f00fff00f00fff00f00ff000f00ff000f000f000f000f000eee0eee0eee0eee0e0e0e0e0e0e0e0e0e0a0e0a0e0a0e0a0c0caeae0c0caeae0c0c8c8c0c0c8c8c,0x22322232223222322222ffff000000002222f2f22222f2f22222eeee2222eeee2222a2a22222a2a222222e2e22222e2e22222a2a22222a2a22222222222222222222222200000000222220202222202020aa20aa20aa20aa20202020202020201e1e1e1e1e1e1e1e1b1b0a0a1b1b0a0a1414141414141414121212121212121211ee11ee11ee11ee113100301131003011111110111111101111101011111010111100001111000011101110111011101100330011003300110011001100110010f010f010f010f010301030103010301010331010103310101030301010303010101010101010100fff0ff00fff0ff00fff0aaa0fff0aaa0fff00000fff0000,0x323232323232323232323232000000003222322232223222320032003200320031313100313131003131303031313030313100003131000031203120312031203111300031113000310031003100310030f030f030f030f030ba30ba30ba30ba3030baba3030baba3030b0b03030b0b030307070303070703030333230303332303033303030333030303030303030303030202030302020301030103010301030003300300033002f2e2f2e2f2e2f2e2f222f222f222f222e2e2e2e2e2e2e2e2c2c2c2c2c2c2c2c2a2a2a2a2a2a2a2a28282828282828282323232300000000232223222322232222f222f222f222f222aa2aaa22aa2aaa22aa22aa22aa22aa,0x3f3b0f0a3f3b0f0a3f2a3f2a3f2a3f2a3e3e3e3e3e3e3e3e3c3c3c3c3c3c3c3c3b3b0a0a3b3b0a0a3b0a3b0a3b0a3b0a3a3a3a3a3a3a3a3a370037003700370033bb00aa33bb00aa33b300a033b300a03366336633663366333b000a333b000a3333f3f30000000033337f7f00000000333377770000000033333300333333003333303033333030333322223333222233331010333310103333002233330022333300003333000033323332333233323330333033303330332233223322332233221100332211003320332033203320331100003311000033103310331033103302330233023302330033003300330032fa32fa32fa32fa3232ff323232ff32,0x50f0505050f0505050dc50dc50dc50dc50a050a050a050a0505f5050505f505050555050505550505050ff505050ff505050fafa5050fafa5050f0f05050f0f05050dcdc5050dcdc5050d8d85050d8d85050d0d05050d0d050507777505050505050737350505050505072725050727250507070505070705050555050505550505054545050545450505050505050505050101050501010505000005050000050005000500050004e4e4e4e4e4e4e4e4c4c4c4c4c4c4c4c484848484848484844cc44cc44cc44cc44c400c044c400c0444c000c444c000c44445554444455544444444444444444444400004444000040404040404040403f3f2a2a3f3f2a2a,0x55dd54dc55dd54dc55dd50d055dd50d055aa55aa55aa55aa55a055a055a055a0555f5550555f5550555f0000555f0000555a555a555a555a5555aaaa5555aaaa555555550000000055555550555555505555550055555500555550505555505055554444555544445555111055551110555510105555101055550000555500005550fff05550fff0555055505550555055505500555055005550505055505050555000005550000055455544554555445544f5f45544f5f4554455445544554455055500550555005500ff005500ff00550055005500550054545454545454545353535300000000515151510000000050ff505050ff505050f050f050f050f0,0x7373737300000000737350505050505073730000737300007373000000000000735073507350735072727272727272727272727200000000707070707070707070707070000000006c6c6c6c6c6c6c6c66666666666666666666606066666060666600006666000060606060606060605f5f7f7f000000005f5f5f005f5f5f005f5f50505f5f50505f5f4c4c5f5f4c4c5f5f0a0a5f5f0a0a5f5f00005f5f00005f555f505f555f505f0f55005f0f55005f0a5f0a5f0a5f0a5f005f005f005f005c5c5c5c5c5c5c5c5a5a5a5a5a5a5a5a5a5a0a0a5a5a0a0a55ff50f055ff50f055ff00aa55ff00aa55ff000055ff000055f555f055f555f055f500f055f500f0,0x989898989898989890909090909090908f888f888f888f888f008f008f008f008c8c8c8c8c8c8c8c8c8c0000ffff00008a8a8a8aaaaaaaaa8a8a8a8a8a8a8a8a88f888f888f888f888cc88cc88cc88cc88aa88aa88aa88aa8888a8a88888a8a888888c8c88888c8c88888a8a88888a8a88888888aaaaaaaa88888888888888888800880088008800848484848484848480808080f0f0f0f080808080808080807f7f7f7f000000007c7c7c7c7c7c7c7c7b7b7b7b00000000777777770000000077777070777770707777444477774444777700007777000077707770777077707766776677667766770077007700770076767676767676767474747474747474,0xaa00aa00aa00aa00a8fca8fca8fca8fca8a8a8a8a8a8a8a8a888a888a888a888a2a2a2a2a2a2a2a2a2a2a2a200000000a0ffa0a0a0ffa0a0a0f0a0f0a0f0a0f0a0eca0eca0eca0eca0afa0aaa0afa0aaa0aaf0faa0aaf0faa0aaa0aaa0aaa0aaa0aaa0a0a0aaa0a0a0a0ffaaa0a0ffaaa0a0ffa0a0a0ffa0a0a0f5a0a0a0f5a0a0a0f0f0a0a0f0f0a0a0f0a0a0a0f0a0a0a0ececa0a0ececa0a0e0e0a0a0e0e0a0a0b0b0a0a0b0b0a0a0aaaaa0a0aaaaa0a0a8a8a0a0a8a8a0a0a2a2a0a0a2a2a0a0a0f0a0a0a0f0a0a0a0a0a0a0a0a0a0a08080a0a08080a0a02020a0a02020a050a050a050a050a00aa00aa00aa00aa000a000a000a0009988998899889988,0xaaaaa2a2aaaaa2a2aaaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaa8a8aaaaa8a8aaaaa8888aaaa8888aaaa8080aaaa8080aaaa5500aaaa5500aaaa2a2aaaaa2a2aaaaa2222aaaa2222aaaa2222aaaa0000aaaa2020aaaa2020aaaa0aaaaaaa0aaaaaaa0a0aaaaa0a0aaaaa0808aaaaaaaaaaaa00aaaaaa00aaaaaa0000aaaa0000aaa0fff0aaa0fff0aaa0faf0aaa0faf0aaa0afa0aaa0afa0aaa0aaf0aaa0aaf0aaa0aaa0aaa0aaa0aaa0a0a0aaa0a0a0aa88aa88aa88aa88aa50aa50aa50aa50aa22aa2aaa22aa2aaa22aa22aa22aa22aa22aa22aa00aa00aa20aa20aa20aa20aa0aaa0aaa0aaa0aaa00ff00aa00ff00aa00af00aa00af00aa00aaaaaa00aaaa,0xaaffa0f0aaffa0f0aaff0000aaff0000aafeaafeaafeaafeaafaaafaaafaaafaaafa00f0aafa00f0aaf0aaf0aaf0aaf0aaeeaaeeaaeeaaeeaabbaabaaabbaabaaabba0b0aabba0b0aabaaabaaabaaabaaaafaaaaaaafaaaaaaafaaa0aaafaaa0aaafa0a0aaafa0a0aaaf0000aaaf0000aaaafffaaaaafffaaaaaffaaaaaaffaaaaaaff00aaaaff00aaaafbfbaaaaaaaaaaaafafaaaaafafaaaaafafa00000000aaaafaaaaaaafaaaaaaaeeeeaaaaeeeeaaaabbbaaaaabbbaaaaababaaaaababaaaaaaffaaaaaaffaaaaaaeaeaaaaaeaeaaaaaafaaaaaaafaaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa00aaaaaa00aaaaa8a8aaaaa8a8,0xbababababababababaaabbaabaaabbaabaaabaaabaaabaaaba30ba30ba30ba30b8b8b8b8b8b8b8b8b3b3a0a0b3b3a0a0b3a0b3a0b3a0b3a0b0b0b0b0b0b0b0b0b0b0a0a0b0b0a0a0b0a0b0a0b0a0b0a0affaaffaaffaaffaaffa0ff0affa0ff0afafafaaafafafaaafafaf00afafaf00afafaeaeafafaeaeafafaaaaafafaaaaafafa0a0afafa0a0afaf8c8cafaf8c8cafaf2323afaf0000afaf0000afaf0000afaaffaaafaaffaaafaaafaaafaaafaaafa0afa0afa0afa0af8caf8caf8caf8caf23af23af00af00af00af00af00af00aeaeaeaeaeaeaeaeae0cae0cae0cae0cacacacacacacacacac00ac00ac00ac00aaffaaf0aaffaaf0aaffaaaaaaffaaaa,0xcccc4444cccc4444cccc4040cccc4040cccc0c0ccccc0c0ccccc0000cccc0000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc44cc44cc44cc44cc00cc0ccc00cc0ccc00cc00cc00cc00cacacacacacacacac8c8c8c8c8c8c8c8c8c8c8c800000000c4c4c4c4c4c4c4c4c4c4c400c4c4c400c444c000c444c000c0ccc0ccc0ccc0ccc0c0eaeac0c0eaeac0c0e0e0c0c0e0e0c0c0d0d0c0c0d0d0c0c0c0c0c0c0c0c0c0c08080f0f0f0f0bbbbbbaabbbbbbaabbbbb0b0bbbbb0b0bbbbaaaabbbbaaaabbbb0000bbbb0000bbbabbbabbbabbbabbb3aaa0bbb3aaa0bbb0bbb0bbb0bbb0bbaabbaabbaabbaabb88bb88bb88bb88bb3baa0abb3baa0abb00aa00bb00aa00,0xdcdcdcdcdcdcdcdcdcdcd0d0dcdcd0d0dadadadadadadadad8d8d8d8d8d8d8d8d0d0dcdcd0d0dcdcd0d0d8d8d0d0d8d8d0d0d0d0f0f0f0f0d0d0d0d0d0d0d0d0cfcfcececfcfcececfcfcccccfcfcccccfcf8a8acfcf8a8acfcccfcccfcccfcccfc0cfc0cfc0cfc0cf00cf00cf00cf00cecececececececece00ce00ce00ce00cdcdcd00cdcdcd00cd88cd88cd88cd88cd00cd00cd00cd00ccfcccfcccfcccfccceecceecceecceecceccceccceccceccccf888acccf888accccfcfcccccfcfccccceeeecccceeeeccccdcdcccccdcdccccccceecccccceeccccccccccccccccccccc0c0ccccc0c0cccc8c8ccccc8c8ccccc8888cccc8888cccc8080cccc8080,0xeeee2e2eeeee2e2eeeee0e0eeeee0e0eeeee0000eeee0000eeecfffceeecfffceee0eee0eee0eee0eecceecceecceecceeaaeeaaeeaaeeaaee88ee88ee88ee88ee22ee22ee22ee22ee0eee0eee0eee0eee00ee00ee00ee00ee00e000ee00e000eda0eda0eda0eda0ececececececececeaeaeaeaeaeaeaeaeac0eac0eac0eac0e8e8e8e8e8e8e8e8e4e4e4e4e4e4e4e4e2e2e2e2e2e2e2e2e0eee0eee0eee0eee0e0e0e0e0e0e0e0e0c0e0c0e0c0e0c0dededededededededddddcdcdddddcdcddddd0d0ddddd0d0dddd8888dddd8888dddd0000dddd0000ddccddccddccddccdd55d050dd55d050dd00dd00dd00dd00dd00dc00dd00dc00dd00d000dd00d000,0xf0aaf0aaf0aaf0aaf0a0ffaaf0a0ffaaf0a0f0f0f0a0f0f0f0a0f0a0f0a0f0a0f080f080f080f080f055f050f055f050f050f050f050f050f050f000f050f000f040f050f040f050f030f030f030f030f00ff000f00ff000f00f0000f00f0000f00af00af00af00af000ff00f000ff00f000faaaf000faaaf000f0f0f000f0f0f000f050f000f050f000f000f000f000efefeeeeefefeeeeefeeefeeefeeefeeefaaefaaefaaefaaef00ef00ef00ef00eefeeefeeefeeefeeeeeeeeeeeeeeeeeeeeeee00eeeeee00eeeeececeeeeececeeeeeaeaeeeeeaeaeeeee0e0eeeee0e0eeeecceeeeeecceeeeeecccceeeecccceeeeaaeaeeeeaaeaeeeeaaaaeeeeaaaa,0xf0f0fcfcf0f0fcfcf0f0fafaf0f0fafaf0f0f2f2f0f0f2f2f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0a0f0f0f0a0f0f0f050f0f0f050f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0d0d0f0f0d0d0f0f0c0c0f0f0c0c0f0f0b0b0f0f0b0b0f0f0a0a0f0f0a0a0f0f08080f0f0f0f0f0f08080f0f08080f0f07070f0f07070f0f07070f0f00000f0f050f0f0f050f0f0f05050f0f05050f0f04040f0f04040f0f03030f0f03030f0f02020f0f02020f0f01010f0f01010f0f000f0f0f000f0f0f000a0f0f000a0f0f00050f0f00050f0f00000f0f0f0f0f0f00000f0f00000f0e2f0e2f0e2f0e2f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0b0f0b0f0b0f0b0,0xf44cf00cf44cf00cf444f000f444f000f3f3f7f7f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f300000000f3f3a2a2f3f3a2a2f3f3737300000000f3c0f3c0f3c0f3c0f3b3f0a0f3b3f0a0f3a2f3a2f3a2f3a2f2f2f2f2f2f2f2f2f2f2f2f200000000f2f27272f2f27272f2f2727200000000f2e2f2e2f2e2f2e2f222f222f222f222f0fff0faf0fff0faf0fff0f0f0fff0f0f0ffa0aaf0ffa0aaf0ff0000f0ff0000f0fbf0faf0fbf0faf0faf0faf0faf0faf0faf0aaf0faf0aaf0fa00aaf0fa00aaf0f5f0f0f0f5f0f0f0f5f000f0f5f000f0f50000f0f50000f0f2f0f2f0f2f0f2f0f0fffaf0f0fffaf0f0fff0f0f0fff0f0f0ff00f0f0ff00f0f0fefef0f0fefe,0xfaaaffaafaaaffaafaaafafafaaafafafaaafaaafaaafaaafaaaf000faaaf000faa0faa0faa0faa0fa50fa50fa50fa50fa32fa32fa32fa32fa0afa0afa0afa0afa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8d8d8f8f8d8d8f888f888f888f888f7f7f7f7f0f0f0f0f7f7f7f700000000f6f6f6f6f6f6f6f6f5fff0f0f5fff0f0f5f5f5f0f5f5f5f0f5f5f5a0f5f5f5a0f5f5f500f5f5f500f5f5f0f0f5f5f0f0f5f5c4c4f5f5c4c4f5f5a0a0f5f5a0a0f5f50000f5f50000f5f0f5f0f5f0f5f0f5f05500f5f05500f5f00000f5f00000f5a0f5a0f5a0f5a0f5a05500f5a05500f555f000f555f000f500f500f500f500f4f4f4f4f4f4f4f4f4c4f4c4f4c4f4c4,0xfcccf000fcccf000fc0cfc0cfc0cfc0cfc00a800fc00a800fbfbfbfb00000000fafff0f0fafff0f0fafafafafafafafafafafafa00000000fafafaaafafafaaafafafa00fafafa00fafaf8f8fafaf8f8fafaf2f2fafaf2f2fafaf2f200000000fafaf0f0fafaf0f0fafaeaeafafaeaeafafad8d8fafad8d8fafac8c8fafac8c8fafaaafafafaaafafafaaaaafafaaaaafafa8888fafafafafafa5a5afafa5a5afafa5050fafa5050fafa3232fafa3232fafa0a0afafa0a0afafa00fafafa00fafafa0050fafa0050fafa0000fafa0000faf0fff0faf0fff0faf0fafafaf0fafafaf0faf0faf0faf0faf0aa00faf0aa00fac8fac8fac8fac8faaff000faaff000,0xff0f0000ff0f0000ff0eff0eff0eff0eff0affaaff0affaaff0aff0aff0aff0aff05ff00ff05ff00ff050000ff050000ff00fff0ff00fff0ff00ffaaff00ffaaff00ff50ff00ff50ff00ff32ff00ff32ff00ff0aff00ff0aff00ff00ff00ff00ff00f000ff00f000ff00aa00ff00aa00ff005500ff005500ff000f00ff000f00ff000000ff000000fefefefefefefefefefefefe00000000fefcfefcfefcfefcfef0fef0fef0fef0feeefeeefeeefeeefecefecefecefecefdf0cd00fdf0cd00fdecfdecfdecfdecfcfcfcfcfcfcfcfcfcfcececfcfcececfcfcdcdcfcfcdcdcfcfca8a8fcfca8a8fcfc5454fcfc5454fcfc0000fcfc0000fcccfcccfcccfccc,0xffaacd88ffaacd88ffaaafaaffaaafaaffaaaaaaffaaaaaaffaa5500ffaa5500ffaa0f0affaa0f0affaa0000ffaa0000ffa8ffa8ffa8ffa8ffa0fff0ffa0fff0ffa0ffaaffa0ffaaffa0ffa0ffa0ffa0ffa00000ffa00000ff88ff88ff88ff88ff73ff73ff00ff00ff70ff70ff70ff70ff66ff66ff66ff66ff55ff50ff55ff50ff55ff00ff55ff00ff55f050ff55f050ff550000ff550000ff50fff0ff50fff0ff50ff50ff50ff50ff44f050ff44f050ff440000ff440000ff3bff0aff3bff0aff33ff00ff33ff00ff32ff32ff32ff32ff30ff30ff30ff30ff22ff22ff22ff22ff10ff10ff10ff10ff0fff0aff0fff0aff0fff00ff0fff00ff0faa0aff0faa0a,0xffeeffe0ffeeffe0ffeeffccffeeffccffeeff0effeeff0effeeff00ffeeff00ffeeeeeeffeeeeeeffeeddccffeeddccffeeccccffeeccccffeeaaaaffeeaaaaffee00aaffee00aaffee0000ffee0000ffeca0a0ffeca0a0ffeaffeaffeaffeaffcfffccffcfffccffceffceffceffceffce0a0affce0a0affccffccffccffccffccccccffccccccffcc0088ffcc0088ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffbbffaaffbbffaaffbaffbaffbaffbaffb3ffa0ffb3ffa0ffafffaaffafffaaffaf0000ffaf0000ffaeffaeffaeffaeffaaffaaffaaffaaffaaffa0ffaaffa0ffaaff0affaaff0affaaff00ffaaff00ffaafaaaffaafaaaffaaf0a0ffaaf0a0,0xffff00aaffff00aaffff00a0ffff00a0ffff0050ffff0050ffff0032ffff0032ffff000affff000affff0000ffff0000fffafffafffafffafffafff0fffafff0fffaffaafffaffaafffaff00fffaff00fffaf0f0fffaf0f0fffaaaaafffaaaaafffa00f0fffa00f0fffa00aafffa00aafffa0050fffa0050fffa000afffa000afffa0000fffa0000fff5fff0fff5fff0fff5f0f0fff5f0f0fff500f0fff500f0fff50000fff50000fff0fffafff0fffafff0fff0fff0fff0fff0ffa0fff0ffa0fff0ff50fff0ff50fff0ff00fff0ff00fff0f0f0fff0f0f0fff0aaa0fff0aaa0fff05550fff05550fff00050fff00050fff00000fff00000ffeeffeeffeeffee,0xffff8c8cffff8c8cffff8a8affff8a8affff8888ffff8888ffff8080fffff0f0ffff8080ffff8080ffff7777ffff0000ffff777700000000ffff7373ffff0000ffff737300000000ffff5a5affff5a5affff5500ffff5500ffff5050ffff5050ffff4444ffff4444ffff3330ffff3330ffff3310ffff3310ffff3232ffff3232ffff3232ffff0000ffff3200ffff3200ffff3030ffff3030ffff3010ffff3010ffff2a2affff2a2affff2222ffff2222ffff2020ffff2020ffff1010ffff1010ffff0ff0ffff0ff0ffff0f00ffff0f00ffff0e0effff0e0effff0c0cffff0c0cffff0a0affff0a0affff0202ffff0202ffff00faffff00faffff00f0ffff00f0,0xffffffff00000000fffffff0fffffff0ffffffaaffffffaaffffffa0ffffffa0ffffff32ffffff32ffffff0affffff0affffff00ffffff00fffffcfcfffffcfcfffffafafffffafafffffafa00000000fffff3f300000000fffff2f2fffff2f2fffff0f0fffff0f0fffff000fffff000ffffeeeeffffeeeeffffe0e0ffffe0e0ffffdcdcffffdcdcffffd0d0ffffd0d0ffffceceffffceceffffcd00ffffcd00ffffcceeffffcceeffffccccffffccccffffc8c8ffff0000ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaa00ffffaa00ffffa8a8ffffa8a8ffffa2a2ffffa2a2ffffa0a0ffffa0a0]
def n0T:=0x1a1a1a1a1a1a1a1a
def n0R:List Nat:=[0,1,2]
def n0E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n0B:Bp n0T n0R n0E:=by decide +kernel
def n0zi:=(@Index.leaf SliceD [])
def n0Z:List SliceD:=n0zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok:AA n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIx n0zi n0C
def n0t:Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp:TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg:Cf n0R n0T n0E n0t 0 3 5 n0X:=AE n0B n0tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n0w:Code:=K 23 0x7c9868 1024 409 [0x9c6448b21848ceefb6bcf77dea21e4]
def n0d1:=F Wd 989 (Y n0w 1005 1024 [0x2ff1c])
def n0x1:=(B n0d1)
def n0d2:=F Wd 989 (Y n0w 1005 1024 [0xa54dcc9bc8b])
def n0x2:=(B n0d2)
def n0d3:=F Wd 989 ((U 1024 51 [0x2bc911e4]).take 3)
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
def n1T:=0x2e2e2e2e2e2e2e2e
def n1R:List Nat:=[0,1,2]
def n1E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n1B:Bp n1T n1R n1E:=by decide +kernel
def n1zi:=(@Index.leaf SliceD [])
def n1Z:List SliceD:=n1zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok:AA n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIx n1zi n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp:TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg:Cf n1R n1T n1E n1t 0 4 4 n1X:=AE n1B n1tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n1w:Code:=K 7 0x64 1024 409 [0xfb6bc911e4]
def n1d2:=F Wd 989 (Y n1w 1005 1024 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L:Lo n1R n1T 3:=by
  have f2:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 1) rfl rfl
  have q2:L n1T 2 n1d2:=(f2 n1d2 (U 2 512 []) (by decide +kernel))
  exact AF n1B q2 (by decide +kernel)
def n2T:=0x3ee03ee03ee03ee
def n2R:List Nat:=[0,1,2,3]
def n2E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n2B:Bp n2T n2R n2E:=by decide +kernel
def n2z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n2zi:=(@Index.leaf SliceD n2z0)
def n2Z:List SliceD:=n2zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok:AA n2R n2T n2Z :=
  (show AA n2R n2T n2z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zNil)))
def n2C:=(BC (JC 16 2 0x80))
def n2X:=cutIx n2zi n2C
def n2t:Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp:TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg:Cf n2R n2T n2E n2t 2 8 8 n2X:=AE n2B n2tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n2w:Code:=K 9 0x1c4 1024 409 [0x244793edcd2bc]
def n2d4:=F Wd 989 (Y n2w 1005 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L:Lo n2R n2T 5:=by
  have f4:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 3) rfl rfl
  have q4:L n2T 4 n2d4:=(f4 n2d4 (U 2 512 [0x3]) (by decide +kernel))
  exact AF n2B q4 (by decide +kernel)
def n3T:=0x8e8e8e8e8e8e8e8e
def n3R:List Nat:=[0,1,2]
def n3E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n3B:Bp n3T n3R n3E:=by decide +kernel
def n3zi:=(@Index.leaf SliceD [])
def n3Z:List SliceD:=n3zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok:AA n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIx n3zi n3C
def n3t:Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp:TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg:Cf n3R n3T n3E n3t 0 4 4 n3X:=AE n3B n3tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n3w:Code:=K 7 0x64 1024 409 [0xfb6bc911e4]
def n3d3:=F Wd 989 (Y n3w 1005 1024 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L:Lo n3R n3T 4:=by
  have f3:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 2) rfl rfl
  have q3:L n3T 3 n3d3:=(f3 n3d3 (U 2 512 []) (by decide +kernel))
  exact AF n3B q3 (by decide +kernel)
def n4T:=0x22e022e022e022e
def n4R:List Nat:=[0,1,2,3]
def n4E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n4B:Bp n4T n4R n4E:=by decide +kernel
def n4z0:List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false)]
def n4zi:=(@Index.leaf SliceD n4z0)
def n4Z:List SliceD:=n4zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok:AA n4R n4T n4Z :=
  (show AA n4R n4T n4z0 from zCons (mkMap (m:=0x4271) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x642) n1B n1L (by decide +kernel)) (zNil))))
def n4C:=(BC (JC 32 3 0x4100))
def n4X:=cutIx n4zi n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp:TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg:Cf n4R n4T n4E n4t 3 5 11 n4X:=AE n4B n4tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n4w:Code:=K 25 0x1f0d1b0 1024 409 [0x7817de4cd0d8fb7e0913dde25bbc9abc]
def n4h:Code:=K 7 0x68 4 2048 [0x27]
def n4d2:=F Wd 989 ((U 1024 51 [0x2bc36078]).take 3)
def n4x2:=(B n4d2)
def n4d3:=F Wd 989 (Y n4w 1005 1024 [0xb0ab323705ff99af])
def n4x3:=(B n4d3)
def n4d4:=F Wd 989 (Y n4w 1005 1024 [0x1d32b20be61dcc2ef])
def n4x4:=(B n4d4)
def n4d5:=F Wd 989 (Y n4w 1005 1024 [0x1617])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L:Lo n4R n4T 6:=by
  have f2:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 1) rfl rfl
  have q2:L n4T 2 n4d2:=(f2 n4d2 (U 2 512 []) (by decide +kernel))
  have e2:1 = n4d2.length:=by decide +kernel
  have f3:=S n4cfg (nx:=n4x2) q2 e2 rfl
  have q3:L n4T 3 n4d3:=(f3 n4d3 (U 4 256 [0xf]) (by decide +kernel))
  have e3:4 = n4d3.length:=by decide +kernel
  have f4:=S n4cfg (nx:=n4x3) q3 e3 rfl
  have q4:L n4T 4 n4d4:=(f4 n4d4 (U 16 128 [0x24253975003a0]) (by decide +kernel))
  have e4:4 = n4d4.length:=by decide +kernel
  have f5:=S n4cfg (nx:=n4x4) q4 e4 rfl
  have q5:L n4T 5 n4d5:=(f5 n4d5 (Y n4h 3 16 [0x34b2d34a9728ffffe8ff]) (by decide +kernel))
  exact AF n4B q5 (by decide +kernel)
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
  (show AA n5R n5T n5z0 from zCons (mkMap (m:=0x6341) n1B n1L (by decide +kernel)) (zNil))
def n5C:=(BC (JC 16 1 0x0))
def n5X:=cutIx n5zi n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg:Cf n5R n5T n5E n5t 1 6 10 n5X:=AE n5B n5tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n5w:Code:=K 9 0x1c4 1024 409 [0x244793edcd2bc]
def n5d3:=F Wd 989 (Y n5w 1005 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 4:=by
  have f3:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 2) rfl rfl
  have q3:L n5T 3 n5d3:=(f3 n5d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n5B q3 (by decide +kernel)
def n6T:=0xaecfae00aecfae
def n6R:List Nat:=[0,1,2,3,4]
def n6E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,8,24)]
theorem n6B:Bp n6T n6R n6E:=by decide +kernel
def n6z0:List SliceD:=[(0x55555555,6,[4,3,1,2],false),(0x33333333,4,[2,3,4,0],false),(0xcccccccc,4,[2,3,0,4],true),(0xf0f0f0f,4,[0,3,1,4],true),(0xf0f0f0f0,4,[1,3,4,0],false),(0x5555,4,[1,3,2],false)]
def n6zi:=(@Index.leaf SliceD n6z0)
def n6Z:List SliceD:=n6zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok:AA n6R n6T n6Z :=
  (show AA n6R n6T n6z0 from zCons (mkMap (m:=0x35870) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x65309) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x94216) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x94063) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x65129) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x4620) n3B n3L (by decide +kernel)) (zNil)))))))
def n6C:=(BC (JC 64 6 0xa20610200))
def n6X:=cutIx n6zi n6C
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,2,3,5,7,8,9,10,11,14,15,17,18,19,21,23],[0,4,6,12,13,16,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg:Cf n6R n6T n6E n6t 6 16 16 n6X:=AE n6B n6tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n6w:Code:=K 11 0x724 1024 409 [0xcd2bc911e4fb79a]
def n6d6:=F Wd 989 (Y n6w 1005 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 7:=by
  have f6:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 5) rfl rfl
  have q6:L n6T 6 n6d6:=(f6 n6d6 (U 8 170 [0x2d723291]) (by decide +kernel))
  exact AF n6B q6 (by decide +kernel)
def n7T:=0x1e1e1e1e1e1e1e1e
def n7R:List Nat:=[0,1,2]
def n7E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n7B:Bp n7T n7R n7E:=by decide +kernel
def n7zi:=(@Index.leaf SliceD [])
def n7Z:List SliceD:=n7zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok:AA n7R n7T n7Z :=
  zNil
def n7C:=(BC [])
def n7X:=cutIx n7zi n7C
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp:TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg:Cf n7R n7T n7E n7t 0 4 4 n7X:=AE n7B n7tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n7w:Code:=K 13 0x1b18 1024 409 [0x2bcfb4d8f764479288]
def n7d1:=F Wd 989 ((U 1024 51 [0xaf288]).take 2)
def n7x1:=(B n7d1)
def n7d2:=F Wd 989 (Y n7w 1005 1024 [0x70e23e5])
def n7x2:=(B n7d2)
def n7d3:=F Wd 989 ((U 1024 51 [0x2bc911e4]).take 3)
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
  have q3:L n7T 3 n7d3:=(f3 n7d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact AF n7B q3 (by decide +kernel)
def n8T:=0x3c603c603c603c6
def n8R:List Nat:=[0,1,2,3]
def n8E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n8B:Bp n8T n8R n8E:=by decide +kernel
def n8z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xf0f,4,[0,3,1],false),(0xff,4,[0,2,1],true)]
def n8zi:=(@Index.leaf SliceD n8z0)
def n8Z:List SliceD:=n8zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok:AA n8R n8T n8Z :=
  (show AA n8R n8T n8z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x463) n7B n7L (by decide +kernel)) (zNil))))
def n8C:=(BC (JC 32 3 0x4100))
def n8X:=cutIx n8zi n8C
def n8t:Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,2,6,7,8,9],[0,3,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp:TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg:Cf n8R n8T n8E n8t 3 6 10 n8X:=AE n8B n8tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n8w:Code:=K 9 0x1c4 1024 409 [0x244793edcd2bc]
def n8d5:=F Wd 989 (Y n8w 1005 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 6:=by
  have f5:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 4) rfl rfl
  have q5:L n8T 5 n8d5:=(f5 n8d5 (U 4 256 [0xaaaa55aaa55000]) (by decide +kernel))
  exact AF n8B q5 (by decide +kernel)
def n9T:=0x606060606060606
def n9R:List Nat:=[0,1,2]
def n9E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n9B:Bp n9T n9R n9E:=by decide +kernel
def n9zi:=(@Index.leaf SliceD [])
def n9Z:List SliceD:=n9zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:AA n9R n9T n9Z :=
  zNil
def n9C:=(BC [])
def n9X:=cutIx n9zi n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg:Cf n9R n9T n9E n9t 0 2 6 n9X:=AE n9B n9tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n9w:Code:=K 17 0x1d264 1024 409 [0x2bcc689ef7726911e4237ed]
def n9d1:=F Wd 989 (Y n9w 1005 1024 [0x26e9c])
def n9x1:=(B n9d1)
def n9d2:=F Wd 989 (Y n9w 1005 1024 [0x27abf4])
def n9x2:=(B n9d2)
def n9d3:=F Wd 989 ((U 1024 51 [0x2bc911e4]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 4:=by
  have f1:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 0) rfl rfl
  have q1:L n9T 1 n9d1:=(f1 n9d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n9d1.length:=by decide +kernel
  have f2:=S n9cfg (nx:=n9x1) q1 e1 rfl
  have q2:L n9T 2 n9d2:=(f2 n9d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = n9d2.length:=by decide +kernel
  have f3:=S n9cfg (nx:=n9x2) q2 e2 rfl
  have q3:L n9T 3 n9d3:=(f3 n9d3 (U 4 256 [0x93]) (by decide +kernel))
  exact AF n9B q3 (by decide +kernel)
def n10T:=0x676067606760676
def n10R:List Nat:=[0,1,2,3]
def n10E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n10B:Bp n10T n10R n10E:=by decide +kernel
def n10z0:List SliceD:=[(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[1,2,0],true),(0xff00,4,[0,1,2],false)]
def n10zi:=(@Index.leaf SliceD n10z0)
def n10Z:List SliceD:=n10zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok:AA n10R n10T n10Z :=
  (show AA n10R n10T n10z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x427) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n9B n9L (by decide +kernel)) (zNil)))))
def n10C:=(BC (JC 32 7 0x608e2c28d2458c100))
def n10X:=cutIx n10zi n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp:TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg:Cf n10R n10T n10E n10t 7 7 9 n10X:=AE n10B n10tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n10w:Code:=K 21 0x1f2384 1024 409 [0x3dff771aa21e497ceefb644cd2bc]
def n10d3:=F Wd 989 ((U 1024 51 [0xcd2bc97de4]).take 4)
def n10x3:=(B n10d3)
def n10d4:=F Wd 989 (Y n10w 1005 1024 [0x35cfc1cb7c16d])
def n10x4:=(B n10d4)
def n10d5:=F Wd 989 (Y n10w 1005 1024 [0x60b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L:Lo n10R n10T 6:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3:L n10T 3 n10d3:=(f3 n10d3 (U 4 256 [0x2]) (by decide +kernel))
  have e3:1 = n10d3.length:=by decide +kernel
  have f4:=S n10cfg (nx:=n10x3) q3 e3 rfl
  have q4:L n10T 4 n10d4:=(f4 n10d4 (U 16 128 [0x6220208]) (by decide +kernel))
  have e4:3 = n10d4.length:=by decide +kernel
  have f5:=S n10cfg (nx:=n10x4) q4 e4 rfl
  have q5:L n10T 5 n10d5:=(f5 n10d5 (U 16 128 [0x662226666171c16660a0901080]) (by decide +kernel))
  exact AF n10B q5 (by decide +kernel)
def n11T:=0x24e024e024e024e
def n11R:List Nat:=[0,1,2,3]
def n11E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n11B:Bp n11T n11R n11E:=by decide +kernel
def n11z0:List SliceD:=[(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n11zi:=(@Index.leaf SliceD n11z0)
def n11Z:List SliceD:=n11zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:AA n11R n11T n11Z :=
  (show AA n11R n11T n11z0 from zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x624) n1B n1L (by decide +kernel)) (zNil)))
def n11C:=(BC (JC 16 2 0x80))
def n11X:=cutIx n11zi n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 2 5 11 n11X:=AE n11B n11tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n11w:Code:=K 11 0x724 1024 409 [0x793edcd05faf244]
def n11d3:=F Wd 989 (Y n11w 1005 1024 [0x639])
def n11x3:=(B n11d3)
def n11d4:=F Wd 989 (Y n11w 1005 1024 [0x6c7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 5:=by
  have f3:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 2) rfl rfl
  have q3:L n11T 3 n11d3:=(f3 n11d3 (U 2 512 []) (by decide +kernel))
  have e3:1 = n11d3.length:=by decide +kernel
  have f4:=S n11cfg (nx:=n11x3) q3 e3 rfl
  have q4:L n11T 4 n11d4:=(f4 n11d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact AF n11B q4 (by decide +kernel)
def n12T:=0x2e002e002e002e
def n12R:List Nat:=[0,1,2,3]
def n12E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n12B:Bp n12T n12R n12E:=by decide +kernel
def n12zi:=(@Index.leaf SliceD [])
def n12Z:List SliceD:=n12zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok:AA n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIx n12zi n12C
def n12t:Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp:TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg:Cf n12R n12T n12E n12t 0 4 12 n12X:=AE n12B n12tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n12w:Code:=K 9 0x1c4 1024 409 [0x244793edcd2bc]
def n12d3:=F Wd 989 (Y n12w 1005 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L:Lo n12R n12T 4:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3:L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  exact AF n12B q3 (by decide +kernel)
def n13T:=0x3ce03ce03ce03ce
def n13R:List Nat:=[0,1,2,3]
def n13E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n13B:Bp n13T n13R n13E:=by decide +kernel
def n13z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n13zi:=(@Index.leaf SliceD n13z0)
def n13Z:List SliceD:=n13zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok:AA n13R n13T n13Z :=
  (show AA n13R n13T n13z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n1B n1L (by decide +kernel)) (zNil)))
def n13C:=(BC (JC 16 2 0x80))
def n13X:=cutIx n13zi n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 2 7 9 n13X:=AE n13B n13tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n13w:Code:=K 9 0x1c4 1024 409 [0x244793edcd2bc]
def n13d4:=F Wd 989 (Y n13w 1005 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 5:=by
  have f4:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 3) rfl rfl
  have q4:L n13T 4 n13d4:=(f4 n13d4 (U 2 512 [0x1]) (by decide +kernel))
  exact AF n13B q4 (by decide +kernel)
def n14T:=0x1a001a001a001a
def n14R:List Nat:=[0,1,2,3]
def n14E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n14B:Bp n14T n14R n14E:=by decide +kernel
def n14z0:List SliceD:=[(0x3333,4,[0,2,3],false)]
def n14zi:=(@Index.leaf SliceD n14z0)
def n14Z:List SliceD:=n14zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok:AA n14R n14T n14Z :=
  (show AA n14R n14T n14z0 from zCons (mkMap (m:=0x6402) n9B n9L (by decide +kernel)) (zNil))
def n14C:=(BC (JC 16 1 0x0))
def n14X:=cutIx n14zi n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp:TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg:Cf n14R n14T n14E n14t 1 3 13 n14X:=AE n14B n14tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n14w:Code:=K 9 0x1c4 1024 409 [0x244793edcd2bc]
def n14d4:=F Wd 989 (Y n14w 1005 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L:Lo n14R n14T 5:=by
  have f4:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 3) rfl rfl
  have q4:L n14T 4 n14d4:=(f4 n14d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n14B q4 (by decide +kernel)
def n15T:=0x1a5f1a001a5f1a
def n15R:List Nat:=[0,1,2,3,4]
def n15E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,8,24)]
theorem n15B:Bp n15T n15R n15E:=by decide +kernel
def n15z0:List SliceD:=[(0x55555555,4,[2,3,1,4],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,5,[0,3,2,4],false),(0x11111111,3,[2,3,4],false)]
def n15zi:=(@Index.leaf SliceD n15z0)
def n15Z:List SliceD:=n15zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok:AA n15R n15T n15Z :=
  (show AA n15R n15T n15z0 from zCons (mkMap (m:=0x84260) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x84612) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x64200) n1B n1L (by decide +kernel)) (zNil)))))
def n15C:=(BC (JC 32 4 0xc4100))
def n15X:=cutIx n15zi n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[1,3,4,8,9,10,11,12,14,17,19,20],[0,2,5,6,7,13,15,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp:TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg:Cf n15R n15T n15E n15t 4 12 20 n15X:=AE n15B n15tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n15w:Code:=K 11 0x724 1024 409 [0xcd2bc911e4fb79a]
def n15h:Code:=K 9 0x170 8 1365 [0x1622]
def n15d6:=F Wd 989 (Y n15w 1005 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L:Lo n15R n15T 7:=by
  have f6:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 5) rfl rfl
  have q6:L n15T 6 n15d6:=(f6 n15d6 (Y n15h 4 4 [0x3ffffffffffc0e6]) (by decide +kernel))
  exact AF n15B q6 (by decide +kernel)
def n16T:=0xaee0aee0aee0aee
def n16R:List Nat:=[0,1,2,3]
def n16E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n16B:Bp n16T n16R n16E:=by decide +kernel
def n16zi:=(@Index.leaf SliceD [])
def n16Z:List SliceD:=n16zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok:AA n16R n16T n16Z :=
  zNil
def n16C:=(BC [])
def n16X:=cutIx n16zi n16C
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp:TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg:Cf n16R n16T n16E n16t 0 8 8 n16X:=AE n16B n16tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n16w:Code:=K 9 0x1c4 1024 409 [0x244793edcd2bc]
def n16d3:=F Wd 989 (Y n16w 1005 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L:Lo n16R n16T 4:=by
  have f3:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 2) rfl rfl
  have q3:L n16T 3 n16d3:=(f3 n16d3 (U 2 512 []) (by decide +kernel))
  exact AF n16B q3 (by decide +kernel)
def n17T:=0x2ee02ee02ee02ee
def n17R:List Nat:=[0,1,2,3]
def n17E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n17B:Bp n17T n17R n17E:=by decide +kernel
def n17zi:=(@Index.leaf SliceD [])
def n17Z:List SliceD:=n17zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:AA n17R n17T n17Z :=
  zNil
def n17C:=(BC [])
def n17X:=cutIx n17zi n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 0 7 9 n17X:=AE n17B n17tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n17w:Code:=K 9 0x1c4 1024 409 [0x244793edcd2bc]
def n17d3:=F Wd 989 (Y n17w 1005 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 4:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3:L n17T 3 n17d3:=(f3 n17d3 (U 2 512 []) (by decide +kernel))
  exact AF n17B q3 (by decide +kernel)
def n18T:=0xfaaee000faaee
def n18R:List Nat:=[0,1,2,3,4]
def n18E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,16,20),(3,2,10),(4,0,16)]
theorem n18B:Bp n18T n18R n18E:=by decide +kernel
def n18z0:List SliceD:=[(0x55555555,4,[1,4,2,3],false),(0x33333333,4,[2,4,3,0],false),(0xcccccccc,4,[3,0,2,4],false),(0xf0f0f0f,4,[0,4,1,3],true),(0xff00ff,4,[0,4,1,2],true)]
def n18zi:=(@Index.leaf SliceD n18z0)
def n18Z:List SliceD:=n18zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok:AA n18R n18T n18Z :=
  (show AA n18R n18T n18z0 from zCons (mkMap (m:=0x48620) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x56309) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x83614) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x49063) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x40963) n5B n5L (by decide +kernel)) (zNil))))))
def n18C:=(BC (JC 64 5 0x20610200))
def n18X:=cutIx n18zi n18C
def n18t:Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[[]],[1,2,3,5,6,7,9,11,13,15,16,17,18,19],[0,4,8,10,12,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp:TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg:Cf n18R n18T n18E n18t 5 14 18 n18X:=AE n18B n18tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n18w:Code:=K 17 0x1cc98 1024 409 [0x334913edf77c42b6bc7939a]
def n18d4:=F Wd 989 (Y n18w 1005 1024 [0x64f9a9da1])
def n18x4:=(B n18d4)
def n18d5:=F Wd 989 (Y n18w 1005 1024 [0x4f9a])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L:Lo n18R n18T 6:=by
  have f4:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 3) rfl rfl
  have q4:L n18T 4 n18d4:=(f4 n18d4 (U 2 512 []) (by decide +kernel))
  have e4:2 = n18d4.length:=by decide +kernel
  have f5:=S n18cfg (nx:=n18x4) q4 e4 rfl
  have q5:L n18T 5 n18d5:=(f5 n18d5 (U 8 170 [0xae428a180]) (by decide +kernel))
  exact AF n18B q5 (by decide +kernel)
def n19T:=0x1ee01ee01ee01ee
def n19R:List Nat:=[0,1,2,3]
def n19E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n19B:Bp n19T n19R n19E:=by decide +kernel
def n19z0:List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n19zi:=(@Index.leaf SliceD n19z0)
def n19Z:List SliceD:=n19zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok:AA n19R n19T n19Z :=
  (show AA n19R n19T n19z0 from zCons (mkMap (m:=0x6042) n7B n7L (by decide +kernel)) (zNil))
def n19C:=(BC (JC 16 4 0x2312212110))
def n19X:=cutIx n19zi n19C
def n19t:Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp:TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg:Cf n19R n19T n19E n19t 4 7 9 n19X:=AE n19B n19tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n19w:Code:=K 9 0x1c4 1024 409 [0x244793edcd2bc]
def n19d4:=F Wd 989 (Y n19w 1005 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L:Lo n19R n19T 5:=by
  have f4:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 3) rfl rfl
  have q4:L n19T 4 n19d4:=(f4 n19d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n19B q4 (by decide +kernel)
def n20T:=0x256025602560256
def n20R:List Nat:=[0,1,2,3]
def n20E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n20B:Bp n20T n20R n20E:=by decide +kernel
def n20z0:List SliceD:=[(0xff,4,[1,2,0],false)]
def n20zi:=(@Index.leaf SliceD n20z0)
def n20Z:List SliceD:=n20zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok:AA n20R n20T n20Z :=
  (show AA n20R n20T n20z0 from zCons (mkMap (m:=0x426) n7B n7L (by decide +kernel)) (zNil))
def n20C:=(BC (JC 16 1 0x0))
def n20X:=cutIx n20zi n20C
def n20t:Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp:TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg:Cf n20R n20T n20E n20t 1 5 11 n20X:=AE n20B n20tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n20w:Code:=K 9 0x1c4 1024 409 [0x244793edcd2bc]
def n20d4:=F Wd 989 (Y n20w 1005 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L:Lo n20R n20T 5:=by
  have f4:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 3) rfl rfl
  have q4:L n20T 4 n20d4:=(f4 n20d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n20B q4 (by decide +kernel)
def n21T:=0x7f207f207f207f2
def n21R:List Nat:=[0,1,2,3]
def n21E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n21B:Bp n21T n21R n21E:=by decide +kernel
def n21z0:List SliceD:=[(0xaaaa,3,[1,2,3],false),(0x3333,4,[3,0,2],true),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false)]
def n21zi:=(@Index.leaf SliceD n21z0)
def n21Z:List SliceD:=n21zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok:AA n21R n21T n21Z :=
  (show AA n21R n21T n21z0 from zCons (mkMap (m:=0x6431) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6214) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n1B n1L (by decide +kernel)) (zNil)))))
def n21C:=(BC (JC 32 10 0x30891238b511ca0469464b0a32900))
def n21X:=cutIx n21zi n21C
def n21t:Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp:TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg:Cf n21R n21T n21E n21t 10 8 8 n21X:=AE n21B n21tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n21w:Code:=K 31 0x77262c98 1024 409 [0x913dee271a6fca5143e0cd33cb888dfb5e4f76bc]
def n21h:Code:=K 9 0x1c4 16 1024 [0x91a5]
def n21d3:=F Wd 989 (Y n21w 1005 1024 [0xe4693e591a4f1])
def n21x3:=(B n21d3)
def n21d4:=F Wd 989 (Y n21w 1005 1024 [0xdace9ba7ca9f16a9f66a9fba7d154f93])
def n21x4:=(B n21d4)
def n21d5:=F Wd 989 (Y n21w 1005 1024 [0xd3e])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L:Lo n21R n21T 6:=by
  have f3:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 2) rfl rfl
  have q3:L n21T 3 n21d3:=(f3 n21d3 (U 8 170 [0x34d]) (by decide +kernel))
  have e3:4 = n21d3.length:=by decide +kernel
  have f4:=S n21cfg (nx:=n21x3) q3 e3 rfl
  have q4:L n21T 4 n21d4:=(f4 n21d4 (U 16 128 [0x90099599ab0051051cd511]) (by decide +kernel))
  have e4:7 = n21d4.length:=by decide +kernel
  have f5:=S n21cfg (nx:=n21x4) q4 e4 rfl
  have q5:L n21T 5 n21d5:=(f5 n21d5 (Y n21h 10 32 [0xb66f9aaa82faaeebb25d0bb055]) (by decide +kernel))
  exact AF n21B q5 (by decide +kernel)
def n22T:=0xf7772000f7772
def n22R:List Nat:=[0,1,2,3,4]
def n22E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
theorem n22B:Bp n22T n22R n22E:=by decide +kernel
def n22z0:List SliceD:=[(0x11111111,4,[2,3,4],false),(0xaaaaaaaa,4,[2,4,3,1],false),(0x33333333,5,[2,3,0,4],true),(0xcccccccc,5,[4,2,3,0],false),(0xf0f0f0f,6,[0,1,4,3],false),(0xffff,4,[2,0,3,1],true),(0xa0a0a0a,3,[1,4,3],false),(0xaa00aa,3,[1,4,2],false)]
def n22z1:List SliceD:=[(0x3030303,4,[4,0,3],true),(0x330033,4,[4,0,2],true)]
def n22zi:=(@Index.branch SliceD 8 (@Index.leaf SliceD n22z0) (@Index.leaf SliceD n22z1))
def n22Z:List SliceD:=n22zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok:AA n22R n22T n22Z :=
  (zAppend (show AA n22R n22T n22z0 from zCons (mkMap (m:=0x64200) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x56381) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x94206) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x26418) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x6394) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x46031) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x40631) n1B n1L (by decide +kernel)) (zNil))))))))) (show AA n22R n22T n22z1 from zCons (mkMap (m:=0x27004) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x20704) n0B n0L (by decide +kernel)) (zNil))))
def n22C:=(BC (JC 128 11 0x12203860a1050a03040400))
def n22X:=cutIx n22zi n22C
def n22t:Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[1,4,5,6,8,9,10,12,13,14,16,17,18,19],[0,2,3,7,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp:TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg:Cf n22R n22T n22E n22t 11 14 18 n22X:=AE n22B n22tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n22w:Code:=K 11 0x724 1024 409 [0xcd2bc911e4fb79a]
def n22h:Code:=K 21 0x1f8514 16 1024 [0x61983ba4027]
def n22d6:=F Wd 989 (Y n22w 1005 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L:Lo n22R n22T 7:=by
  have f6:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 5) rfl rfl
  have q6:L n22T 6 n22d6:=(f6 n22d6 (Y n22h 11 16 [0x55555551bde24bbaaaaaa97ff7777000bb924]) (by decide +kernel))
  exact AF n22B q6 (by decide +kernel)
def n23T:=0x1798179817981798
def n23R:List Nat:=[0,1,2,3]
def n23E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n23B:Bp n23T n23R n23E:=by decide +kernel
def n23z0:List SliceD:=[(0x5555,3,[3,2,1],false),(0xaaaa,4,[1,2,3],false),(0x3333,3,[3,2,0],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],true),(0xf0f0,4,[0,3,1],false),(0xff,4,[1,2,0],false),(0xff00,4,[1,2,0],true)]
def n23zi:=(@Index.leaf SliceD n23z0)
def n23Z:List SliceD:=n23zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok:AA n23R n23T n23Z :=
  (show AA n23R n23T n23z0 from zCons (mkMap (m:=0x2460) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2406) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6053) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x4163) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x527) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1427) n3B n3L (by decide +kernel)) (zNil)))))))))
def n23C:=(IC 13 (BC (JC 32 13 0x47944cb511e91f2439c4085288947491a500)) (BC (JC 64 15 0x3821c517123c7047a51296244a882922a6823848a120860)))
def n23X:=cutIx n23zi n23C
def n23t:Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[[],[0]],[3,4,7,8,9,10,12],[0,1,2,5,6,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp:TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg:Cf n23R n23T n23E n23t 28 7 9 n23X:=AE n23B n23tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n23w:Code:=K 129 0x1dde4c9c93c993926d18b7264e466e590 1024 409 [0x334641966117b5d51e46918404e9388a426be2bd27b9b2378b206719bd3fcf4398e02676569af64088d9bf89a38eef82bcfb770c9a356fd825e06c143e1d4b1a297df911e4f7b54670d88ee3a8c21ba23dd]
def n23h:Code:=K 17 0x1c998 32 819 [0xde6cf10dcc0]
def n23d2:=F Wd 989 ((U 1024 51 [0x352bda88]).take 3)
def n23x2:=(B n23d2)
def n23d3:=F Wd 989 (Y n23w 1005 1024 [0x1e9f3ce1ba40c73c8679340c6933df5e7cca79ebaf291a763e64c624091a769232e591])
def n23x3:=(B n23d3)
def n23d4:=F Wd 989 (Y n23w 1005 1024 [0xa158f72e58f5281f52b3d5ede7cd768c7b973622fdccb1ee4cd8f46ec2772a58f7281f628aa0b92af3d2779d768c88f72a6c7b91363d26258f49dc48c919109,0xf0fe743ee32631b83e85165c9a763dc9db1f3cb3d277923dcadb1d387f3cb387e902c720e4d3bcf964a48f7b36c7b96b63dc95b1ed4a96c7b52b4c7b90b63e3,0x43f686687df587d9db21f670c87d75ecf74499cf74399cf74339cf74119c69dabcf7409943dc9bec88be3ace7dd2b1ee4dbe47b933b91ee4cbe47cc24f8f4,0x3d3e61f80e43f7ce43e1b0fdad9])
def n23x4:=(B n23d4)
def n23d5:=F Wd 989 (Y n23w 1005 1024 [0x11ee4cb1ee54b04fd0fdc783e9ad541e932cf72ef3e48f3dcaa111ee44b1d3ee0fbad6b3dcb4ea63d2659ee5de7b954891da6e0fb8d6b3dc91e5c88e7b913d909,0x1c1f75ad058f7266323dc995c8f499f30c9c6fa46ff1f9d0fdc7967b82fb1ee5de48f967e3ee5da48f46e59ee417a63d42b1e88717ee59ee4539eaef3dc945ca3,0x1f987d9590e8b90fa7d1a1f4b643e8e3093f43f719365dab43dc9cbc8f7272723dc9563dc9c3c827c7b4dc8a47bb3dca563dc9bbc8f726d323a7d])
def n23x5:=(B n23d5)
def n23d6:=F Wd 989 (Y n23w 1005 1024 [0x49f18be1fa343ee30fa4c87b9148f720b1ee5d8f72d31ee48c7b9541ee4447b954c7b9448f7209])
def n23x6:=(B n23d6)
def n23d7:=F Wd 989 ((U 1024 51 [0xcd2bc911e4]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L:Lo n23R n23T 8:=by
  have f2:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 1) rfl rfl
  have q2:L n23T 2 n23d2:=(f2 n23d2 (U 16 128 [0xd]) (by decide +kernel))
  have e2:1 = n23d2.length:=by decide +kernel
  have f3:=S n23cfg (nx:=n23x2) q2 e2 rfl
  have q3:L n23T 3 n23d3:=(f3 n23d3 (U 32 102 [0x378de35ade378d]) (by decide +kernel))
  have e3:13 = n23d3.length:=by decide +kernel
  have f4:=S n23cfg (nx:=n23x3) q3 e3 rfl
  have q4:L n23T 4 n23d4:=(f4 n23d4 (Y n23h 28 64 [0xe5ffe12505ff7898a1bec20a37e87ffefbe27723f33ffff03f2bfc51fbee5733fd075bcff0fbfdf70391fef399baff9581f9396ce3cd7fdb67f93c2d7568ee3,0x3434d4efe771bb0b]) (by decide +kernel))
  have e4:68 = n23d4.length:=by decide +kernel
  have f5:=S n23cfg (nx:=n23x4) q4 e4 rfl
  have q5:L n23T 5 n23d5:=(f5 n23d5 (Y n23h 28 256 [0x48c54c7f99c00079e666fffe2a123327dda024128c7c41a33b8eb586951d7f0a94e8a50ee4285923eca17c9641d1c797ef4bdd1c792b52fedaceeebafc958de,0x2814be1132d1ffe84eff099e004ed06247ec29373092b99768cbc2fb85a6094bfe50dc4889ab34b10b65644ee7c842192d83838f090bf6d27a5fa225f1cbf123,0xf42688ffe3132726d227fc102a6c6db183e925b6e49249249398916b489252af3febec3ee4b9cb3b7e5cfb28ea8c10bffa5fedcad93fffff5d0df5cb19cabc13,0xacb47e36c88800e856d386f6119f3c607e8afee1718ff8049fff1c00403f601bb4074a144104087fffffffff08876d01bb43d6880038672ffe303c7ff074c1e3,0x9249381c18273333f1b60092492263ad21a2b492492e8fd84760ed9d3092d19846cd15b46f611125a040617d8e78d100051048682f6173e477801eb5f7d10012,0x276dc9276dbf7761358717b6c0923f7661398717c6c012465a38db6e49006db20cb4727f27ed806d8343196fe2da3a123641e5da1b59ca826d8e07272d1fffc7,0xaec4c8f348affea2ffcccccccc492492492b766962db9b6e848b6d72609b6dfb024ab48ddb505b73ec309cb7db7fb6e7db10916e62b73e353cb720eac91f35b,0x76d8a14db6c8821b6d82042db6db76dadb7641042db6d249fffb6dfff249472f3dcc93f6db6db7fe96dbffe84a5bb2e60d1489fc756acbb9ba4349103]) (by decide +kernel))
  have e5:64 = n23d5.length:=by decide +kernel
  have f6:=S n23cfg (nx:=n23x5) q5 e5 rfl
  have q6:L n23T 6 n23d6:=(f6 n23d6 (Y n23h 28 256 [0x84335176db68a7883b6fc5f6db6db9fff6dcfff61642c8d913bffb63ddb4db53ddb55b475db6db6d1e638c818fbaadb6a082085b65dfb6d5a7adb641db4db72d,0x492c65041040a2493868a48e48c4924a0326fcccccc5d7999852f6dbe0ebcccc697b6dda19432b654fedb6897b63b6497b65b6db6246b8c9992bdb6410eb6dfa,0x1ccca4924924e66638b24670cdd924e13c938924945649449297fffc9279fffe62c799a3337ff357f924993326f3ffd65dfffe492519925124a190b2e65ac9249,0x57da43477ffe821fffd26c6823d633d17ffff707f83f8dc15322684cf9942864ca17d68820e4d047ac24251194b0f1d1505e21dbe74ce5e0b6f21b3f7d12449c,0x49df5998dacb5aa33e656c8daab5469549624b24b9249249252492492449251194b33139e6666619b6569ae1de65b52410410cccf986ccc6f7841cccb6fff9bb,0x1c346cce61c434adb6d492492492a92cdb6cacf6c8e1b035871acd9a3b6da31e8b78d5edb74924924974924b6b6edbfb999999ff967ffecef9cccccccffab3fff,0x36edadb6df86db6c93b6db1cf36dd5b6d5276db539e6dbb732e6aad09db75b6df6db86db6c8bb6d]) (by decide +kernel))
  have e6:15 = n23d6.length:=by decide +kernel
  have f7:=S n23cfg (nx:=n23x6) q6 e6 rfl
  have q7:L n23T 7 n23d7:=(f7 n23d7 (U 64 85 [0x7ddaa78abe3486ddf3c5ca65c1ea24be09a3]) (by decide +kernel))
  exact AF n23B q7 (by decide +kernel)
def n24T:=0x7e607e607e607e6
def n24R:List Nat:=[0,1,2,3]
def n24E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem n24B:Bp n24T n24R n24E:=by decide +kernel
def n24z0:List SliceD:=[(0x5555,3,[1,3,2],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xcccc,3,[0,2,3],false),(0xf0f,4,[1,3,0],true),(0xff,4,[0,2,1],true)]
def n24zi:=(@Index.leaf SliceD n24z0)
def n24Z:List SliceD:=n24zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok:AA n24R n24T n24Z :=
  (show AA n24R n24T n24z0 from zCons (mkMap (m:=0x4620) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6413) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4027) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x463) n0B n0L (by decide +kernel)) (zNil)))))))
def n24C:=(BC (JC 64 8 0x22a6845860610200))
def n24X:=cutIx n24zi n24C
def n24t:Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[[],[0]],[1,2,5,6,7,8,9,10],[0,3,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp:TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg:Cf n24R n24T n24E n24t 8 8 8 n24X:=AE n24B n24tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n24w:Code:=K 63 0x73c6991f93191e48 1024 409 [0xcd2bccf31af8190fb789dc354d133e912d5b29232a0a31d3dff7b65bd8d8f74a92346814288f85e4]
def n24h:Code:=K 13 0x1d24 16 1024 [0x1234680]
def n24d3:=F Wd 989 (Y n24w 1005 1024 [0x3e67441590bd23c5c83cbbd6c])
def n24x3:=(B n24d3)
def n24d4:=F Wd 989 (Y n24w 1005 1024 [0x1f5a949149ef6f99bff37be642ee9b65ec6abbac8cbb7b23c5d91b92dd9ddd0b8bb2172ec8b17759dbb378c])
def n24x4:=(B n24d4)
def n24d5:=F Wd 989 (Y n24w 1005 1024 [0x2548b76f759ddd085d91aaec81976438bb20c])
def n24x5:=(B n24d5)
def n24d6:=F Wd 989 ((U 1024 51 [0xcd2bc911e4]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L:Lo n24R n24T 7:=by
  have f3:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 2) rfl rfl
  have q3:L n24T 3 n24d3:=(f3 n24d3 (U 2 512 []) (by decide +kernel))
  have e3:5 = n24d3.length:=by decide +kernel
  have f4:=S n24cfg (nx:=n24x3) q3 e3 rfl
  have q4:L n24T 4 n24d4:=(f4 n24d4 (U 16 128 [0xa49414c810c1014a406b44608]) (by decide +kernel))
  have e4:19 = n24d4.length:=by decide +kernel
  have f5:=S n24cfg (nx:=n24x4) q4 e4 rfl
  have q5:L n24T 5 n24d5:=(f5 n24d5 (Y n24h 8 64 [0x1e6dfcb72ee40ffb26fff2f46fcab9e75ebf18197bbb13acb4a25aed3af9198a2d1c06e311affb23114563976686d400c8906a5e0fecccb48013111fd148b3309,0x6d24d24ecef9c042e7dfdf6d3feffe1]) (by decide +kernel))
  have e5:8 = n24d5.length:=by decide +kernel
  have f6:=S n24cfg (nx:=n24x5) q5 e5 rfl
  have q6:L n24T 6 n24d6:=(f6 n24d6 (U 32 102 [0x311e6342c6246a4321c6225a49298b]) (by decide +kernel))
  exact AF n24B q6 (by decide +kernel)
def n25T:=0x1aa01aa01aa01aa
def n25R:List Nat:=[0,1,2,3]
def n25E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n25B:Bp n25T n25R n25E:=by decide +kernel
def n25z0:List SliceD:=[(0x3333,4,[0,2,3],false)]
def n25zi:=(@Index.leaf SliceD n25z0)
def n25Z:List SliceD:=n25zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok:AA n25R n25T n25Z :=
  (show AA n25R n25T n25z0 from zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zNil))
def n25C:=(BC (JC 16 1 0x0))
def n25X:=cutIx n25zi n25C
def n25t:Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp:TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg:Cf n25R n25T n25E n25t 1 5 11 n25X:=AE n25B n25tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n25w:Code:=K 9 0x1c4 1024 409 [0x244793edcd2bc]
def n25d4:=F Wd 989 (Y n25w 1005 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L:Lo n25R n25T 5:=by
  have f4:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 3) rfl rfl
  have q4:L n25T 4 n25d4:=(f4 n25d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n25B q4 (by decide +kernel)
def n26T:=0x11bf0ca011bf0ca
def n26R:List Nat:=[0,1,2,3,4]
def n26E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,0,16)]
theorem n26B:Bp n26T n26R n26E:=by decide +kernel
def n26z0:List SliceD:=[(0x55555555,6,[3,4,2,1],false),(0xaaaaaaaa,5,[1,2,4,3],false),(0x33333333,8,[2,3,0,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,4,[4,0,1,3],false),(0xf0f0f0f0,5,[1,3,0,4],false),(0xff00ff,7,[1,4,0,2],true),(0xff00ff00,5,[2,0,1,4],false)]
def n26z1:List SliceD:=[(0xffff,5,[0,3,1,2],true),(0xffff0000,6,[1,0,2,3],false),(0x11111111,4,[2,3,4],true),(0x22222222,4,[2,4,3],false),(0x88888888,3,[3,2,4],false),(0x50505050,4,[1,3,4],false),(0x550055,4,[4,2,1],false),(0x55005500,4,[2,1,4],false)]
def n26z2:List SliceD:=[(0xaaaa,4,[3,1,2],true),(0x3030303,3,[4,0,3],false),(0x30303030,4,[3,0,4],false),(0x330033,3,[4,0,2],false),(0xcc00cc,3,[0,2,4],false),(0x33003300,4,[2,0,4],false),(0x3333,4,[3,0,2],false),(0x33330000,4,[2,3,0],true)]
def n26z3:List SliceD:=[(0xf000f0,4,[1,0,4],false),(0xf0f0000,3,[1,0,3],false),(0xff,3,[0,2,1],true),(0xff0000,3,[1,0,2],false)]
def n26zi:=(@Index.branch SliceD 16 (@Index.branch SliceD 8 (@Index.leaf SliceD n26z0) (@Index.leaf SliceD n26z1)) (@Index.branch SliceD 8 (@Index.leaf SliceD n26z2) (@Index.leaf SliceD n26z3)))
def n26Z:List SliceD:=n26zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok:AA n26R n26T n26Z :=
  (zAppend (zAppend (show AA n26R n26T n26z0 from zCons (mkMap (m:=0x42780) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x68521) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x84206) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x28064) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x84126) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x40936) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x81264) n25B n25L (by decide +kernel)) (zNil))))))))) (show AA n26R n26T n26z1 from zCons (mkMap (m:=0x4863) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x18634) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x65300) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x46301) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x63411) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64120) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x20560) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x61240) n0B n0L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n26R n26T n26z2 from zCons (mkMap (m:=0x2641) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x26004) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x62104) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x20604) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x60412) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x61204) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2705) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x14207) n3B n3L (by decide +kernel)) (zNil))))))))) (show AA n26R n26T n26z3 from zCons (mkMap (m:=0x60124) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x16034) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x463) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x10634) n1B n1L (by decide +kernel)) (zNil)))))))
def n26C:=(IC 75 (IC 27 (IC 16 (BC (JC 16 16 0x8f4528a2326614116a14216514514612312114014314414710)) (BC (JC 16 11 0x419239449469889232201641814624047245402))) (IC 16 (BC (JC 32 16 0x806994133c9ae2431698c022c906300cb2618a3c58a2cb1826b930451630)) (IC 16 (BC (JC 32 16 0x6960923b14a258a4828f2874194123c915a24c716a8a1c5022d68f2678b4450a2451)) (BC (JC 32 16 0x476092132c9150e4d68ec534562923a0c9a1164868b26b43920b2c9a21d066d08326047922b0ca298a4d6c52))))) (IC 36 (IC 14 (BC (JC 64 14 0x47a605a2a45a5a296ba68818692249a48526b2249ac852826849891d2)) (IC 12 (BC (JC 64 12 0x4667caa6391b38964c9af18c45c917164c6391b28967c99f146c70)) (BC (JC 64 10 0x68e5af98923ea388fa64e62593a21e48f967e78)))) (IC 15 (BC (JC 128 15 0x4326051a522c965928d259a4b4c9910ec308860b5c162824505860c0)) (IC 16 (BC (JC 256 16 0x882181478180782171237170686020592259582351225150)) (BC (JC 256 16 0xd8d0c847c1c0b846b123b1b047a9a8a0982191479190))))))
def n26X:=cutIx n26zi n26C
def n26t:Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[[]],[1,3,6,7,12,13,14,15,16,17,19,20,24],[0,2,4,5,8,9,10,11,18,21,22,23,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp:TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg:Cf n26R n26T n26E n26t 158 13 19 n26X:=AE n26B n26tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n26w:Code:=K 129 0x1da764e474273e4c6c9c993e4c64e15b0 1024 409 [0x39af7bdff81eddc2ecba6caa71d073cadd965115b62f8950cd2bcf75e4d5b0e4b88d1d050e246cd634dcf309c1afeb3ac8ae2b3a21f15b1634b0fa1e452f43c4a42826990f2a5afa9244fb71a08bd6d3fe1]
def n26h:Code:=K 65 0x1fa268edb051a9b84 256 512 [0x939b9c6576816f952b8a539d9291104b518d9e52598500891b86163b7e84988e99]
def n26j:Code:=K 135 0x7ea4d1785939ab13e07ea31b0e1d4a6594 512 455 [0x32c7a4b1f8b94d148e3f43a1851494762b1694c8c572d8843e312093a44203b44c664d284214a230d4dcb9264b4323502163b4ae549c42c6933124f1bcb3224e802391b89a6229219206d2b2c]
def n26g:Nat × PackedIx:=PX 256 35 65536 128 [0x866552521685858a00859c9c9d9d85168a00008a9b9b3b3b848459599898160000168d8d86862b2b95956f6f5353656593931b1b767616168181999989898e8e8a8a00008585]
def n26d4:=F Wd 989 ((U 1024 51 [0x39adc2bca2056]).take 5)
def n26x4:=(B n26d4)
def n26d5:=F Wd 989 (Y n26w 1005 1024 [0x20ff54ce7df664a31bbd301553ef4ce6e7477a62cb1d45466fd31b58dfa338883ee42963977325b5dcc7907abbd30a9bfb331ac7dcce7a965d606c5b303dad0,0x7fd57a33bd3c7bfaa])
def n26x5:=(B n26d5)
def n26d6:=F Wd 989 (Y n26w 1005 1024 [0x3cc0f52d77a6309d1de98c21c77a5b883f8ef4f1d7fe91aaa82ccc97ef4e36e98df2d93a0b819590a63574c6441efd8cc5ba60675be636d6e98c1eadd3035ad0,0x61311de99cf7e988b74852bf4c441efd32e475dcc69ef83d303daef4ce7bf5e8cafd339b6e90a307abbd31ac7de99cd65debd17ef28cdfa673dd214afd31107b,0x12fd1999bf4c6a9efd316d8dfa63cb7e98cb0407dc9d35d2137177a5b7e960ce5de9e363e63bd2dc466477a6498c48ea4ba428c5ac77a606c5de90a314f1de952,0x6accbf4946bf718838aaff1114a2abff54855fa5fa69d8accbde9d7e9a622bf4d1f11bbd31aa7dee066fd339efea91f214c645debd19bf4ce625de98b3477955,0x1e4ed7ee064bb93a78fb98c1c85c2bf595593b333bf59454a77354c0577354ce7de547a6bf485c7bf6c78afe7705fe12297ee2f05fa2a2f90])
def n26x6:=(B n26d6)
def n26d7:=F Wd 989 (Y n26w 1005 1024 [0x1ef70337e90a36fd303df31b52d77a6308d1de98c20c77a6306f1dcd5318308ee691f2741ee0636fd3184b74c60f7e98d75ba6314f7e98c75bf4c6d5bf4c65ad0,0x1ef4c662ee4e99bf4851b7e981efd32e8ebbd318848ef4c61f63bd3187c8ef6944bf4a946d97707a0f818db5dcd034bd25fa428dbf4c60f7e98d75abbd3186a8,0xf7a632ab1de98caa477274bf70337cd23e4283d5992e90a36fd319107de98ca7477a632711dee066d43d31aebbd31ae5de96e2ef4c62ca3bd318b08ea428c53,0x6b3247a48f9a47f868a42afd3d3afd34cc57e9529bf4c84237e990646fd32008dfa63f91bf4ce6dde98e9c77274bf7031a7de98c8bbdc0cdfa428c25de98df2,0xeb500ff40e401d540fa5c03e8300f9fc03ca81f39807ce2296a1ee05fb89c17ebd17ef28bf85ef05fab32fa3b332fda517e8ccbf6be835fa7155fa5155fa6ad8,0x1e4ee0677a673ef4c96fd3c7be8e01f9980697340fc3403a3e6b8180197260e6307])
def n26x7:=(B n26d7)
def n26d8:=F Wd 989 (Y n26w 1005 1024 [0x2a08cc91e9707340e4e97ee06bf4851bbd319a7de98c25de98c1f7a635d77a6314fbd318ebbd31b65de98dabbd3196bbd31b43bd318188])
def n26x8:=(B n26d8)
def n26d9:=F Wd 989 (Y n26w 1005 1024 [0x1f4c6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L:Lo n26R n26T 10:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4:L n26T 4 n26d4:=(f4 n26d4 (U 2 512 []) (by decide +kernel))
  have e4:1 = n26d4.length:=by decide +kernel
  have f5:=S n26cfg (nx:=n26x4) q4 e4 rfl
  have q5:L n26T 5 n26d5:=(f5 n26d5 (Y n26h 158 256 [0x5f86671ce739cfb09271a29b53bd69554f24968a28f9eacf570e7ce999ce679d]) (by decide +kernel))
  have e5:19 = n26d5.length:=by decide +kernel
  have f6:=S n26cfg (nx:=n26x5) q5 e5 rfl
  have q6:L n26T 6 n26d6:=(f6 n26d6 (G 268 n26g (Y n26j 158 512 [0x54a5411db1ce3c7efdf95e1ada9f2d6b6f2bb7a5cb98e73c95cd86a6f8fef99f3f73d76eed4f16b5b52d397985cd7b9f59a4ca668c3e9a5a1da1dfd46505a6d0,0xd15a5af5777d14b97a0eb619fac0576ab4f8b494ebd576971f93cff3733678455154083bfb1b9981e19f9d7a11440c5914f91c7e318d54f1db1cf69e24a522a,0x266600d776acd5ed0a8f3f3669f279f3bd26fc30034acd0a8f3f36459c3264a665f5dad37cead5e37f6b32651a4a7768a52949cbf9f9971157953630196bd903,0x1c5715bb98e7b9f17d9a4c3e2bcbb1eba73731be26b260e2b8a995b9cf2aceb444ca5f316a4075cbb56ebabfaf05a61dda98a8a72bbb8f04cbe9ad146423ffd05,0xe12950135cabc3d9b366cb5866f8cf627d3f7d6f625f99f561f49b0284b6a0cb565116faeed1dae6bc479f9a0610f9b140564cdce7b3f56e739d9d5944c460c3,0x537d505ca0f3e44f407bbd9b3bbb5491df2739f86d571c2228686a420af7bdef7bdfeef74f16e7e294a5514a5295b9cf2a52ba67f8c6e769294a9545ca528e71,0x14f96e7eb7aa8b94a3d154f1c62bec618f2f2f2f37b366cd997f507d997a791c987f3b02b8fca22ab494d2fd5a39579391be73c0cc37b3674fd7c4f3e29f4aed,0x1733044d6e6fcebf9d76a2a99155cdcdcdcfcff6be756c53597a39a391e5573737373f32e5ec7e67fce95dad6ee35ddddddc0252d6b7f22eda4f20d6ddc210678,0x5a4a53caa6bbbbbb6b5ad6a375db49e5dddddda5375dad6b9b9b9b9f99facc99430b30c0176d1ca5295b993264c5cd2ee6e6e6e7e75cbd1ca2ae6e6e6e7e75f5,0x26bbbbbbbbbdc8fd29d757a4be9f4683f5c1faebfd76b5a2a72aea62aed40cafe9f11be03a88c2ca322d321068de2e503f2f2af2ecf735ff3930c79bb733264c,0x1150dea9239999305b195caa639b58c655c4ca9131036018c03fd5c45b0ce2df9b0ffa5f381ac0952476e66ccf3c283372b499b3674bf2a078d777fb741b9eeee,0xf59dcec81ee73b3bfe8102057edd845515417f2af3bdef9a3cd9039f668cdfbf95791c71f9a3cd997b4647d99fbb304b7eb2f7bdb2ed1e7e68d4ec2acbe4e066,0xe1a94970f8f9e3c7b0f19590362b0bcd1e68e50447e7f6a8078a818cbe4fe8b02145145fef2d01d75d6e66e59ef7bde9ce79f145fef2c28ad5e594a579a3cd9,0x294a54a5294a3b18c6318c22bdef7b67fe41e68f34592dfbe5b0f0f0f0d294a7cd1e68ff739df33e3f38adf8ab5ad6f9a3cd0a82e507e7977678cf9ffb45bfc3,0x16cbbf55647a0fe019fab232bb5ad3ad5445cbb9b9b9b9b5ad7330b972e15f3a088b913a52f75cfe5ae4bf9971f91169294a525baebaeb5d7739ce739ce8aa529,0x32bcffc3b18c60671e7833ac9d8c33cdce78e6fdc76373372cc924924bdef7bd3cb1cfe2ec172d796dcedb2fb8c165eb231e5e6f67bb99b372c9f0defd7fbdad,0x2e664c2ee4bb92ee4bee7d6bb5214b777777623e5dcf1c97725dccc99a97924692e744a5294a52e4bb92f32639b9b9b9b93ce2e73ddddd8cc39ce69294a45ccc,0xee73b9ffc13eb70d2cac86fcce671773c])) (by decide +kernel))
  have e6:91 = n26d6.length:=by decide +kernel
  have f7:=S n26cfg (nx:=n26x6) q6 e6 rfl
  have q7:L n26T 7 n26d7:=(f7 n26d7 (G 268 n26g (Y n26j 158 512 [0x19f692f33fdfb99b3675e5a01aec9724c9afe2529fc0cc9dec4113c5b50461aec45517288abf33eceb483128d253d68e3e1f0f8b88acca9b50764510b72a6d41,0x30832c823f64a7792bb4ca12da8293e8d6aa4b944556929d688aed56157a0b494a4f5da5c458654dbe4ed7edccc66e66cd9693e5fad94f194556787b366cd9f9,0xa1a1c06f08411c16ad51da1035dfe030333335dda0aa838664ccd9b365a4a7ad1ebcc64593b0c80019aec01026bb5ad45dddd76b5ad6b5ad6dddeb081fb4210,0xee666dccd930eed775397288aa23372ac99b3666bb7bacd9b36445ae546440ce0380063b193e46b02a868768dd3c545316ff2a12a294a7efdfb38a42e28caef7,0x50ce85311ce31e4c30cd6e15dee4d8e73c886bad1cbcc2e3b6e7d63f739fb9da501347b0635bbb4d6b754294b7bbdc0cfd68d6bdd79d047ec72f30b9af73cffe,0x185f7ebaff7b5ad6cbdef75e1fb5f7b5ad6ddbc08db4a7a0fe01d76c0fd59b0635ad6b6eeecfd6c3f67bfbe3f66b6edde46d8dcabcbdef75113c6fd5d504f3215,0x9dc44e1239dd847ae5294ac6312f5e33266638e38efbd9b67bdef7bdc6317f9fde8c7e6b797294ac6317ded6b5ad6b5b7777777777cfef6b5ad6ddd806baeb0,0x4b5f22c4aed70822e9f140df116a1088b4486ee7d197bb5811aeeec638fbded238e3be823f888889e222222307fd04514517fbcb294a5295def7bd39cf3fcfef,0x11195bb5611434313dddbdd7be42a8686865d645cbc335d89d6a5b8fc8b4823e67d9d68288b98b7110aa1d06fbf153c5b19645cb16056602d062082082597924,0xb367319164ec326c596ac078fce739efbc517fbda652ccbdef7bdef7773fbefb27d1c71cbdef4efefddeff7bb5a15dfe758f1aeeeedea0c188208209777aae9f,0xee66cd9f99f4f92e08b596fc6fc65817f4fe89bb304bdeb36c8f87c3eae839577bc344c453b8ed31deb4d02ef59bdccc4fa7e40819b67fbf73366cd93d02094f,0xdf2f7bd6bf4a8102019f900f9057fd2fe414169063fc77bcab29bf2044c40fdf66d25294bccff7ee66cd9b3fcb82fd6c997446140da433c3d903e01feca40ff,0xdfe5ed22f4a529a471c71fea1c62f739ced2522b94a5294a52a56c031aebad1ad6d1a4cb63494a54a3a56f76b5ad6b506ebbbbbbbbbbbbbbefa5faff5dadbef,0x1e7f7def3fde78c79fc677bfb4a026b78311baae5e91d29cbe294e6d0410ef9fdafdad638d70fcafe9bd294a5294c71c7fdf7d76eab9785deee7bde7c7db48e3,0x18d1b4bdef7bdef6fdfe4bda5f7dede2fef3e38e38ffbc7181797979797979167d1c6f28ef7bcfefb063cff7def3f8cef7f79145bc5167d1c71c68ef461c64b4,0x1bbbbbdce739ce73d8f1ceeb2fcfd755ca52b18c7e8bd294a529ab57fbebb5b2f7bdef7bde9a08ab7a5293f58e38e3fefa7f79dfdfb4210abbdf6608e38e38e3,0x5eeb6cbc9277ab9844c02d57e4721a1aedc4764088b54a83e2222d2214caf1faebabdba0dcf7775dddafcae5bb1aed35ddddddddddb588daa5294a529ebaeba,0xbc8b77a49249241135f321a1bd882a26df6d4ef75e8576b4bb04b941f93e82bf2e088fc8b4821a4a6877414fc0576bb4ab88f1e94ea12d8f6096e7ca7bd01d17,0x5ad6dddeb2495d4455dadfebb5ad5cf5ebb5d57198c5763e3e3f5dad6b6ff0fd50f492506bb5ad6b5e924c60657a4924928949fbf64924902a865deef7bd6d97,0x16b5ad69fad0fd4e693b4208aed6b5ad6b5a8d75daef79f9f3fccfdfbfc3f68421078d7fd76b5ad69fa8e303aea28a7f1adddaebb9f5acb6baf5d75d3494a69c,0x38c617e476318bb78ec7e76202e52958c62108419c5b253b5533466791aeead5aead2aed35a865120db4208aed6ffaea8ab877a0d7777777772c21083c7ff7d7,0xddeea0b9dce7739dce771aeeef18c4a805f11c62f083bf9026569973b9cee3dffd4fd4320bcebce7e55c3bff08550d12fe1453326c364cc8a2b9dce77336c9d8,0x38c7f8bbbbbbe1d841d2b77df435ddda0e9500c1faf1e95ebbe5ca6b678838f7771aeeeeeeeec44651506b95bfcd6f33411f0f87d7b90cd0d7763f27d6bbbbbb,0x139ce7bbf7c5145b3e03a35ab75d75d6e7e1dc519705c399c3b0b12c300b17f6428c9584b74b2913103ec023b12b766ed92dcfaca52b12b77d7d7776a52946b00,0x1c0a529b24b9ce4a562fedc30a29694c5af82e1db308ca529c9b874a805f3f18c1e7605a39ce474034aae5294ac4aae08c58517680ebaead76e73ac8b739d8247,0x152958976474597b77658ce50e5164aadb1958f1f3efdf76dd2334c8d76000167f7d763e1f0fabc30f0f0f0d48587298b4a59ca1ca261cf3ffe318fce97a70e0,0x96c3ff8275316e7e318b1878b5e594a5294a52a83b1ce77a4c6318c34a52b739ce739cebd25e16e739d4a5b9f8948ae5294a5294a1fc61e858d94a529b84b94a,0x1ab55cde87287283918ef7bdee3bdef5156ff7bdef4ec1ea5294763681cf77694d5aae6bb941ac0118bbc5ddddddd5ab430063f3a56eeed074a8063686e83b18,0xb364776b413b608e73c102d32e3203a0a23b323b99b3a0f05154e5c170ff1bf705c3e96fd65e822223f33e22f492705ff82c0e59fd75d75c1444476842187796,0x1bf2b861151b8475dfbe2a19bbc1fb32b689e6572a0269ee4334611531b1cdb23ae540f1aeeeeeeeeef741b9eeeebbbbdc45e4a45ac478dfaed68b3bb7bacd9b3,0x8825ae3a492411116850d0df041597bb9f5906bb5f14b7777776273f1ee9735deaba56edea46bb561143437b905683c41c15930b6199358ca69a69a69ee66fdf,0x1c7fb9dec5f5ca80a56e741ce739d85991d8b1729864b94d72528ec22ad58421034a6782a8686868768a088888888fc9ce5b0ffe09f5b972b21bf31683104104,0x1528ec231def7bdef7bdef7739cfadfdf29494a52941d8e1d88397bd1fc4bda754a3b08c77b8fcec631deae56257fbf739cfacb9235956ab9439439439442101f,0xdd9fb9c7e540308c5dddddddddd8a29aeeeff4075d7458d7f8ec3dc17f35dd9fd75d746bbbbbbbbbbbc0e05e7f15e7832f18a5294a51d2f692f7bfe2fe253f1d,0x228cbef67831030f19c1878cfefbedd7ee809a69a69a69a7b90cf107065e319eefd399a310baf327896f3ece5de5e20e1aef89aff94a528d6016ac6e1d8fce95,0xc924921d8809a69a69a69a69ee4337efdf1f1c349924906c7b037efdf5f1aeffbefb9f90ca3f70d77df25060c410410412ef722eeeeeec446ec4445e7f17f20,0x138dfbf5d15f8075f6d75d4b576d87b149efefa0d6b5ad6dddddf0514514568c83320694a45145dbaebaebae8e739ce7e4927e5417e7017ede4924e7e43287a4,0xa37bbdc86444444444444445a4a5294b209a639253cab5d9c55dad6b5acd9b367ad777777777700739e80f406fc6fc739f957f4188208223f5a3739ce739ce7,0x59e9ce52a33013976842ad5d6fc6fd0ab54f83f6657213cce3f404d34d34d34d3dc864e79f9f3fccf9c4e37efed0820d776cc2ad5e1aff35bcca2ad5aaf759b3,0x111aed68c2104576f0fd7f3f578fd90d6b5ad6b5ad69faea8d7544f8888888888888ed08421877decc21081e5bfbef99da10134d34d34d34f7230eacbdeb2994e,0x13c623519cd467fa8c7ab8af228cfdad6b5ad6b75d4622eeeeeeeeeeeeeee5bebed507ebc3f583ff538f78fd75d7f6b5ad6b5ad6b4fd7541faead42111111111,0xab5fbe2a65e49249c17fe0a2aa4b87c0747ca7bc716470febaebaebaebaebae576d97111113888888888bdde1f29ef1ea923f8f77ae9b65e82f2211111117979,0x1be3ed1f1ff939ce73bd0694a5294a57294a529a4a54a51d777778be7ebad1ad6d1a4f051763aebf9adebbbe3494a5ad6b5ad66934fd7580d69aeeed29bbbbbbb,0x70f1f5b865d11aca2e52b65ca5294a5294a5631c52d497294a529b04b95b9e03739cef705fc51453fa4a451ca75d75d75d75d75caedd576e739d685b9c7f941f,0x1bce774916dce7b3f69362529e8550d0ce839e7e53cbf9cfdeefc7a57b541af87ebf9fabc6bbe5cad6b5ad6b5a6bb41aec4529a088888888cbb9f963f8e1d8fce,0x308421084207ff7d983fbecc11c71c71c71c71c71a25ef7bdef7bdef7a88421084214f939cffef3e48e38e38e38e38e38ed13e2222222222222997ad6ef1c58e,0xa5294a5294a5294f0f170effd01d75d7494a529fdb9ce739ce739ce796f45e94a5294a4f9f467493e3e38e38cbbdfdf7a2fbdb65daa54111111111118e31da10,0xa3fbf9debd8bbbbbbbbb8e38e38e38ffbefbbbbbbbbbbbbbbf7efde8bff0a2a016bb501fc3e7d1eaf4f8f8e38e38ffbef47f7dffaff4bdef7bdef7bdef7a6fda,0x13ffbef6f97f7d98238e38e38e38e38e35d2f7bdef7bdef7af42bf7efdf7df7e2df27e28aaa2145155e5c3f829bfbe80ebaebaebaebaeacb88888888889c446f,0xf5d75d75d75d74ba492492492492493739ce8ade8fefa492fbeed56467191ffde7c97df491c71c71c71c71c765e8222222222d268222591796a5e5b0c5145816,0x9d12b7ef9b7d618f3777b9dfa3fbee7f7d24977b1b87ff79f27e68e38e38e38e38e38ecbcbdef7bdef7bdebd4bbde9d2492492494e0a28a2ab8b878b8779680,0x3d75d0b87daed69ce739ce739ce73eb1faec7ebaed0fefbefb35d75d7fbdad6b5ad97bdef7a6dce00d4e778cf72af3f35f5ddeb59ffabb809e333c8c15434343,0x5ca2c97636c6b56be2a3fbf9fdf78a28bb35c3ffbf06dfdf6609f471c71c71c71c71c7def7bdef7bdef7bbc00a28bf8b7a39f8a28a78baa387f053ff31680eba,0x4444610840f94f7aad57badb2fb5044444444e739ce7834a5294a52a5294a5294a56e739ce79faed6b5b4bb3e1083a8b6372a991bf25ef7b776f3dc03e857728,0xd906208208223739d6c5bd8b9864b9b64add1c7a578db1b5a533d01d71ee97649597a088be0a822f7211195a952ac269da494b2c8bbb88bbdd6ea5e8222f621,0x4e739ce2739f18c598c630f1ce7c630d4afe67857294a5294a5294a56f54f577b1764ef2])) (by decide +kernel))
  have e7:110 = n26d7.length:=by decide +kernel
  have f8:=S n26cfg (nx:=n26x7) q7 e7 rfl
  have q8:L n26T 8 n26d8:=(f8 n26d8 (G 268 n26g (Y n26j 158 512 [0xa98ac51128094a4a42809a36859b41ee504408404d3821b654842144dc28511b40f575a533d0620820968d844444444761b282f62a0ba0a82eb2144188250465,0x132b8ac5615981e809a69a69d975695046ca0888abc8534c5f8541d85eb05c45417610bd0134e8232ed08284b6842c4f929cac809a69a69a685196d08589e2,0x65f9fdafd29f2696656605a9606a0c41041133e5914ab4296c5615981a589265831257c935b7fb34b02fec5a95981a831049f40fe92aa8a56e94b4fefaf8c9e2,0x1118396c236505f042d40110412105062232e0860161cc1820c410410481b9e5ef77977977977970721fb849724a92fdda4ba25817f062093e81fd255594ade2,0x44aed69cfadad77adad01865cb1a54934fa26acaf03418825780ac65e919c04ac7caf4af1ea023d8047ca7bd062177badb2ebf211116090af884444105dc4ef2,0x4edec6416b2888dacb12359062082096ba565656faf8a866492b1a5655be46d8ed8cc723ac32a88e7d91acbe3062086807406491dc873650940f619712983104,0x183183104111e405519419a5cb1644d02b20269a69a6bb6a42f8fab4a8d22387d7e546891c3e3e2381565c7e933cacddb04cc25e96ef0267131cb7809a6ba06f0,0x8820965c7685045b454116c950465803650600541651505e85411041212506222695e95e32908cd6234a67a0c410412cb888888b5c8445aa541da836505fc541,0xf36839cb6b1664e52b20d865cc0b02e4109c8567368404d34d34d34d34e0206ecd23b98b73ab8b7b376016ed6263973e5e653fc4f780e3d2bc6d8dc34a67a0c4,0x3baf4b7db7db77916f634b825b92d89a8316f81e24d1ea523f74a6830134d34d34d7406eab9a2470fb6487d5e548595f649419cc92385ae543269dfe438c32,0x4fa76f35dc04ccab23b67b639fe4f5f5f0fca98a025bb089e5511d06239c6527f7d0134d34d34d34d35cd22387db454c182fe0c07304a90b2be9a677cb4f52,0xc14ac809a69a69a69a69a368108406fdfbf7efdf5491fb2a0b63e065022c1816a567e7a9c8f729598302d4acc0d269a69a69a69ff5dad6811a0a466592b1f062,0xcaf52960268da0bc2841ab210841c2107396c94b18b6809a69a69a69a6db434ca105685533468091aee0268da0bb28437b36841885b420e92da155cc5bd8b42,0x1842c8598306cc52da107516d0860c10134d34d34d34d34350a109690ab2f7ac82])) (by decide +kernel))
  have e8:18 = n26d8.length:=by decide +kernel
  have f9:=S n26cfg (nx:=n26x8) q8 e8 rfl
  have q9:L n26T 9 n26d9:=(f9 n26d9 (U 256 64 [0xa259af59a49faea959a1ac591b1b1b1b1b1b1b1b1b1b1b1ba69eada859a0ab59a5a3aaa71b1b1b1b]) (by decide +kernel))
  exact AF n26B q9 (by decide +kernel)
def n27T:=0x16e016e016e016e
def n27R:List Nat:=[0,1,2,3]
def n27E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem n27B:Bp n27T n27R n27E:=by decide +kernel
def n27z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n27zi:=(@Index.leaf SliceD n27z0)
def n27Z:List SliceD:=n27zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok:AA n27R n27T n27Z :=
  (show AA n27R n27T n27z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x563) n0B n0L (by decide +kernel)) (zNil))))))
def n27C:=(IC 15 (BC (JC 32 15 0x11c48a2431830a2288d28e944490a50421440a3848c20)) (BC (JC 64 10 0x478512120848a181199426505945658)))
def n27X:=cutIx n27zi n27C
def n27t:Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[[],[0]],[1,2,3,5,6,8],[0,4,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp:TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg:Cf n27R n27T n27E n27t 25 6 10 n27X:=AE n27B n27tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n27w:Code:=K 129 0x1edc913d990be43a4c6fa279327262cc8 1024 409 [0x244f8223420a51b2a1c6a88fb7def869c3bb2abf67987fdff75e46fcff320a964365d1450cae8e9ea0569b89af102a8a8ae0354c9a649524b7e5c96ed75521092b0ab28c8d1a275dc3e2c80d8d5b2e94734]
def n27h:Code:=K 11 0x714 32 819 [0xfcae85]
def n27d2:=F Wd 989 ((U 1024 51 [0x354cae88]).take 3)
def n27x2:=(B n27d2)
def n27d3:=F Wd 989 (Y n27w 1005 1024 [0x1f92e2d4f92ded42be4c3b1652878eace2b6839516b6b1eaea662525a9ebe4cd2a25298f5f9056b6b1cf4f28f4b5cf31b89fcb28fe4e28a5e1cd25cf61531c4ab,0xb3b6a67718616e8779a5e9b8f4762a63b096a63b076a63b036a41632f1b398767ae54a1e51db544f466d4d28ada9ba76ba9f2755a9f269daef933ed43b131ed4,0x1822d644b99884cdeac159211a3329bbe2ce5b8d115c167c3884cb86fd461e53b325ed465a36d2a3bf9525cfaa533b9bcb5112a943ba9054c7682d4c767ed4c7,0x3242681b4dd46c697a5e391ba768a6ecea63cf16b6b1c294c7])
def n27x3:=(B n27d3)
def n27d4:=F Wd 989 (Y n27w 1005 1024 [0xf998ed05fe2cb337874cdf8266f7f2ccde6a3e1db92ff266f53accde2a337bc4cc75d33e69460bf95ccc717eec2a6f90f6d4f9a50796a4bfc99bc5467cd283bb,0x1c5288b49036a8ef93df2a2d8e96b20d4998ec4cf97895d658ed03ebaf51f4df2663b13df3f47be6e27be6ae8a537c8cb6a6f9176d4df8266f9166d646399a71b,0x196b9a27e11c56d1f2545adadf261fd04cc76357537c9496a63b130f2ba67c98764a53477ca2b53faf24e5a9be49ab513ad44dd69a3be66feb9889a22f9344f5d,0x24bfc99bd4eb3378a8cdea259813d2ebc2537c9956a63b1b8a87f931ed4c432635a98ec4c3b575ea26e1fe594a887f375ecbd44dcdddc3fb4f8eae4cf948eccf,0x9fb6a60293dad4df27a5aa2639810ed310b4d6a6e7967caea9be4e9b531e4e8b537c9c76a6f938ad4df26fdae9766e277351f4ddf337f5ccde1d337c156622cd,0xa9f28cdac8cd31e794a898e6ebd919a63b4db9bbf2d7537ca0d6a6f9412d4df281da9809a5ab7ba17bc3ee897b7258bf9fa537ca036a89bccc7978a89dde66f9,0x564639905b868ed3477ccde6a39069a3abe5054df2ceda9be597b503eba3720b34d427331c28cc79aecc45a58a9be584b537caf76a63ca94df28f5a9be51ab,0x27874cdf0e599be19b344f862ccfebc2d667c13666f822ce46c1337c09666f7f6e564639ba37992ff3aa537e09f0ef9f8a9be5beb511696f2d4a1f5529be5b7b,0x16a25416de66fd75ecbd44dd6da29bb69a8cb69a89b6861df43bdb97adcdddf1e8ed34f76d34ed6d75829a69c2da69b2da414d77e66f89accdf1259c8d115981,0x1942ce46932ce46b51ed960bb4be2db22d5b6c8b12db242dc0dade5c3bcb44bddd7bba5fbb55fbb35fba359b99ddcc06f72f9bdcbd2f72d6bdcb42f35d7a897a,0x267513645b178e41a6c8452e72f76cbf784dc459b2f497399965ee1ac42663cef672c70a391a72b3310cd5661acd31fd472334c797eccc7751ee57ec8c046602,0x32477b463ac8d82b22e1b3])
def n27x4:=(B n27d4)
def n27d5:=F Wd 989 (Y n27w 1005 1024 [0x15dc529be474b505f744db98ff266f96266f9c22ba9b731fe514a0be698fe607148f435bda6f8b2e4cdf2ba66f927accdf257337c8bf761591be43cb591be43bb,0x26a1f9337a5d666f9fa337caee1298ff371531fe4c3b547d3744df271531fe4cf941337cb1337ce155d4c7f92529bc99b544de7236e50fb4df1bdc99be7e8cf9,0xedcd43f2c54df3ca54711be5aea1af417db98ff266f941fa537cbc54f93d6d4c76813796244db98ff266f9f899be545b337cfd2ea9bce0b544de607148f435b7,0x20bedcd42769a3ad31c29a69c6da63cd77e66feb99bc3a67c31666f82accdf8266f7f2ccde6a9591be754a1adf3f1537aa94c7f30d6f237b4df1bdca0a98e604,0x320d34458e46399884cc0466076d2d5b6baf799bc40713ac52c48fa85edaf787dd12fdcf2cde589105f713b9a8fa6e89b75a0713ac48e23d20bd])
def n27x5:=(B n27d5)
def n27d6:=F Wd 989 (Y n27w 1005 1024 [0x81f513705f34d42d31fe54df3f1537ca0a9be58a9be7e94df2baa6f9c2537cd5d4df38a537c95d4df361])
def n27x6:=(B n27d6)
def n27d7:=F Wd 989 ((U 1024 51 [0xcd2bc911e4]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L:Lo n27R n27T 8:=by
  have f2:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 1) rfl rfl
  have q2:L n27T 2 n27d2:=(f2 n27d2 (U 2 512 []) (by decide +kernel))
  have e2:1 = n27d2.length:=by decide +kernel
  have f3:=S n27cfg (nx:=n27x2) q2 e2 rfl
  have q3:L n27T 3 n27d3:=(f3 n27d3 (Y n27h 25 32 [0x1aacb55565aaaa]) (by decide +kernel))
  have e3:69 = n27d3.length:=by decide +kernel
  have f4:=S n27cfg (nx:=n27x3) q3 e3 rfl
  have q4:L n27T 4 n27d4:=(f4 n27d4 (Y n27h 25 256 [0x23c46d4689225e898672544a1b7328986976491394d5b74033369d2540816561d47d6461c47d87921465e3c972c69feb8db0d21258c6df7f3ccb147525774ad,0xff4ef52ed4d3fa53131ffca154e9ba728d549b7bd20d3a9c90cdf879424b5898c769ea828eb4c752a4a5850c38c621ce1c67286375664ed13321b1e933740495,0xde975ef2d0a515e143404059d3d718a53c4e5386374953f6eb496a7cab3d5dae7eb8e9234dd1956da354d9bf6c7337f6f903f98a07dfc7dfcc5afe5df20ddf,0x194e3a51575971a739cea8fd9b6ea5a66dd4dce715c112cadac333e4f53c7f246a3b5d454973f97ae83ec527e3d6aadf86d51977519a4c29b2628ab9d488c2a4d,0x3e7959649f93b4b0c4cae232aba42ab203a54601b4e53d6e9159cefef44dc6da77a3b28cd0d33cd0abd57f55e7437baf3f30f497f92cb3aa0c]) (by decide +kernel))
  have e4:238 = n27d4.length:=by decide +kernel
  have f5:=S n27cfg (nx:=n27x4) q4 e4 rfl
  have q5:L n27T 5 n27d5:=(f5 n27d5 (Y n27h 25 512 [0x8ee04074adbe3adf70ad163c5acc651be65b88582678a9703cb73eb3e2966fcdd61f78a19cdd2079e2744551c6ef0e33713bd5d48650da1a7b8170bc15caba5,0xcfca26a77f1d18668e91ab266468e17023966e1f8e071a239476ca51b3381e40fadb112d8ad7dfbff2361e45c885163ffb1f7f23c7ff891ee6e988112a2378b9,0xc73b3cd21b753e4646790f46b7722a112c6965f213fc9bfd9e101b74956ed8fd202db6d80eba247af20f161f658d36e75c2f53a58b9ffd86743d58accc6ab8f5,0xf28b209b92291fd70cca0c292eed46bf3e6c7b3bac98b26b3b49cd78492492557fffffffffee88ed21097ef5c6ffff2748f73e2af96b0ec649088c21b25121bc,0x11a30c8b8178bdf498d46158eb296ef7bafe5560e9712bb24f39512eb33d2cadc8725b64e5a7959e587b6db6db6dc296595b9b19b1d3f4a2941612d9ab0ee7f71,0x12a31bd38301ac7cfdfc57fd8f34bccceb56fce889a9343e77032385d42e65fc99dfc4dd306b6e716776b3466451c9fc5377bdc737310aa114433a399736b3a6e,0x13db135a10a7c6f5013f1afdbffd7a03faa27b74cba474bd5ce723896e2127c74acde6fde5d4039ffdd660f4c57be5e34e58769c432e72490000003ffffffffff,0x29152489e22a41ab28f67f26e702917c9e5ac9ba6f38b727fc08d583c703dfcfefb10eca8bb61e2db6044a096ef55502c0eadc600db6dbf5e492490002aaaaaa,0x68e443d19f53a2d8b1411eaa153c9911b2a053a9852729f538ffe0aff7fff4c3fa854d2df8e366136fc4a9e5d76c34494a2dd5d49b2a36db7ccab01e5551ac21,0x7aed9d53200145562f592b36f889715bf30f75b6d58b0000db77fffffffff8a2d52a58d2aa6a5437f7adab230aa9232a95aedfea86eb3835c27394aaa9c2b735,0x1eeb40015400f727ae9e0003d546f24c926db7f83aacd448dbe6c7b8c816cd417add636e000bba297b4ac16dc000dc6e55039acc40a1ec355c6eb81f3700009d,0x54e8000118898d65a375ea8fe3784eb064b7d9540002d7c4d0004c15d55271907e26c94ba5cbd1cb81f2115f026e7bec92f51418ade60feabb7c54f79bd1b5,0xb1147b7d5409616430381838623d1ff8375c0c9b83f9afffb1b803ffe6c1502e5db7aa953ecdce40a32cdfba27adb683edbfa54f324937480012496848cf95,0x1aaca717d2e25fd9692ca8d612b45cfb24f391df6a707d0d5244d6832aa767b2aaf584deff3ac879659a4b23bee7c32adb191d3269341edc0bed2a852f2c960e5,0x1aaa98610cb89abcbdbcf132af6c0bf1fdce4721c0842ae17fffffdb6db71b6e2291cb41e17fffff6c3ab6d2e6db9c2031dff92493d551fd0db44c5a492a2437a,0x291740df91dc08a4bbe4b6b414822fcf833fb2d2e733d91c8702249ff6ffb1fe5554a9188e6a10eb91bacfffff57feb7f6535ce67314971a00007fffe04151e,0x2eb5b77ffe4ff7ffffff9249246db924fffffffdb6d1087321b6ffff17f7ffffffc728dd6605ce6ab2454737f6f8c404b4b6938266e7609ec0e12fad44b8b45,0x2c7cb6ee0b6a56492492a6cd552496e482c0956b111aa0296cf95f4d3c9e0ed8f55bc03facde2e60cda955204924921899caf85e6c927ffffffedb67e63cbb5,0x406e46dc6dc01]) (by decide +kernel))
  have e5:115 = n27d5.length:=by decide +kernel
  have f6:=S n27cfg (nx:=n27x5) q5 e5 rfl
  have q6:L n27T 6 n27d6:=(f6 n27d6 (Y n27h 25 256 [0xfffc3baefffd51b6e491eceb2a9e6a0e254ca8ada9a49d294a17524156b357a98daa0e244c83690b0791d4811f67ffffff247fff91bfbfbfdff7ff1ffd57ffff,0x1ffbdbffd96fff855fffb83f80252492491b6ea9a491b6cddaa1354e13666db61b7b0b6fb6d956db6d982cb9904c52f4b56dbbfe64ff7fffffff1b6f4b6dffa48,0xa8a0fd52449292392793279234324a935a47426221552423ca5a92c5ad559a0f94e52912a7c6aa9d7a99da8d527511414fd08683e42123fe8afe80ffff1ffffc,0xffff376aa516495c56da975afffaabfffaf3fca9f9aaa1ffdd7ffff364a159561000000ffffff0005a4713fefaffeffb000ffff249049004742a22492ed2e54d,0xb5b1e2cd16decd2a932c88979109ca52385d147ff15237fe2e2fc16f5edcaf3c0007eb48fe49249125a2581ce64927fffffff24c26fff865fffdca3ffe21df7f,0xe9aa0b6db0db6f41b1d247ff2f0fa6db77f6af6e7c9246dd52492546d555330914cea64924918355466defd6776ab45056d561384a5735b587a9324ac22e4c,0x1445cd597fe749dace5a35706baaecce8c2a6098aaab2231846051a8c94601896d23d8e7b2493f9fdfa64ffe5e1f6ca2bff1717b658b6e3656b6db6d4d935e5,0xd52492a36aeb6db0e4abeac4d5b6de52db6fb844c133016dbadd]) (by decide +kernel))
  have e6:15 = n27d6.length:=by decide +kernel
  have f7:=S n27cfg (nx:=n27x6) q6 e6 rfl
  have q7:L n27T 7 n27d7:=(f7 n27d7 (U 64 85 [0x71a9e47e8d717aad30b999a2b5b961b1d8e0]) (by decide +kernel))
  exact AF n27B q7 (by decide +kernel)
def n28T:=0x25e025e025e025e
def n28R:List Nat:=[0,1,2,3]
def n28E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n28B:Bp n28T n28R n28E:=by decide +kernel
def n28z0:List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true)]
def n28zi:=(@Index.leaf SliceD n28z0)
def n28Z:List SliceD:=n28zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok:AA n28R n28T n28Z :=
  (show AA n28R n28T n28z0 from zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x247) n0B n0L (by decide +kernel)) (zNil))))
def n28C:=(BC (JC 32 4 0x218c100))
def n28X:=cutIx n28zi n28C
def n28t:Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp:TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg:Cf n28R n28T n28E n28t 4 6 10 n28X:=AE n28B n28tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n28w:Code:=K 21 0x1ce498 1024 409 [0x2bc793edf7b1a1e3dd2372691334]
def n28d3:=F Wd 989 (Y n28w 1005 1024 [0x4cc67765])
def n28x3:=(B n28d3)
def n28d4:=F Wd 989 (Y n28w 1005 1024 [0x137695e9c9d31])
def n28x4:=(B n28d4)
def n28d5:=F Wd 989 (Y n28w 1005 1024 [0x9d3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L:Lo n28R n28T 6:=by
  have f3:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 2) rfl rfl
  have q3:L n28T 3 n28d3:=(f3 n28d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n28d3.length:=by decide +kernel
  have f4:=S n28cfg (nx:=n28x3) q3 e3 rfl
  have q4:L n28T 4 n28d4:=(f4 n28d4 (U 8 170 [0x449034d]) (by decide +kernel))
  have e4:3 = n28d4.length:=by decide +kernel
  have f5:=S n28cfg (nx:=n28x4) q4 e4 rfl
  have q5:L n28T 5 n28d5:=(f5 n28d5 (U 8 170 [0x12440000181492329000]) (by decide +kernel))
  exact AF n28B q5 (by decide +kernel)
def n29T:=0x1acdba001acdba
def n29R:List Nat:=[0,1,2,3,4]
def n29E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,5,21)]
theorem n29B:Bp n29T n29R n29E:=by decide +kernel
def n29z0:List SliceD:=[(0x55555555,5,[3,1,2,4],false),(0xaaaaaaaa,4,[3,1,2,4],false),(0x33333333,8,[0,2,4,3],false),(0xcccccccc,4,[0,3,2,4],false),(0xf0f0f0f,5,[1,3,4,0],false),(0xf0f0f0f0,6,[1,0,3,4],false),(0xff00ff,5,[1,2,4,0],true),(0xffff,6,[2,3,0,1],true)]
def n29z1:List SliceD:=[(0xffff0000,5,[0,1,2,3],false),(0x11111111,4,[2,4,3],false),(0x50505050,4,[1,4,3],false),(0x5555,4,[1,2,3],true),(0x3030303,4,[0,4,3],false),(0xc0c0c0c,3,[0,3,4],false),(0x330033,4,[0,4,2],true),(0x3333,4,[0,2,3],false)]
def n29z2:List SliceD:=[(0x33330000,4,[0,2,3],false),(0xf000f0,3,[1,0,4],false),(0xf0f,4,[0,1,3],true),(0xf0f0,4,[3,0,1],true),(0xff0000,4,[0,1,2],false)]
def n29zi:=(@Index.branch SliceD 8 (@Index.leaf SliceD n29z0) (@Index.branch SliceD 8 (@Index.leaf SliceD n29z1) (@Index.leaf SliceD n29z2)))
def n29Z:List SliceD:=n29zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok:AA n29R n29T n29Z :=
  (zAppend (show AA n29R n29T n29z0 from zCons (mkMap (m:=0x83740) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x83641) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x68402) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x84612) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x65029) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x86134) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x70528) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4386) n8B n8L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n29R n29T n29z1 from zCons (mkMap (m:=0x18642) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x46200) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x46130) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6520) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64012) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x50603) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n7B n7L (by decide +kernel)) (zNil))))))))) (show AA n29R n29T n29z2 from zCons (mkMap (m:=0x16402) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x60134) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6043) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2164) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x10642) n0B n0L (by decide +kernel)) (zNil))))))))
def n29C:=(IC 167 (IC 71 (IC 23 (IC 7 (BC (JC 16 7 0x8476228d4726014716210)) (BC (JC 32 16 0x448b34592306d32628b4c50631a892816b946904996308164930c62186516c32))) (IC 16 (BC (JC 32 16 0x21891c516308c328d2394790c91e31a852ab8d2099046351e51a8726b8c0b44905864c71)) (IC 16 (BC (JC 32 16 0x612293090c90224516a8a1c63502482c528561932b0c90a2c11468c0a24a348a502cd2)) (BC (JC 32 16 0x6188659b2c5b0cc858a5028d26965943b0c911ae51e832616693291ca051e510cb22166943214a0d964c2852))))) (IC 48 (IC 16 (BC (JC 32 16 0x6147930a2ca122d86702cb2618542991a3c88e21967511a413678a0b2c9a58a512c32616a910a24a059e488c32)) (IC 16 (BC (JC 32 16 0x228b619c490c881ae50cc128264934b34a2d96482cd26662930c6a24e1e2d8668510c336920941a2ca150a4c2d32)) (BC (JC 32 16 0x634794530ca1986484c32226b91130c9a6348268ec72446393134c91d864cd16c33618b659b330c985064d2452)))) (IC 16 (BC (JC 32 16 0x868b619a1b0c88dae446d326b2291140b5cc89a644510c336b2193490c88635126c6432218b6199034ca3880866d11)) (IC 16 (BC (JC 32 16 0x8568934234a351a51e8b26669922b349951a4cc8526641921b1c98d0e48cc528a8b619c445b0ce2e218668cc32)) (BC (JC 32 16 0x638d439b141b4cd891a4c306d336961930a34915864c28928687619c5c230cc8d9651c4322161935c6904c86348270cd12)))))) (IC 67 (IC 32 (IC 16 (BC (JC 32 16 0x8c2193310c8850651a4322163910b3314d10858a64310c3321618d44a10b0a24c861186642c2cd3446121990904a15ae4c71a893)) (BC (JC 32 16 0x6281469b140b34e86218671310c336181469c2c5b0cd86059a704cb26143930c6a1cc85ae44302d732169910a235ce2c86488432))) (IC 12 (BC (JC 64 12 0x208506144848e163851a1818694749091d28a6549ad012)) (IC 16 (BC (JC 64 16 0x41a5ae922a5151aa66a58a942a6051aa65a5a516a8c45a91a98f45a9a6945a68)) (BC (JC 64 7 0x2091aa61a61d86a4541aa0592a64a59e9))))) (IC 42 (IC 10 (BC (JC 64 10 0x4423ca19af220c51b144c48f161c5a316bc70)) (IC 16 (BC (JC 64 16 0x65e5039458f41ee3c87a44e6351fa21e48b920e51f98f41e90b941e51b945e78)) (BC (JC 64 16 0x8a20e91d07aa98f41ed9f96be62593a4147e91e3d07b64e50f98920e90517a23e51507a66e5a79)))) (IC 15 (BC (JC 128 15 0x4545128a3d1a08f26422418a2384c5051e090c16a82d305860c0)) (IC 14 (BC (JC 128 14 0x8fc917921f3e08b8a3f144e241c786847c3808ecd8)) (BC (JC 256 14 0x21a147a1a0239921999822914791908845814281418180)))))))
def n29X:=cutIx n29zi n29C
def n29t:Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[[]],[1,3,4,5,7,8,10,11,14,15,17,19,20],[0,2,6,9,12,13,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp:TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg:Cf n29R n29T n29E n29t 319 13 19 n29X:=AE n29B n29tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n29w:Code:=K 129 0x1ecf83a231fe879294d4d0dd319455664 1024 409 [0x3edf8be055550a9b89f8c500af5da7386a9334911e4e6909d3f2fd5b1aa08aa24441d182e0b5f0a3a563ffc46ff794b9d02a75ad97df1b2e5aa15d236fdae24b51474f6bddaf3def87d6ec1a6ed703af9fc]
def n29h:Code:=K 71 0x7bd0654d27f7415114 512 455 [0x8f8dccf040bce63aea000180f2713b4e6d287a4fc8eb771b1d4e7796b2cae874bcc629259e48d9935]
def n29j:Code:=K 263 0x7f54b8c799327498fc0ea1f92495d294f2b4c7c61d82f9470b8d89e8e3726173c0 1024 409 [0x4b4cbbbb27c90ccc7b13bc30ec7ef9bd077c6317c5457c46fa21c17bff2ac8afbbe2f3bbeebc8447bb527452db4970dccb293a923c02febf30bba92800131b76dfb5ee009f2ccbf01cb467bb306bf6deb713c4770accf2bca325c7304c32e8c16f6bc6e1ba4a7cc7074e406b530225c37cb8b7b9b14c22f201d36c83194130938cc7c9b23c5ad8b8d35b54f434ed947f12c4303c771bc3ef5b693fb92e5cc31abdee7b8ad6]
def n29g:Nat × PackedIx:=PX 512 96 262144 113 [0x7a4d5e8ea9acf00135754f1d4cc0048de8007534c0d359b3a999238eb4de91f9434da736033d23f357a34e6b2369cf23f369e34c00f43399d98ea00331a6009ccd9a6069ab4d98f475002471d65b2de8068fbd23f2391ba8ae577547c00ea7a451a6f48ec7c0cd391cd5d52369c7c011d9abd1a6ea91b4e3eea69c8dd4f48a3d23ecc7a48e3f3c6647da6cc0347e6acc8f81998d30348c8e479e48e46067a4f1993593c9e78f491cf06e371389c2e170301a73398a4500e07753aa6b359b4da6331663324b250000251288ec75e8f469b4e3f1f91c8e793c]
def n29d3:=F Wd 989 ((U 1024 51 [0x3b0e1b653ffdde1b653fc2e]).take 9)
def n29x3:=(B n29d3)
def n29d4:=F Wd 989 (Y n29w 1005 1024 [0xee1ebc9873ddd445cdc2a7917370a3e45e56e880ae6bdbbab8e50ecfb61a3affa19b9f4cc1f4dcebba1a3a9e1f0cd76bbbaa1c50ebe5e27e6bb85e260ebb82cf,0x187fcb02bcc1e3aef721ff5230ed061d9c1d7fdc82cf2a0b373c60330782c1e8bf81ce68b4793be3021de8bca3f45ce7eb0c1d500fdc580d77167e459ee7788b4,0x12e9efd])
def n29x4:=(B n29d4)
def n29d5:=F Wd 989 (Y n29w 1005 1024 [0xb9ab10ee0ec1fd5ce82e2a09f0c1d7741714c5f87355de8735495f867374e6cf69ee75bd0fd3545eb1c8b9137a817e42e1ce2815e46bce2c167374173771c09f,0xc339b6f439b3caa83bbde6ac2a19bedd37d068faba7ab9da7aa4eea8735445f8735443f9789f9be5e07e9ab0e6ab63f0fcf57385e22e2ee0b3ca1da103f433df,0xc339ae1fc39aad97c39aad7fc39aad77c339ad57c39aab4fc4d5d54373eae741ddc542be1b7717fd0776734777177436ee29e1f0e6abbd0dcfaa4e8735495f,0x16f81f4caa23ec0ba02e6734dbb9ef69b7703da6ddc4ad43b4391fdf57fddfb7cf7f7cf3dc1e0ff076a8bb7ce75dca7bd7729df5d9dc1d87f06e747d586735cbf,0x981af39ba202fb745eeeae3939aa2479339aa22791673442f22e6ea8de2c02e2c167374173771c3df26ddcd50d3c9cd5423c31f2712942ff2676a9a66f9cfa6,0x9600c39df71780c0bca5cb47d585130e6fb60bc5ff560b3d41bd76f80605a06bcd77417aa42ff511703ca34f91717fc2ef9178c7ae5e2ff345becad8837c0,0x25d9797160b39fe32bc8b926fa987e45ae5a3ea973e459bed17288fd82f26fd582f54eef7788b73ea9388b347d25bc8bd53bbc94f22f54bdf217c8b8bb87af,0x5c93ff4583c9beb05ab71f059e8d79ae5c9bea8105c5403f71167371fbe459cd3e3c8b93ca77f91676ad82eedf5cbb9fd72e9efd582f556af3bbcb9df6734d8f,0x259a3c1728bf82ce49df05c877e0b93d05c7a3e0c3ae5f9ea0c0875df0ea3e1ec7efe4fef80dfaefdf9cf303a1fc0e6dee6a0dcbcad166ad6040d7983e8b47d1,0x498740e87ee68bcad181668fa2e493fa2e3edfa2e4f68b8f4fac1717e782e2aa5ffe2e3fdcd5423c8b39a83f941bf63e5c5413ca0df00b2ec3972d5e720b3078,0x4bc9bf55b1f22e6cf361e45e4dfaab8791712a1b71ce68b88fb05cd68ff54459cd573c8bcad553bc8c3b4d537c8b81e552bc85cc39c8a22e6ea93df22d1d50af,0x182cdf39f4b00d79c8eb3e0743f712a0b3bc63f45e4df73feb82f66b9764fcd0e729ffd8ecbcb9137c1703d0f7a9178c7cd787c9cd5767c8b9aae67916735c8f2,0x9defc5cdadefc5cc39c22ce51be1e22caa2511876d18766fa187340430e70083bd7b2edae78e7a2cf27fd1678bfe8b3bbbf459ddbfa61ced5a2cee4f9059beca])
def n29x5:=(B n29d5)
def n29d6_0:=F Wd 989 (Y n29w 1005 1024 [0x30e6adbd066ac2a0cd5eae3d8e45c4ad30e735422f22e6801419f231e0c39cd16711f61cd9e582ce69bc0c7939ab4e03fc8b8bfe02fc8b8bb809f22e6ac2802f,0x1587355e1f87355d3f8673577367969d05cd56c7e207355020b9aaa77c173553af8735538f82e6aa61f059dc0bb0be1039060fab9d05c5ff41717741714eff,0x3053b9aa6f4bc453bf6ee6ac3f277355005e22e507fa2e2568b3b40bf421f7d8bf761db97edce97ee0ec1f8bb994bb83956faedf419c07dd380fb3da735eff,0x129d93b88fba736796193b9ab4e869ab2e864ee6aa0439aaf3c14ee6ae743277354adf829d93b9aa4e829d9cdd3277355550c9dcd5ea86dd93b9abc78735446f,0x9167365d05ea93a0b9ab0a3788b8bb83df22e2ff83cf26735431f26735430f229d9be9b053f33fbb3eecedbb271ce053b7d064eec3f8bb2771cebb27701d7,0x48b9a29f91735452f22d01a2e01a80b7cb9655360b9a0082e6bdbf05cca5cb86ad582e6eaa0b9bf3c1712b45a6c541737416fb75019abd5c722dbb0e735443f,0xc4ad409eb8ee59be5cb2a5cbbe3d761ce2e59a3ee8bd82bf45cd9ed17af6fac17357e782cf5745eac567416bba0bd52f7e0b3d5277511dcb39aa2bf91673455f,0x259cd82f73ade22e6cf291de40a4f016830e7360b9b3caa273547ff280c0b4204f5c772ce6ac19ab150a22cd72ce6a8e1e45cd51bfc8bd51bbc8b37da2cab60b,0x132bc8b9ef2993e45c5dc61f917aa5ef917357e7880bd5ce2cbc8ee59cd5778ab8b39b00a3bb0e73549c45a6a94de4c39cd5297c8b35cb2a9a4cf91735494f2,0x941bd76fd9798167345c89bd60b8b15fe22e2a09e459c8837aedf00c0b40d79cd160fa2e49beb05aa0417162b71171771f9e45c4a53b3c8b81e53afc8b8bfe,0x1895a30f037f4381fdc76e5f9c0bb545cb88fab05cd56bfe0b39a81066aeaa288b3d5503c8bd54ffca02cf030f0e07e05fa0741f81cf3daf802e6ae71167150af,0xb9abaa2735558f22ce6c167dcdfce05ddff172e656ac17355a7ff9cb00e6abce459cd880b9aaa7791dcc3b9aaa6f91735547f261ce68b388fb05cf7b45c0f68b,0x259cd56bfc8b9b3cad77916735aaf22cdf6a01409cb9aab879173556af23b96735569f22fce6aad1e45eaacde46059cd8302d03b96])
def n29d6_1:=F Wd 989 (Y n29w 1005 1024 [0xc1735e5f522ce6c1732b55e1f22e6ba9e459cd74fc8b86ad5747c9cd9e5a7116735cbf22ce6b87e45a6ab85e4c39cd16711f65c45be5cb39aadc7917355b1f,0x772ce53dfa2ce53bfa3ccfc0b3c0b3b35cb7cb828eec39c47d30e723db10173613f880b9b097c17360bf880b9a0082e6bf5f059dc0bb0be2e5c356cf41735ebf,0xae5e11eb977ffae5af7f5e04e5ddbeb9773fae772ced53459caebf45d73fa2ced781396f972ce6568babbf459aecfeab7f45be5cb386ad1671cfa3b96729ffd1,0x1f43d3f2be9d9db76d8bc740eaff0f67d3c0772cfd07ed57e05afe84074bf81da3f72da0fc0e7bf0f5fd3c0772d9e7b5f005be5e04e5e31ebc09cbc5fd72f0ff,0x98765e02fcb96bf97e77e0797f81e23e0797f8781da3e1cefefc7fee61f7e07f7d9fda0764f81d8fe05b62f81d87e05b60f81d7be0772dae7c0b6b7f0056f027,0x11730e720b941fc1dfbe059cf7a0ee7f02ce68b946f87a20dfc8f303c07c0b39a2e4792a0b9257c17245f83c2fb3d187817e6fb459a03459d9568b3806a02cf0,0x18318e39ea02d061cdf68b3c3bf4599568b3b5482cdf03c166fb55c59ae5995447d22ce6c21e459cd00116fa6cf116735edf22e6bd7e477bfdbfd722e81dbfd97,0x259a020b3b2a82ce010761f5cb18eb96d73d7ae6])
def n29d6:=(n29d6_0 ++ n29d6_1)
def n29x6:=(I 256 (B n29d6_0) (B n29d6_1))
def n29d7:=F Wd 989 (Y n29w 1005 1024 [0x211791735421f22ce6c17005ebb72ce0cfe8b9756feac39aaf3c17357aa0b9bc787356c7063c8b9aa0bf91735416f22e6a81fe45cd503bc8b9aa00f91735400f,0xae5c352ee03ee8b9b3cb05cd5747e1cd5a7417355020b9ab9d05cd555439aa3cfc17357aa0b9abc7b1c8b9aa14791676b967067f4d582f57aa0b9abc787356c7,0xc0772ce2e5c8f6ac17365d05cdd1dcb9ab1505cd55417357ab8e45cd5137c8b39aa23791dcb39aa6f11ddcd50c3c8ee53b6ee6acbc506e59f72ce05be817617c,0x173561445ae5cd51c3cbd0f2d72df2f027ae3b967172e3dba2e680160b9aae1fc173565d05cd58a82f573a0bd5297fa88b9b05cd5157cab8b5cb7d360b895a2d0,0x17ab9c56f91673549c45cd529bc8b39aa52f917345c8f6c17172e47b5499f22e6adbc459cd880ee59cd582e6ac5417ab9caa22e6a8fbe45cd51f3c8b39aa3cf91,0x19aa8105cd579e288b5cb9ab05eacb940f22e6aa71e459daf027ae3b967172c1f560bd54082e6ac5671173552bf22e2ff88b8bb8a02e6a965e459cd582e6ac541,0x4b9aad0f9173560b9aa80b479409cb9abf391735554f22ce6abce45cd553bc8b9aaa379167360b3ee59c0b7d02ee8f8b9701f560b9ab4e833565d05cd56e3e0b,0x12aedcb39ab4e22e6ab97e45cd570fc8b9aae17917355c0f22ce6c16805cb40b39ab2e22e6ab71e45cd56d3c8b9aad7f917355aaf22df2f01dcb6e5f9cd5402,0x12e533fa2e525fa2e521fa2ced72ce059548f6c173610f82e6c15f05cd81be0b9b007c17340105cd9e82e6bdbea50272e6abc3e45cd577bc8b9aae9f917355d1f,0x5ae5e67eb97997ae5e63eb97987af06e599fcbc09eb8ee59be5cbc3bd72ca972ef7f5cbb8be6a04e5ccad172b3fd16b972adfd170d5a2df2e59c07d1dcb388fa,0x701bf69fbf4dfbf47fbf41fbf3fe61027ae2cf030f0e07e00a4f027f43d3d71dcf33fb967681d8be04c7814edb8e817e81bfa074bf81d07e073cf81ce7e0738f,0x1ae2cb931de8b37da2caa4165523da476ff720b9ef41703d05c4a83c2fbd1680d1700d02b7f3ff7f0ff7f03f7])
def n29x7:=(B n29d7)
def n29d8:=F Wd 989 (Y n29w 1005 1024 [0x107d1723daa45cd5a71173565c45cd54022e6abce45cd58a22e6ae7117354adf22e6a94be45cd55511735479f22e6af51173578e45cd5b1c8b9aa11791735418f,0x1837f43f7ae302cf02cd72cfe5cb7d345c])
def n29x8:=(B n29d8)
def n29d9:=F Wd 989 (Y n29w 1005 1024 [0x25cd5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L:Lo n29R n29T 10:=by
  have f3:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 2) rfl rfl
  have q3:L n29T 3 n29d3:=(f3 n29d3 (U 512 56 [0x135]) (by decide +kernel))
  have e3:2 = n29d3.length:=by decide +kernel
  have f4:=S n29cfg (nx:=n29x3) q3 e3 rfl
  have q4:L n29T 4 n29d4:=(f4 n29d4 (Y n29h 319 512 [0x4021c3099f8cad75e80200bf8500428030e6656779f8fcfc7fe4]) (by decide +kernel))
  have e4:36 = n29d4.length:=by decide +kernel
  have f5:=S n29cfg (nx:=n29x4) q4 e4 rfl
  have q5:L n29T 5 n29d5:=(f5 n29d5 (Y n29h 319 512 [0x1d5d7a38ec9f013a10ffcffe8a3ff3da20ecfcff7431dd087f73dad7411748bd00645c9f8c02e7213320000b99990000a98c9cf135ac967475d19afc0bf2d74e1,0x42942773b8007ffffed576d8a1dbf06c39ce739ce75afa38af491a30c8baef9f499ff93fe2e6923312d5146903b8a20a4b7bb45af6902bafb461ad887fce7431,0x15e9fa6b9ae67eaa09faa636086fac42fb6b99dea22b95010800dd3c68634f1f0990fdda58ccc84044d086beb5ad74a1dcdbf43a608530696324a50d2c4ee14b1,0x210101010c21c38d893f805cc00179999a60d70570e1c39900005ac02a432558656857330e1d84649f8cd84667fff7777fe6133551fac8fce64016b9cffe666b,0x6ae21001f39c4c804e6139ccef116fd4d19c8005d75d70924924af8d7864d5861c394019248b5eeead6b5eae1c30f07a1c3086000010c0377af5806447fce408,0x33b3ddafed788a40d437602363636b83b50100075a19af24e6baf4f1dac0cd75e8c3213febaf5115d75ebe35e15d7ad0ce7ff33fffb571985644027309ce7581,0xa3b9de791de1c3ff03bd244eeb5d6eeeed7c757edd00af0a4b5aebeea4b3beeb9d26ea56d5eb835afd6c402c2321c3ff936ba779b6ef7725b6b]) (by decide +kernel))
  have e5:240 = n29d5.length:=by decide +kernel
  have f6:=S n29cfg (nx:=n29x5) q5 e5 rfl
  have q6:L n29T 6 n29d6:=(A (f6 n29d6_0 (G 724 n29g (Y n29j 319 1024 [0x1a9337199af708ceb037f32df5ea1cb6643c3d5f7efbcbfe3a0fd029fc5020e1f0f0f50643af1c5abf3afdda870e37efe6ef7eafb77e2bcd05bfb7c46dd2b6538,0x177b66665dc3c3c3c769b6a5152da6b0b7f7c23b337d79f847604219c3f8eccccccd21cdb927f3f08def5fed12cb6ee51f89e73dea1fce796eba1182dbf73e8f,0x31b4df1baf239c6ef95bb3de782fa2fce7361d438e306e9fcee06cf6e54caff65d94dcdf8a8f14597d4af8a9f1bdf5ec3f0354696d4891847439be6c4731da1f,0x1a7e4c05b0b752a7f155f6efabd75fcaf57d3c495e7ba7c29c676f7d5e7dbf94e8a2ceac3f5cebbd1eba2a6cae871c6137c71c19edf8995f90ef438e352e50e30,0x7d5780e1fa7dd75d1c746a970e1c4e8e0c70ffa871a93075461ca3ce94894351a7ab5fffffe9d75e6611e667d2c1f641aba0b7bae4f33ab8d6f0976c7faaa13a,0x1ac42daf05518a74a37de2cb0b6bd87ef72f2cf2aa107a7a993fc3e37e9cba9b28de8d7ea799f7d84e6555f4c9bf7df6fdb20039bf43f75d75d75d73a1a15e6fd,0x1b76aea9ce7aab60db6c5f5a94baedd5483dedbdc39b1d9ba7f3b81b9baf4ed21ccf2f49beacef3779bafe9358708e4fdaa89076ade2f11da3654230787af7eb,0x65e2b499d9d3dee1d2b103127dc577bbdde2b09455620edc75122ab07665151ad8b162c797959539355a33289145445ec58b1bf6ce1b3b66fdb6deebaebaebae,0x55d8c0c167ebbc161fd91b92056a2b926a88792363b08f99c7ccac2e2db15b8accc8ffa8b6c8b112ce0a7d8028509db37354c3c9abdb33328f157c8d40e5f2f,0xbef34aacc686f6987ae358189d81bdea6ed8a015923576b2ce56f70ebcc6f7ab4c9469561ead75b157f83cd6b6f8fd4ac6b032d8aa52ebac329eb1cc7d598adc,0x65eebac6bf737ef581f53daedefcea2df40df56a0033e29ed73628902e10483f6bec15a4458a8b9c9ffa039e5f7df58986fa068ad2e7b69f76f76ea35d1bb158,0xddafb2d991606ba4f7d5561829b167d7732458c9812787b24fa97efefac5c36bd874fb856e2e3cca2b0b8c15998d5729cf5006078d60e5b166abe33a7aed07,0x116d8b766fd68db4dd658c23d868c8458a4fe64dfbefa3b035a5087ffbe066ef9ff77b93d881c0e156e2f72cec1c4ec3ee9f4f9b000c0ff65263e5b6d798bd4,0xe40b4415dec1b14d8900009301186ebf40690057d8d2f516784455ce4e6666b3468dfbefa00136ed1bf5648bcc5960bfb93d918b1416199207df7df5708bf4,0x488abc46a1796a51c8b1b266ee51f55e35e37d1163a752f47cccf2b712f97f533087e5297cbe5fffa916d9bb692c12d65a61bca161babd857a2bf18b5f6ae4,0x100abb1a9bbc55aa0aef638b9918d53f02b045be1b855e8d2bf26b74147160d8a6c04a115858529cff6b646ae2eaeaeaeb90054a1294dbb4dee166c1c697b8b6c,0x10f0f608b8f8cbbf7f0965f4a2761ed0fccbee809cd948c1b3a3000695dcb715bdd95495f08879236abec23c90e8f996f725947d908b5cba1d8d0316b0c27158,0x1d96682831c667802bc19f9d345579c42c956fb782abc4b0f0b7da6acd4e793e0f824c03c5e2c3812077d2b69326c65483da65e3311a77bf6661dafa36fddc8d1,0x66aa0b9357c6cc71bc5e333f6e5609a93cdf8c1731b3f65e6a4f35567e0b450e6a7b59b3d1a9bf6a9fc686705978d0439a9f3db6f0000000399f8b2c71b3d0e,0x157f6c2996057e3e7772778ae3b8373a38c713b1e0067ccacb1c638a59c781bff90251da396da59761f8361696cdbb9d1c277bf6a6dded2780197a4ccf81de83b,0x7f719b5d75d75d75d79638e388670ffd7ffcab6666faab676faabfb9cf9eccf8000004cccc71cd5294735399b1d806baebaebae7349139cd1c67e34526e4ec27,0x2d1e80f0fbf6c7188e6a21d0977e3838383839ab312ce22b12f715b3e8e315b2f7f4cfbe0ffebffcbdfd768f967bccfbde00052956ccdb98d4596596210849d5,0x671c6b2c1c767cfcd66f8c3e65d84bbfa06fd75f5062c367ab5214efb3975ff6afb694e6b671935932399e9935d1aa9925776ae3b9ceed4c39a2e3950fdfd100,0x21e1e1f905b39af89dad8cfcf5dcb5920d5c8953aad54c800b108b2d555d75d4fceebaecc87c75d76c707eff7c1da9616c21acfcd55b909c9d862e5787c8853,0x31c61f8e3d7ff80b484210842666666aebaebaebaeb57636132391f9aa7471b5d0ed967c4ed9d1c6596596aaaebaebaebb7eb9c6baebaeb773d878781032d177,0x157a2c11860e604b1e025eb3d7b3ed9cd36529f81a7b0d2b995f894e6c646c2ec36b26c2f1db3cacc76217a3da88507071db43f7bb9d1cd822da05c667c1dd7e3,0x15e06c4367e7c4522196f9ebcdbfffe1ded44107655877bbdde72c3078eb6b3cfddeef8361c7621085c7f4ea8cfc0e7621e66666679636a6d9c15a5436950e8d,0x12d05555519cb2cec53666679dd75d0fc9b89b566b8e8e38e3ffaf8362c358a75e51e7415cd564250fcbdaebc0e6aa1516165baebae965965a955aebaebaebdf,0xa933a9b771bc83b37b3ac0acb3d76bbb03b7febffdefcb2c1dbe93ffaccf67c6d43036214e8fe560f0f68e3107d9f56d8562b6cf2b3707df0cd4aba3dab1aaa1,0x21ff5faf9aa41414141410f0fbfd7cd574ab09fc25b832fc31e9612de190dfea0ddb97e6df62f84cccccc93cec42173dab2c22108ee739b786787e6b08e03ba1,0x15d70fdfdb0dcb6fef77f0d43b502fafb8cdbf9a75febd3ffff7e82828282a0506fd05043c3eff5e3dfc272ff270a5fb872e37f96bc819bdbbbfd03c3efdabf,0x55b2aebae3f06362daf0177a03457465f16767df81b17fb2fbddce8e3773a3bf4fafd952f51bc51dd91c7b2dfbf9bbdfabeddf8af44143c3c70f32dfdf9a065,0xb3d907206c3f7bceb4e9ddd28eeeac77666c7ce74a474377e1d18be39c71c6e74c7fa1ea967c77e7471b4e0c788eccccce841d99999e48cccceee747773e3bcd,0xa5ea7ec0300b0ea400b551ac7e3d8c781db7ce6e846adbc58bfc98205528f04eb5ed3ab2736a640c4adb411ed8d39f14190e43a3bf3afc752e333333cb07666,0x1674e5fbc12fd2bc718d67e6a7306b7fcd64e7b334fd98bfd7b6d0e7821c95e383b3d5eb7fa7775a345ab903b78f06863df0766bfe19990e484b1bc55a22d318,0x17c65ff3df6390003b8ab545ae0af74e0e7c219e139bd91a9cdeb936ba4e34aa047be257a630e6439988f6c3a738db83c3537ad5d88ecc77f35b1a9fcfda28f84,0x6d4b0bff32a94dfef7f23f72fcaafb098e3cefbdfb8532bb7bbeed347dd3ce69f4febd4390a451905f805b3267801db4adf913b854c8f94e7c000000000bbf,0xb1c63ea401620098f128ccf00e18aa053df1c27e1a9cbfb2dbefb4b49ea066fe64c300f24825fa937f6ccfee7ef236df7d64903ebfe26e70e4293a5b25ab6c,0x2d10a9d0b2d4e85baeb316ebaef44b2df74fa7d3fffde0000084b2cb2cbe7c000754e0ecc1e1ebaf5d737e37fde0002cb2f9f8d99800015351d0375f156e8b7c,0x400424f7b630f1b67665e198842deedfaaecfede46ad676cee168e0dcd5b3b7d40f73549d9f5e659a6a95d2faab354a0000b6666667fb33333575d75a94a575e,0x3e56258acc539ae4ff78003febfff5cbc166c7c01dffebcea1b02b23dcde9307c1dda2366a93b3ef79d976566660f0fbb0f406115e2f1167e8f1080f6146f8cf,0xf1c184d67e8f85835863fe7c22807d08cc0cc8b8f12398ba737d87ee07528167570e6acc1fbb57b47fd7b13f3581207d65619983f438e383ffaf1589145014,0x58014a555542640f6a53486fb07d801955f1a7e04000003febffaaaaabf2b3f8d5d9f7d843355ff20fecccccccccccde96ec316cccfa183a378bc702fb437084,0x1ad994a52800000000014a5d7b6649e39d884210851cd9e555581e04030ec536d998260f054c819a994110ec536e665404cca5294cccccccc00a5000eb8c356,0x109cd4e84166cd06d8abc0ed8e8f860c8d0965fab41e8ffd7ff690d657166d782c8f9999977ffaf33d83a69cb8ad2b81abdf5aa1bff5e733f35ca0e6acf94b0d,0x15d64058398be24ba4158da9b1d738cc038fda9a36ce039be6a98])) (by decide +kernel)) (f6 n29d6_1 (G 724 n29g (Y n29j 319 1024 [0x150b3f62cec57bd9cd59acecd04c82a0ecafee288868a0893290aaba30577012afaa1d9ec1bf5db0b463c171612e0e8dc1dac2de155216597d1bafffd7ffb775b,0xf3cb2dd75d75d75d74b2d75d75d75d75ed96e56affffb66dc71a8e8fdfeff41b7756ce6a6aafaeb761af10708e6b577a1f67b566a9778385734eba0691c767cd,0xbddf886da00f3d445e09b72a1bb6f870611782dceaccfb67473327623abac5bf17fcc884ebaebb75b33c1d5d62df8bfe66bf6eb65a6dccdb8e39bf184a07eb5,0x8a9db18d249095f7520aee0257eb158c7bc528af162066a4f35bf22410ccb31adf5aa88b7e2ff68e335560c5b9a324f3b1654fc0aaaaabc71ebffa77db441cd,0x1a78ebec1d9a739b8d1abfff7ffd807399c1abec1cd678d5f240402dd2c33f6186c6381056fe4010577158008061aee519bf91ae775d62fce338af7211402fdc,0x66666655ed0ccccccccd72a82831c6ebc39de38eb60b06da1c2742a36fa056f0b752114d7827c3b2033fba7e0555455e1bfff7ffe638cec4210ad856647b57f7,0x273769b38d3b30e4adda6ca35e68a8bb11a779b4721e85aede10fc49a43c3d0d59abaebafdf7df6bad75d75d75d75ed9e5647e3e0006557f9927802ad99999,0x30c49666a7e057dbd45d1354a6adedebce7033bd0bfc1c0f66ade1612b108b6c59999999f7df7daeb5d75d75d75d7ba6524b7ed47d466fec6b9dd76058d430cc,0xd75d3e8d8e38e3bf3afffb055f6cf2b307fd43e7e1bf63fb6d5a38c52c309e06a8a7b558b73daed599a6a3077ffefffb9139f10c6601cccccccb45fffbffee3c,0x31dd0b6b13c1bbd0d8b3cf3b1612909606a77cf0cc75dbf63fa0a0b4b050f0f0f3a8d5952d3e7fbcdaf8d5b60dfbfff7ffda4911c60b06193df03d75dfb1fecf,0x147b7d66c476641bfd16adf74fff64fa7c766669a3eee67969f81c0a8be53fdadc18ed666c7f3db8ec141d94f83b2894a6a94a5294ae9371daea78ec0c1c23,0x45bb47d8847163ff98f5d8b4f14d6070b7358780fd2adfc0b6e7ece41e70bff088a039fa87f02c24ebde49042743354a5356d75d73bd02f1dbb307f95508c1c,0xdbe0b6ddb2596aaa596adfb1fd06ec9555f600762cad85a3f5b5b8b8180db37d2f1f54b7ec7f98e38c56aacdca00017ffefffddccc8013ed6090b52a3c5b6cec,0x1e58a60ecac1d9683b33300d5f0dc5d5d5d7f7bdaacd3dabaf5819fb300d877f3bb1fe02c4fd8d4d664b2cb2cbbfff7ffee0008e79591e978e38e2fffdfff9000,0x2d86db2ebaebaebaeb3372b1a9ab780b3337bedefdf8b7ffc5601c0ee60b4954980f60db715862d1606e249fb780fbc139be918ffe8ccf001da4f706f95193f,0x5a0483b7280e2a9cf7aaa10766655635792c9300f9ec307fd096388b68ac4fd8d4d4b2dd75d75d75d76baeeb851268ae1f7da7c07de1c06c5fbf63fcfcd6d9e5,0x6ddf9bf19966609cc8d529403b33ea8054a39aae94e71ba7343456c87f34344210b9ed9e56601ce3f57f68a5332cc038e6aba49201aa3198683b07fdeadeaf5,0x2bccccccfbefbe8787db5d75d75d75f6f47cbdfcd19f3d8ec4217a38f6a2147c7077bc8fce6ef77bcb1a77cd9a2a914c1eb1d5683b32f39a9e491fb539db5f6f,0xf94ad7cd5295d3272dd787efd41e1f36fd3ab354777fd261e0ec4466600005294cabec0141e16caaee1e1f7e9f1b678ae3eced9abaebad4a52abad75d75d75d7,0xebcebf80e6bd98983b1519994546fffdfffea871b00f9f164e940a0dfa0fb5ed3cbf383c3d075ffc768b25fa0dfb23e6794068fbbdfcdbfe9323e75e9c3c3fa,0x30141da0283b714fc08001ed4a5294a5294a5294ae940f57fef283c3fad7ebd4ad7d86c5ce98c9ef068177d02ef7ffefffcc93c015d7a1bf4177bedeff57faf,0x505050505075e2d7a7543c3efd075e2111f31d3a6367bdff5ffd92adf0db31749e56e267deffaffe3f05dce77f0a3dab46454284481d8e8c6c1d92adf08f16c,0x9d07d50e38e31c456e2b0c2a2a0a0c71bcf051c5862db0defb0c5f15b8ac320a0d76a5fffda62b6184e2c6388a5975d6aaaebaebae965cc9d88eaebf7dbb41bf,0x57ba739cdcb912472634c84418c38e38e1be89788aa45312b482f646b659b00c31c1de881b731d7ae0bb2ce11dbb1f211588d8669cccfebdb34fd8c789310b7,0x61351c58fe3b4a0311cfdc3d1a7c20a947352c5e05613b0c25e1b08d37fffc3dd05d95863c02533faf7f516b81bb8a6b6cb10a08a17004e73540ec4215929104,0x672596aaaaaa5965967621084260da757f719bb65efebb7bded9958d886cf3b63f9accc4b2d98965a61e36d907ce44d2602c5dcf2b372cfd1f3322c0584e956f,0x6662883ab670a94e73434421085353ab36739ce735467bf6cc87f343442173b4210842173ccc4f2671f09ce738e37dd3e9f4f9b959673])) (by decide +kernel)))
  have e6:405 = n29d6.length:=by decide +kernel
  have f7:=S n29cfg (nx:=n29x6) q6 e6 rfl
  have q7:L n29T 7 n29d7:=(f7 n29d7 (G 724 n29g (Y n29j 319 1024 [0x4dfbefb7eb4bc5c5975d75d7efbefa59733335d7efa5adf7eb37efbed6c1bf5c9b2fd73333333efbefbefabaebaebaebaf33336cbebaf366226fdf6ad86c7666,0x15d75d75e6666daf71be6fdf7d5d75e6665557df7df7df6654296ccf2cfe7e6fd47cb61aa9cd7befbea7548ab3333332ebaebaed75b7bb2c7e3c031f8f9999aeb,0x666666654493332dee5922c72ebaebaeb74fbae1c8b7b879997baaaa94a5294baeaaabaebaebb74eaaf344bebaf337efbefaccd7307ebaebafdf7df6bad75d7,0x2d184b97cbe5f3720b76ccc184c1d0f207a2afb673774e19f58f3333332a5294a503666795999999b1abaebaebb7123f5294ccc0db6667df7df6d99001cdfa8f,0xccd2166666b0e66640003df7df7df41b6ccccb33334cccb7b9ac8dfbefb6d7f2480caaff901b666666e566666666666666668b6323e4212f9f495b24f204b99,0x7df4cf2b33307c766666666f5dcf2b23f1f00866abf8366649e00065574a692948cb649f33ccb6fa9e34a5749a66666666664b0ff32ccca3c1d999991f3cac1f,0x2a1cc945933717575757575750376cd9d2d9999a95bb46148cb92c974a6640003df7df7237efa0db666659999a6665bdd71c8dfbefabd87eb9980003df7df7d,0x1f7abaeb9a99999999e2ff575d72bb2ebaeb83f6f75f2cb75d55575d75d74b2e5ee213aebaeb755d159bf7df6fd7254b7efb5f493a7bedb3376a3499906db3292,0x1991bceebaebaedfaeb716575d7d165f2b4ccf2a3e6f178f43a3e649e006ff8eeea547709999bb97cbe5f3599b483a5b6bcca51d28ed3296ffbedfe2fccfbe0fd,0xccccfa5f2f97cd9265b4a2d7f054b35bc25adfc5ff7bf7fdc4236978e38e2fccfbdef7c1cbe5f2f365f1c71c71c71c7186cccccccccccbaef55d75ad6baebaeb,0xf4786f73539f14a52f1d57fbdcd19ccddb26d2dd900493e5f2f97e539cccccf132978bf32deed4992cd1fdd45465dffbbff99e5e59bc5e334b4844b7c5be945,0x9d8a66dd9f8318a65ee0db3c276d4425ba1db4cb36526214d47cb337d11f725e3a9ccccce7efbefa978e2d9999e59ccdfb94c8dbb8bb02d19ccdfbefbedd81,0x1f433e762108519b4ea8ce76d4ec46e67de999f7a66666665dc93332de38e311d6c2a5c3a13a9e5e0687188477f1e1dac977d5fd88424e7b71a6494e4f33caa5c,0xacf21677bbddffce2d5285961fcd5397e687f498b65f3e7b055e5f9c504e8e310f6bc18d83ecdee8e38e310f243b70638e377bbddf3599dd9c15e34f1bc90e,0xc8f15b961abf3a2d599096f51cb3b6b0b760f96a96b645a24258e37bd599598cef3779a1f3599bebf58fe0ead4b6cf96a9484b546425aa900ee087cbba12c67,0xfb6b34ccdedbdc3ccdb8e3f665ee3fd552cedafbeadf0db5d77a4881efb328f9223987cf885fe10fefb572002941ff2d53cab4f7bdef53c1a5961efb8d50a27,0x2eaeaeb07ef59d61872a33deb1483e94d9ef5c5d47f7448d9bcdf4b34e8dfa9feab044f7b6f72c11bdd7795b89d53a18e1f7d9956e471fadee99cdc9f0dca13d,0x137efbe9c0aac3b6aa9c3aef7be337efbefa9cf72844f7bbae3a38ee84beba2211bf7d8ffb72ce84edab75553a337ecdfefa9e4889e4f89e383ebcb5cea9fe75,0x1b8e6fe8d4c87469e38d629438e353e1c38c66cefe11971ed66f8e7691a715bb51a78e6591b537c1bbddeef9b95bb3ec082fa2f775d760686accf71d1c71a9d0e,0x271d884211c0ac48f82b6c5521cd0ce7471a73a3108444f728cca65bddad32d9695861d09d09dadb042b65bab923daab18ade547ccc926214d47c8b2f78e8d,0x91b5868bec6623130822d936ca436cb4f7db58c96b1d1ef4fbae59637555f7df7df7dbae57a374ea9ca948d599efb7733333333333ea3638e5b9d1c71c6a84,0x15d60acf4158f8c84b57c8ce4b4820820820822d995ea2f32d62e5a2aff17e8d04158a8410410cd466e4cb2b2d65e5a448b58d96b16caf719d969041045abc4,0x3efbedb377246d95de406d966a5acdc9947b0b25938c1c5da33f1918448208362cccb1b27965808d0c205695dc98731c68a44489b7722db2bd45e22f31818c14,0x1b7770dee9cc6f7a9b6b8364f68a640037bd724add2b76a7efadf26e95bccccb092d9964a5b32410410410410c44b6658c96cf2b0f076660e4116cccccdf947fd,0x87b1cea1c15861a882c0c431699901b69d96cfc0005e28879216c18c25baee3a9ce739cfdf7df7df52f1c37baecad927801bf729fefd1e1bdcd4e7efbefadee,0xb1a9a91ea9ed2a8e5093a97a350310f242dac165baebaebaebaed758a242424d15d708aef8ff575d451bdfad5eebaebaedfaf8758abac5da3058a0d3c16077c5,0x5ef716809873bb93bb9f1dc0e8357dbf44ded0c166aebaeb5294a52ab5d75d7aeb60aebae0d5dbdb5c8dfad723354aaba7c575d75de4059992b10886c7f99e5,0x9de83b9aa8724d5d58be635999a38e6a94a53539b32ffb9ce71fa95f166dbc00000000006f5d752e3572d00b46fca5f600d6407addbdc246f7acd006d665e8bb,0x2d747d9de83b535f3e319c4ed8c4ecca5294ccccccdf503dcd5635ae8baebaebaebaebc632128bdb24f0b66a93b486d744e00065574983e1522366ab1b337b0,0x16da3ecec532fbf7c1cc51f6ee4ef57c7705599995554a5294a66571abae73731a5295f16667c0000001abccced4ec42108428e6db261aaabeea421093d9d99f,0x3e47cdc3fbc3a3e67943fe7e4b2559c10c747f2af1075e60eccd8f8001954a574beaab5d1380029b1f00233555849b91ed5b4c354a5292010a4c303a33bb78d,0x4000014a533363e1584c8002dae47e2bae3af519800014a5294a6606ba000294a5d75c85d75d75d75f2b66794072d9c6ae5a9f4fa7db09cacc8f30d99b789f,0x6786a142850a1428c8cad3332ccccdf1e0b6f2347e6ffa9d1a79cf6b36b23537fa17b8bababa9cd6c6ae2d4e739f3db6fc800000003e2cc0000a529400cc0d7c,0xfbdf55be67f08433f1fc764afb6f26406557c47666faadf33f84219f8feccccfb06f264000655295d26f7bdc59d88db9bebedea5294bd87e1dbeacccc8f99999,0x1e7dc29938732e70fc8b2cb4fceebaebaedf5a965965a8d75b06fd75d75d637965db333333309d8842e7993b108426a7371e4e12d6b37c1c1c1c1be11a7027efe,0xfbebf7c1d7c383b6638c592afb0930d5aff7379d883c2d9a363108e9a012948ed8e311cfb8dc2875b267b42afbacef9c3dd6d97bc6211d3726000b2dd75d74b,0x175d09cee5c75d76fd738d7d1aebaebafdf075fbcb3a8667b45738f9dd763afdf5fbfdfef8e3f7b04e8ebaebf7c1d7ef8ebf7965c71b44738dd0f838fdfef8e3,0x15bdc9816a3edfc83837225ffd91aeaeaeb3199efb70e1ce8c39cc8ebd4b467d9062df819cbdf9aa21e4a6c8b2dd9f60c17d05965969d575d75d75d74b2cb109d,0x24f6ae5b0b9d3aa1dd7ee87dea1b7ba8d98a5f2f97ff1e194e23e65f728fb768b642d7abd5ebe4924a617360fc1bafddb5c3664265f2f97cdc982057b96af92d,0x1834a739d2347e6469d1a73ae2eaeaea73831ab8ce73e7dcd991cd64c9d18e64685adc5d72a1fbfa339b950e83830afd15ccc965284b2efddfb435eaf57ab892d,0x667f084e84bc71ffff5eff677523a12f1c37f0f0ffbdebd961ff3baebaebb5b06be2fd75cc672cb2cbb66666661b6666656597cbe5fcf096597d2d66f838383,0x393ad0cf76a3af0e9cc5ec72a1b74fe373b86a7ef00f7b162c58db8369a70ccf207def08533fbfd9dd589de2f1788fef3a12baedfc352dff7bdef7ffe9ebe271,0xcccccdf1db9edfda5999991f2f7f5df2b00c3f853e9f4ff95b3b709fb65efea78bebb947ff79b777761dd8be4aa6439db8ecc3a739ce317b162c4e9cd2e4ec4,0x37e7fb80004153200008d264b9659739ce73332b2b519b99927804be5f2fca12cb2c3f9fbe73f7ff2ed597db65dab284ccccccdc5d5d5d5d5d4d8ecccccccc8f,0x11d7e8cc00a3354a69b1f3a300a95b9bd4ae934873849be5b7dcfb0494a032e40746ccc820b551529ab6737063f40aa52e746f3d0cca5294cc00000000d1354a,0xbbf2435e739ce71c7c350a142850a1a9ce68f9d8f1a236739cdf92c9356f6adc16515110f2592e7b33bf39ed3949ce0f75bb99983ffb9fa35cf77bbddeccbec,0x2afe775d766666bac8abdd75de94d9ef7bca2a3354a5294abfd294a53c714f14bf354a5294def7bd8d5e8096d7b8df668fd4a5297b0fc3aff1808f0477a0fc1,0x6bac8f3bcb39dd7476669c56bce3b085ceebacd21978d5de696c55ce3f5295f1741b2dedaf8d5c8db960af1fa94af8f3baea754b2d575d7612cb10afd75d6f2c,0x187f6210853199eac62930e62930c566212767d5153ab6cb2d6715af38f22173bae8f36edb6f34b6fcd4ae7555aeb55519cb2cb55575d75d75d75d75d76d99999,0x33b3dd6edeec5ac6cfb13b171756adaa70076ff7bdef3a0421084257df063b7d557a2273bdf067621fdef7abad5fd8842127559f565489d5b6652daf3c904bef,0xc3b043e81ac1cafa38e21def7bcfba7d3e9fe700000084b2cb2cbe7c16bcf4900417320000000f256063071828f54e1e980d3c00ce6dfc6ae2eaea0f5c3a3012,0x32b466120ec2c66668ce737dd3e9ffde871b34e69f69824bf19a9e82fbdfba06353c964ab582184792dc06c282fa7c219cdb5666006810f25fe87438e38f2592,0x19cd2e4ff4c9f78d6cca008fe4ca737e23495408fec4afcc6963f71f69317b17c60bf2b90506e413bdf7d8651ff7df5ef9693dee8d425cbde67bd9bf7dfe03,0xab5d62891ed53abac577c7f46b6eaaaebaebaedfac8ad2aa1207896739cd2e5034ca029940932004aa0c8162522d24226464f9c80e64954f8ffc4b39bf526e0c,0x54af8aebaebaf61aebaebc192daebaf5d75d75a957d82c1e8b059c280c000e6b04ce82b16703bf343c562edeeab007b9aa144801a0500567154eaeb55575d755,0x727762689318f00012bb7b83463c0f6fb3db007b9aa144a06d254675ef73baec1d1d75d75d1d999988178a035d75d0fc8b2cb2cb2cb2ee2ebaebb7d6b3669aa,0x229a80c078fcab32bafdc59659633d0721677bbddffe6c6b3f352cb2cbe7c7603fe009f8197a62e00f7a02dee6909094d563f1e24c3461e310c059801a31ee1c,0xb457fffffff7d5ed0af000b7b7ce706c6896aa483e165dc5d79da75757575e7c80000000009e00000e878bc7200054a165aa5210fdee90965965c1f1de6bbcd,0x21e1fac0813dd752accaaff7d5ed0af0000665294a5d7555b3b33332aacd5295900000000005482c355a7bdd1aebac0bf79dffbbff0000000052be3ef799d0af,0x1697bd134e9a41cf894be5f2fff77ebddec8b1ebb96910ba4c7b9b08c9aae961ad0e8689b7da00212c7c355ed03fd6b0ac3e6bbcd4f35de6df00ac0000000caa,0x346884211d344b1f6caaa9d188424f2044f37a752f09cb629db560fe361796c59aae93307d75aa8cd57c6139384b70b46635c7fa661a96d0e148751b2f97cbc5,0x79c3ffddbdfc0d5ed206ee40ea34ee6aa1e937abb950a5b3764f0032abfddd252ed994a52975d75d75d75d75d75d767d5555555545b6fbbde364ec473ed514e9,0x8a9e6f839c64197c59d9f7ddeef77cd819d33332762108407b0003a5658fdf19d884217ec8d7bddcfa661b96ddc88792c90edcaccccccaf68f5eef738ce9ef7b,0x4e33c00042127236d9621890100c7c2b0ed89b32d747daac59f09c10ad9669024c4214eb45e0bad0e61515a35df782eca0762cdb3d8623da9acf93a5f86c27,0xfbdee8abfb10842571b6c914ebccc412d996ba5b32b2b10fc108421084210a655215555550d10842db330cca1dab2dab2c71c701438ec42108000f6074acb294,0x18fa35fbbbddeefbb94aac4892259ce7375757575c8000022580000000df204902bc1f600017175c83f8067ef7bde579f19faf5ed5ff087fb666daa006557c7de,0x97398def57abd4db53363b7b80000000015e03fd4b03d8b39ce7fe1e7c3f8b3fdd88901666d02c4238b1fe02c313f63535f1115a4c3717de91227f54728497b,0x6651f3cacdeebdf8679c26fdff6cddebaedc4915cb48904104106c79980b61078b20a6a6a6a6a6fd75c3b07fd1544e2c313c680314cbe290411fc5b64b2cb2cb,0x22108421279bef83690f1aaaf7e39aaf8ded56e9d5aeb57f6210849d4cfaa453aed5a94bdfad9abae3595d7355d2660fd75d6a52eb911ac99997be7b144f7d9,0xae1075c6333575d75a94a52ebaf7eb6667e3597e3595d75c192fa95b7aecd5d75d6a52955d6baebaebaebae0d5dbaaaae37df5295f15c6fb6bdb2619d0706e8,0x545eaf57ab300f9f1cc8ea0f75bb99983e6197524a1e4258eef77bbd998983b15199751515294d09cb709cb6b8063b91fa9a438de46d2de368696c552b6f5c7,0xaebc7917dbe7cf666f7bc0dc6af44cb6bb06738fd4a5297b0fccd39ce6a5294fc48ff20000008ee64d13540040aebaebd552ddf8d2356d75d75d598ccacc651,0x1b6bbec08cd53539a94a52fb7cfdee8d75d7c3aebaebaebb5b3429078fa61a978be3ff0f1fde01feb5f1ceebaebaed6c1af8be387fcd19ce71fa94a54e7ffa5d7,0x2cf965965df9c79dd75d75d75d7612ed27bee4089f9dd90673ba1f97465bd738d6b5e775d75d76b60dfaf877c266739a1a96442b673660c6aeace6a52801abb7,0x39294af8aedccb6b8ec5c1db1f00032a94a52ba4df500000008c646132000000099669900003da94a53486aaa000655749beb17c8ba277dc2332dbea98d295f1,0x582bedf1fa94a52f61fa664396ccdbb649f8fb513290a1d884210842147366558ce46513aaaaafbb4e21a2109f6ccccaaaa529400000aab676666666555546f,0xa94a52f075fbc978e388442108424ffe1e3fdaf7f7d5591259e1e073b10fef7bdee8abfb10842571b6c91e547ccccccccccff878ff33332ccccd333333cad084,0x1e5601ce738fd4a52800000246800000000d5dbe418d5c8e40c19ce3f5294a5f6f9b7060e0e3839aa529400000122c000000006aededd0d3ae735900df7d75e3f,0x54aae67c575d71d4283b63e0010cd5295ff20fe3b33333345b07f7bdef7bde97bb193a6367bcae449001955ffc0d927802babb7bbee969954bf7233555bc9be9,0x151b4bc70deec8024980c15eb376d7f78e38e1f614bcc80023f5295f15efd74fc08001ee6a94a528dd3ee527000032a94a37d4d6f74d575354466f982bf3d88cd,0x1b6baf264b6baebae6fd33e9f036582bc7ea52ba4d2f7b9a339ce3f52946da99b1dbdc00139b333337b1abd3117dbff7f4d5295f15ed94aaec4bc71c71c5b354a,0x1e38e1ba89784e97c015dc5d7817dea66edb483d7f31eaf0579b14d4db456af4b66649fec973df479999922dc799990ff9e6fd6657a0ec4f00032a94a528dd3ee,0x9041041bf116ec746f70f23c1d9888a9dd00178640e18f61120817dbb5125b323ce95355457760f6049f9040a6dbdc978e38e3871671a06db8bababa9be38e38,0xcccccf2b33307fd09d29c3a0e0e383e1a850a20e384b6ea446e7169ce68cf068609d037786a140aee3f1e736b32b0663ebb3eb1449a2beaef4dedc6928c4e448,0x5f624ace734fa7c2646ab1f39dce9dd021085ce9d5e7f7c1ded56eaba2b1befaaaa1a210859000000000000005b333333333fe1e3fccccccb76c3476e7b7f696,0x2ebbef4e739dc5d5d5d7fb5c7ff7bdeb3b53d0769cdb8ed717575666666b0a34e6ccd3294a3f39b8f2686a5910ad9cd240df2057811c82739cdf74fa7c04ad90,0x13b10b9ed9987a95e01def853aa529491ed510c4210ad955f6ac69de698db222714ec5097d2aaaa33965db24f06872e5f1084284b2d3aae8aebaeb7962bf9dd,0x110843cfbdd1aebaf877af7b9dd4f5f1ceebaebaebaebaebaeccccce1b5d7c717ebfe1e3ce65299bf332e87c23421085ce8688421085324f9cc4210ad2877544,0x1aeb0afa35b7ae71ac2b775c3e6bb8eef35de6d75abc1a15e00000000037800295f1f7bd39ce73175ef78ee739cc42108421084256cedc1fad9c071fd7d0773ac,0x6fd62f63942c7c64632125985cb101445bf2ec00b9125b9d4b46767a1a1db02f62c58b19aa2cb1243f21590fcca4299006c59033b9dbb22587059ac612c7c36b,0x2fba7d3e9f4f8f33cac03b1a341f78e24ac99d349e2f12cbe775d765c8ef46b6f7eb7456479dd75d75d75d75d75d7612cbe7e15990bda2bae5a95d6c1be46f91,0x3ef7a739cfdef5573a01f9f74fa7d3ffdfa8d3eed4e7cf66666b1a0ed0ccccd8f8ec941d938ccb0c60ffa6eed3bb3db1ec8cd50c17dd17a2276a9653711ef7,0x55e0d15abc1a15e000000d15d6ca2c6c3c784b2dbdd468ce5965965f5ead6bceebaebaebaebaebaebb0965969db29324745732cbf5b06fcef2fd66c3cdf4b14,0x5d75d75d1d9999999999999a15925d334eba240b4345c5d5d5d4dabda3abb227ccf32032aba50ac7212faf4ca49a15ed13d1578249d0af68579bf7df5dcdbb9b,0x34fbb9dd766c8ef5772f7bb7bfb9dd75d75d75d75d75d76fd7d4ddb6726996dfae6a97eb77b77e7a97eb361e6c7666f73aeba3b307ef7ceed4139dd75d75d75d,0x155ba756739ce739ce621084210849d59cda43559f555546fc6aa471bb7c6a564b2cbbd71652999947e733326fdf7df7dff144992e4335c8479ee0f0acb212fa,0xdf9c25db2296ab6d32b220a9dd15d7381d644820576655bdaadd5fdce7357f73555fdce62108421084afee65293daaace913aaab3e453917dd4a68688f6a9d7b,0xfbdef7bd676a860edef28a8b57cf6e1a850a1428503b2d54476666b2635758e6b5a8503a3e612e5b8a58011153fed6b38b972fd511ae799732c89041041040a2,0x206c5fe3b3330c3330cc4666309602bdd8b7b62f8a016088ac3b51d78c4e913cfc0601625a80173234bf0d89afe415e204459a289093016ecf62738ee40f1f8f,0xbb71d99330e735acd526b97fce746a6ef77bbe6bff1a1c666dafe2db16db6f2cb9087f36660ef74586ec405a5731e61d882da6a7306b7fce6c698d67eff41765,0x7eaaccfef17c0e7621e659a651f2df46f64cd0e13a1e9d59d3a92ac9d21a210ba222aee0ad97bd0e360fb7901b67ce9a518a3f50f86a6fba739e24f31aa7b4d1,0xaa453801955d29999999bfc71c2bc71c717bbdfec42108421092f1c716c986aaa733f49c4eafbe0cec46ed97725aaccf1c371676210842108421085c7fe5b87,0xe54fb93cce76dee4ead9d9be05555574a3a3f7fb108421084210a336cccaab676660f8ecccccd33333333337b555747ec421084210842101bb64c3c6cccbde67,0x66645ec58b162c58b162c40dcccf88ccdb90032aba4596596dee5552cb2cb57f73555741df53388421084212bfb8cdf5764aaaab7713b3f6844f4ac4e000762,0x54285139f3d99f3808cfb2dc613ec082a4e6a56525299999e38eabe38e38e38e2fdb3333c713326f8e2d99e38b66656aa32f97cbcdc919999999999949345a52,0x80103ef7bdef7bde9ce739ce7398bd8b162c58b162c673fecd10c39a9e9414b71b5031a0b8d4f9e2f623b3739bcff12f074fd0e6a739ce739ce73e1a850a1428,0x8bd8b162c58b162c7fc3c7ff7988c551a661a9cb51ca120f0f038bd88e0df2084b59e50721beaf00000000017b1e7806642f62c58b162c79f20000000000000,0x1e87a1632d91689524a1e3361aa33ae75a8ad6b20820820820820821447667e178c46868bc2f17a1a2f0645aceaa91fabe3ef7bdef25e38e38e0be215be15bcb,0x48904104115d4208208222090c49fa8d07b3234a2082b487073577a0f6549f9040a1ff71c70b7c3ef10410411ef343107223c3c0e4481d9728dd738ba46f444,0x346ce92ade1fb5539e448208ffd11ea6d793a22ca346b3674d29906d9f3a6972b70410cd466e307d699454e92bd3211528b0cb13a6a65193a79e39328b92bc,0x59bde1d999ace45999b0d00b7d56f4e2f62c58b114ec4219f8feca3c1d99beaad9dacf83b42b7f03b0bd8b160ff99a9d33728f901f4b2d328e83b5dd2d3ca4c,0x16a7fb81235c350a142850a1a989604e4691fa754027351d796a9d7bdef2d53def7bde02c0b08421e1a850a142850a3fc21ffde494c91a5a0e8f0a5a001955f1,0xb3f18e05bec3b53275e04e07039760060882a850a142812896307460018f68a5b3a6a75fbb3b2d6725a961a2e562ce7322d50d16d953468430b6739ce5c92dc,0x48d69cda2a2a28fbee9f4fa7ffd4a73e7dd1ed76b1bc5e33ebdb0dd880b4ae9fb3330cccc63f8f8443c96498ffd5df2b23e59983535350fb472d629c9d30cf4,0x8af0415f7167d77370b774b4996f77474b66794068fcd31a0fe1b6a6837bd5eaf53b8b25a2cc992db772b67b3bbf2cb8f178c87e019dc2c36d29265bddd1b11f,0x3cb52ca6e0f0745ad571448903fbde9ce73b8babababace7ffc92866654d4ca0d8d4c2e2eb9119f7ae168f9016601b13747aa312cc7dd3e9f60dc59186ec308f,0x12948cfcfdadf2006f9004bef3cf03469f74fa7d3ed7924001693ff7f2d73af7bde5ae7bdef7bde9d732d456b590410410410410410a2cd11c88a354329f8d0dc,0xfbefbeb333333363e06557c67d7732f768ccbdda333c421fce66c96df6ed4e7fbb8cf3c0f1ab8babababab515cb49f1249a3ea6907c6b2e7f06e6ae398a533e,0x2ccd21ccf2b3295956b5bae2cbbae3a875d0fdf07efae38337efbefbefbe9d0965b7baeb6dee84bb6565f7c1fbeb35d73337b8766f75d7dbdcc8f99f7df7df7d,0xf38000000000000005b3333333339ce652999991a6dbdd77fb666652f1c37baeb76ccc987399bf72666f75c9dbdc3b20ce739ce739cfdf7df7df7df7d6a7cf66,0xcd3eeb93b7bae99ca5337ed99930fdf7df7df7df7df48b7baebb89a5b3333cb04c1e7c839bf472cbbae853b7ba12cb2cb2ee309659659658289bf7df7df7df7d,0xccccccd9d99bdd75fb6664f66fdf7df7df7df7df66d3eebadb7baeb76ccb3334876ccccccbde9f75d7dbdd756a2a26fdf7df7df7df7dbe3b3333333334d57c6d,0x3735d7346eb85bf6ccccfbefbefbefbefbeb7236cccccfe7e9f9fcccbdcb2d3965d3eebafb7baebf328ff39bf7df7df7df7de784b2ed99b73332777e7ce6fde7,0x1e04299fdfdae07b3d5913cbe5f2f1e796739a1a3c88535a9cf9eccfb7332b4e553329c7eae94cce7398def57abd4db5399bea6edb883da32a783ce3f57488b7,0x3ffffffefa4ff5b4fed4ffb343b07ad60f3e7ff1eb48cb74ace63ea54cb1f73e6557c1e6d6526919b58c9afacc8cad8fc3932ac20029403fdfdef17c43d78eda,0x175d75d75d75d75d75d84bebdef08533fbfff5bffa75be67f7ffe3d7b07b3d77067e03fef7925cfc3ffffffef94ff5c4ff087f6c7e1e9956f0014acbde9ce73,0x16a739bf86a142850a0e80234f16a739cca525cc276db4b221db4b59c5d097ed28d73b41fc2448208208e775d2cb2cb555aeb55519cb2cb2cb555546f7963ae84,0xb162c58b162c58b1626fa51e75ef787fad9f03fe65bfeab7a717b162c44219f8fe2b411a182d95383acb8700923f39ce646c8939cc8d9ce76349ce762c6a6e8c,0x664c3baeecf96cccd9b266666598a53332f5c62c49322f])) (by decide +kernel))
  have e7:237 = n29d7.length:=by decide +kernel
  have f8:=S n29cfg (nx:=n29x7) q7 e7 rfl
  have q8:L n29T 8 n29d8:=(f8 n29d8 (G 724 n29g (Y n29j 319 1024 [0x2a54f13d24a3ccade1a850a1401be9489d29930376a34c94e8a5cc80caae9115325afecb53f96c012d51264f7c7ba29332e7c411a53664a1c1f86a141b223f87,0x1954e74d19fee95a54a5f55625bfc350a141bbfc5fea6ed518aa4b56aa3c3506da293f92d5025f8062553e37f25e1a851ce46fbb112a832fbb912a872fdaa2c9,0x1bdab116589c5ec58b162c4df4a2cb95d97b55e2c913ab715a8b1c5720bd89b22b34c0f9ed8b0c6bf6b1453e1b17b1626c8daebc57a2852d7762bf14492a84,0x23afb31f5d62e91738bd45e22ed0172992f932b641136c31d3f83c2d0749115ea2f11e8952a964b84b6410444708af72691b7c35da07d599d2cd303e5425cb04,0x185828b8c61e3071818b562a2891239fa854090c2f21e96b322c34be448239c8df74e30916e97dde8c2c5c25f1d578bccc7d519963eb8cc9778448208203a4a34,0x1e38e16f8786a1428ff0f1ffdee563e0f0f03f0d407fc47cf34ebdfbfb86a1475e74675e77e75e85588c4c0fd5297d8b8a2c049cd8697c820820821a2d478c44,0x916a737dd3e9f6a6e5c6a6f0c9f3d5a8cac1e739cf86a142850d4e6d8fb271729932d19495264a4e6a564d19c311a9be71a9c052739f0d4289db17b561ab33de,0x16339ff666820ed0c1d9f8d4f9e2f621f9bcf1a9c072739b162c62482ff79c99d79e29d7a66736024e646a5910ad9cd2da4f27b3913ce6fba7f26894a198f73b,0xc2d64cb9c5ec58b1e7bf3879f6aa64d34c9a995264a4f269e642f6240c2a0c861a99745e0992dd2fc09326965f17b4f2f8bd8b1c88df9fefef4e739cc5ec58b1,0xb6b1758ba45ce3771b98da44ed3464e3711b282f627776a14b61b96def86da44ee646ce21ad36f1a58762f62c4ec8a722ddc6e642adc6ae42cfc84b6a207ec0c,0x6761fb8e385be1e1a850a3fc3c7fe9489ef0ed8c1dbe83c3c0fc3501ff3a53af40b3af3953c03f0fc350a3c391f4cb4125b689d828dd44e2f62c58b16276d8c9,0x6691b64576990eae471e0f86a8a8a8b162c58b162a2d21b652db8d2db4f16b372247eab0c750e0f0e41c1ae1c70a2e12dc0d1c58e24b62f69e5f17b163348db,0x542889670fdee1f48f9627e3ec1cc8ef86a142851919599b489d76993a11ce8e6cc814ab0c75120f0ec1c1a2f6d2276c235f1ae952b710c69cf9938926f0d428,0x9ddf9f3b4b39d9b8cd4666331228913c7d63c71c49ce448e7e95d9d7bde4973f0f0d42851fe10ffd7bceb4e9b5993ab0014ab0fcde4ebd05cebcd6cf347c3a8,0x90410411e1d99b683bd7076a22d5ec8a3e65e74fb4f0e44847ca3fced73a1ac34bef2c6bf7854f90c3d21ebf6469161a5f22410410410411ce44b984ed778f24,0x16a737b24d8a8d4e7362c58b168e342f9cf222d116a734b93f1326e22f9328a63ef2a42f9ce6e44685ec48158275ef7bd35151ebccecebd09ceba3c3f11208208,0x14fe63674c64ea228d1f7bc214ce948f447a89a74eff17c7fe94a9d787b3bf513f97f9d2fd3a8aa75054f17c0eef77bbc74ab1c7e6259aad1a9b466c746a6fa4,0x587906479210410410410410437d14e8a5c8ae41d1d58ddc17b731bb8dcc5ea2f11d08e747363531968ca48a63ef1c68410475ef3f73de17f5e54e75efe9d6f,0x339e4ea4c9ba99419326b235399120815be2cf16a8b445a643f211903cea08904c63e2c92108fd45ea115e2343154907c7ae34cf45ba2db1a8363d51e98ce4,0x9bebde532605d6976bec1e2b90741daa83bf1072240f35ae2d927384a347859642b12b4466aac6a739ce6f2c99122e2d2468890410410410d4e697285264dec,0x162e4e62f62c58b162c589b9cdbf8d4e6ecc6a9f8127c1f329cc5ec4da993876b212d50a5b0fcb5fe8d70fcf5063769bbe103f376c448525a448208208208208,0x2a046e527c63e53abaed8990acb48904104104104106dc08e0c4fe5b0fcb5da8edceaebb5e64212d6ae32b1f98e3c2241b6b86d3231a9cdff85dd0ce7385a33,0x56682fc0fbcb34c0bf71a2d14])) (by decide +kernel))
  have e8:24 = n29d8.length:=by decide +kernel
  have f9:=S n29cfg (nx:=n29x8) q8 e8 rfl
  have q9:L n29T 9 n29d9:=(f9 n29d9 (U 512 56 [0xa2506ad51a3d02ab4fa350ea74e0381c0e070381c0e070381c0e07a54fea94da4d0aa54ca4516a14b0381c0e07]) (by decide +kernel))
  exact AF n29B q9 (by decide +kernel)
def n30T:=0x1bfa5a001bfa5a
def n30R:List Nat:=[0,1,2,3,4]
def n30E:List (Nat × Nat × Nat):=[(0,0,1),(1,16,18),(2,0,4),(3,5,13),(4,0,16)]
theorem n30B:Bp n30T n30R n30E:=by decide +kernel
def n30z0:List SliceD:=[(0x55555555,4,[1,4,3,2],false),(0x22222222,3,[2,3,4],false),(0x33333333,7,[0,2,3,4],false),(0xcccccccc,6,[2,3,0,4],false),(0xf0f0f0f,4,[3,4,1,0],false),(0xf0f0f0f0,4,[0,3,1,4],false),(0xff00ff,6,[4,1,0,2],false),(0x3333,4,[0,3,2],true)]
def n30z1:List SliceD:=[(0xffff0000,4,[1,0,2,3],false),(0x11111111,3,[2,4,3],false),(0x88888888,3,[2,3,4],false),(0x550055,3,[2,4,1],false),(0x3030303,3,[0,4,3],false),(0x30303030,3,[0,3,4],false),(0x330033,4,[2,4,0],true),(0xcc00cc,4,[0,4,2],false)]
def n30z2:List SliceD:=[(0xcccc,4,[0,3,2],true),(0xff0000,3,[1,0,2],false)]
def n30zi:=(@Index.branch SliceD 8 (@Index.leaf SliceD n30z0) (@Index.branch SliceD 8 (@Index.leaf SliceD n30z1) (@Index.leaf SliceD n30z2)))
def n30Z:List SliceD:=n30zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok:AA n30R n30T n30Z :=
  (zAppend (show AA n30R n30T n30z0 from zCons (mkMap (m:=0x56930) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x64301) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x84317) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x53069) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x84163) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x20846) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x4603) n0B n0L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n30R n30T n30z1 from zCons (mkMap (m:=0x18634) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x46200) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64311) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x40260) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64103) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x40207) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x40612) n0B n0L (by decide +kernel)) (zNil))))))))) (show AA n30R n30T n30z2 from zCons (mkMap (m:=0x4613) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x10634) n1B n1L (by decide +kernel)) (zNil)))))
def n30C:=(IC 51 (IC 19 (IC 3 (BC (JC 16 3 0x84110)) (BC (JC 32 16 0x41890c594824471428b344822451628b4c6350a4c31658c5b0ca2d9650))) (IC 16 (BC (JC 32 16 0x892394590c8851a4844322142930904a351a55b16c338d2294690491a28b1ab8d209b311488196444cd2)) (BC (JC 32 16 0x6546947a2c9159a4c2852236294691c9048a5124528f219104790cc84825124122061944b349098648a472)))) (IC 25 (IC 16 (BC (JC 32 16 0x8f21d21a3e98f31c8fa6acb2e4872c3922cb166351f50ec3a43ca0651f38)) (BC (JC 64 9 0x28821581a4465a91da846169a1960659d9))) (IC 16 (BC (JC 128 16 0x910111c9039477244e5c46a1328e4264c0c5898a1314162d6c5a58b0)) (BC (JC 256 12 0x88478122818078467145717068605850)))))
def n30X:=cutIx n30zi n30C
def n30t:Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[]],[1,3,4,6,9,11,12,13,14,15,16,17,19,20],[0,2,5,7,8,10,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp:TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg:Cf n30R n30T n30E n30t 104 14 18 n30X:=AE n30B n30tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n30w:Code:=K 129 0x1ddb27264f252a35d1c86eb21b497c918 1024 409 [0x39af848ded33cccea4a727d92de1779af55148afa991f47cf8f561e688d345eb29e4fb7dff59ed542281b2ecaceadf1334af3d0699c32c3a0d3be0913def8b6542f1ae7fddd1dd372cadd2c50dc36d4bb89]
def n30h:Code:=K 43 0x7b0e63351a4 128 585 [0x33dbc13344bb58ef80940ef13470f255b8cee82]
def n30j:Code:=K 109 0x1fb83a4761670e963e1529789e14 512 455 [0x19ffe23f897bbe63fcfdbd7e9f0133f5f7f578467f00990ff7f5f6157c65a017b7e7e8fe7f7dc032ffbff1fe2ef94b668307909400f17d3e5e72e12fcc64]
def n30g:Nat × PackedIx:=PX 128 33 16384 146 [0x2ed5016eae7cf56edab99efdfab6addbc956d55bd7adb30576e82b80b060c78c15c055654ac990000972ed5a66cee5c060e64c040aeddcf9ead5]
def n30d2:=F Wd 989 ((U 1024 51 [0x36dd388d]).take 3)
def n30x2:=(B n30d2)
def n30d3:=F Wd 989 (Y n30w 1005 1024 [0xe00d57e95b8e3a01adb8e7b55cdee3cf89bcf9e19f5c217026f1b50bbbed7ee3bb3064d675836cc231c2c30d])
def n30x3:=(B n30d3)
def n30d4:=F Wd 989 (Y n30w 1005 1024 [0x3d89831e7391bdce864d675d0afc1b6cc204246276c739289bb1ce310363e313f43fd8f8e161b6c1c94c30d8e52dacf8e179d0db3008b63e385831b1f1c2c00d,0x1d5fa97da89de93b92d7e85f4f3e4b5f8ed67c64eee7c7b79f1f16171ce317363e3858b7b1f78da85c1511057c0a422e4af43d7b04ee2ce4b9f77d509b76aba,0x6306a89a5d44d4d9e7d2f6cd71f4bafd39698f7b1f0631d36394a838b1f39dc79f1daf3e3358d1b1f1dac67d8f8cd6336c08ae5efaec4eae02b49d50855ecbd,0xdace72046f622ce345f639c68b6c738d14d8e72cda5239d68d2d8c071a6a3a1615fbc69d9c344b3ac04f6e306afd426d7f3655f92d7e7e34f391adfb9f18376b,0x9c73a2adce72526e39c971b8e7257847392e72565b840848d1b8eb94b9f2588373ac04ed4740ece74b59b6392cd4371ce3527638052a08e71a3fb1ea1d9ce,0x1af40355f82c2be57f0afdff55f7dd57dd755f71d57da755f48d35e6d7da88802f621179d79e5bd426e468e66f04e374d442c52c10e4b9ce897739d10ee739f7d,0x4432697021935371e56af607673b9bce73ad2c79592b2c7037cdafe1f50])
def n30x4:=(B n30d4)
def n30d5_0:=F Wd 989 (Y n30w 1005 1024 [0x1e4ed14ce48ca9dce48c93dcf50957a055ccb57328eab99234ebc994dbce659f1739c6346e7431d792db30ce48c33d08b639934bce7253ce8630063639d2cc01d,0x18e71940cf639d2cf0e2332e01a1c65030d8e74b3ce48ed61c6533923db0a3638055d1d2ebce9fb6be57df56c9579c94f3923b8672479ace815732ced6738c1bc,0x1e714dbcf88ed78269f119af3c98aa2623afc5b62b308f88ed627ec7d22c919809db1d72479ce3299f118ac4dd8f88ed623ec7c76b0ff63e33587db1f119ac38d,0x44e82be052116ae802f57a19d75fc6ef7c6ec59572c557ce771579c94f392346f3e306f39c68bee0871a19b9cc9aa269167194c8b38d05dce7126b3a1abd7255,0x1eae757f7ce4a70b8e7118b5b1ce2315b639c46296c05e857a126c0bcab9934bc0bcab9935378162ca84d22cc8ae70ed573ebc59ce4b9ce2843739c565c13beb4,0x2ae7d6af9c6e2af392d792b29e72470de732cd067322b818ebc9a0299f11daf3e2335e793b8d623af23402be2c7c466b1af63d4575a05e55cc98f39c68068d8,0xf56f2be7591e7c479a15c743579d2cf39c6533e23158e9b1ce231cf639c46396c72c557388c71d8e7118dfb1ce231b763ae55cc8ae06975e73375e713d572c5,0xe23cf88f1bcebf7f11dacf88e1bcf88d067c687ee7c652d71d0d5fdf3a5d44ef8195f5148f3e23b59f1a1db9f194cf88d359f11ed9ae3e23cf88ed0f7b1ec3b,0x9c59d740d7e0effc0eaf5ccbaeb7cab9a434abce4a79c91a379d03abce968339c68dee7a8757ae4ebceb55e720299c91927bb71f118fdb1d0d5eb4fdf3a5d7d4,0x639d2cf39c6886e738ca165b1ea1c59d03abce975f996e23ce71a1db9ce3289a810e232bb604388ce11ce32854ec7392993bb1ce2324f602f3a5e75ea1afb0,0x3df95f7ec3bead95720b573ebd5e7571b5e7516bce22d79dcdd79ceb3ce719379ce3c6f39c6f0ce71dc339c79ace64d5eb93b59c02680a47388cbad8388cb5d,0x12469c6c7392e7c1dff81d5e01975e733751348b388d04738d1bd8e71a2fb1ceae34f39c64da21b1ce3c6f3ae4ed21fb1cea29a1db021c6866c700c9513b0381d,0x9da8e711ae1b1d72ae711e7247696fd8e711adbb1ce2ce55ce2359b639c46b06c1c46ac6c700abcb788e1b88d6821c46658e711a9fb1d738c1b8e711a73b1c0,0x1e725af3a1ad])
def n30d5_1:=F Wd 989 (Y n30w 1005 1024 [0x3ce9234de11ce2373f63ae48ee11d72479a8e077f58d2468dc740c9b39934bce725ce4acb9d740d7e0effc0eaf5ccbaf5cce5b5d6f9575e5b572c557367691da,0x1d5f996ea2d78048b510ea9f6a21c2dd7ae79ba89a459ceb2ce5e7455b9cba75fbe01c973e4b106e73a1adce72585f739c5096e738a0fdce713f7b9c0256538,0x1573dbdf37bdfe237bfc3ef7f84deff07bdfd637bfa86f7c35d8917dfd337bfa16f7f40d2a1348b322b9c5f55ce17aae709d57376eab9bab5426916416ae6c8d,0x739d3f6e05ef81dfa855cc999bcf0379d396e747bce947704ec4e55c82f579ceba6f39f5eaf388b23ee75e56aebab66bf86da8ae06c5aae5f2b57cdf55f35d,0x1ce81d45ce81c45ceb806bc032544efdbdd3c0dd35bd3a3dd235a09fbf61dfce74abaf2dab905ab9f5eaf3ab8daf3a8b5e7116bce75cbce5d39d43ee75a73a84d,0xf95f7ec0c95e64beb6bea1f5e28f50e4b1d0b0afdf355f78d575d85c0afb5eabeedb50d7e0effc0c95e81f5e])
def n30d5:=(n30d5_0 ++ n30d5_1)
def n30x5:=(I 256 (B n30d5_0) (B n30d5_1))
def n30d6:=F Wd 989 (Y n30w 1005 1024 [0xd438b3a07579d2ebce91f6a174e01ef993be7d795ce2291e1c4665ce711a0ce7194ce711f1739c4600c6c7388c16d8e71181db1ce2300f639c4600ec7388c00d,0x10c3639c46176c73df326230a363a07579d2ebce9236bc02aeb4e069ea1ef9931579c5653ce711bc33923b59ce32987119c339ef9c47b79c91f1739c4660116c7,0x35f53b134eaac2d589f4f57167be64ef905e57385b5739d6479ce2332e7388d06738ca67388ce19ce2dbcf88c56611ce23137639c4620ec7388c33d8fa700e23,0x103beaac2d5c6be9f3fd3df3262af389fcd3ce711ba1b9ce23cd67388ccb9c91a0ce7194ce7119c339c47b79f118af8b1ce31a3602f2ae64c59d0d5e74baf3a9b,0x79c2d91e738ad67388ccb9ce2af3df388d06738ca6dc75a7ef9c476b80ba7ef9c466b8e64c479ce23b59ce23419ce23db15c73df326231d3639d2ebd72ae6457,0x739c680a472d5f388cb2d80b57ce234d47a8711e7388ed67388d01c239c4654ec7388c91d8f50e2ce81d5e74baf3a51daf5cab9915cb5616afa3de7be6e9dca,0x31cc98b3a07579d2ebc02ae5abeaaf5bfa7034f6071579c50669e7388dd0dce48ed208e5e71a21b1d738d0fd80bce343b63974eb40bfbe077ea1573263ce71da,0x4e975e74e5b5eb957322b96afaab0b57e06fd3807be64c476a39c47696cd8e5abe711aabb1d55f388e1b8e01c479ce23b4658fa700e2353b639c60dc7388d38d,0x4a00dce713f9b9ce2b29c72d5f388c9b8eaaf9c478dc7388de10174e01ef99311ba1b1f4e01c47708e711e6a39c46e06c72ae711a371ce236ab6399316740eaf,0x3cc8ae713d573876ab99306d572c5573676ab905ab9f5eaf2d5f3ab8da85abe7516bce22d7ad381a7a87be64c2dd79dcdd79cebaf3a90d2ce725ce71421b9ce,0xfb7ba7b5ba7a9ba781ba6b7a747ba46b413f7f99dec2f03bfc36f7c0e077bebd4efec5bdf95f7f4fdee2fbf61dfd077beadf7f39defe71a55d796d417e65aae5,0x85f50d7d432628eb40bd057c0afc06d457f81af40c9b3974eb40bfbe077ea157326979ce66f3ae01af00c95e58b513b])
def n30x6:=(B n30d6)
def n30d7:=F Wd 989 (Y n30w 1005 1024 [0x1d9ce979cba75a05fdf03bf50ab993579c2d91c7388dd0d8e711da8e71199639c468239c65239c46708e711edc7388c571ce23e2c7388cc239c46116c7388c18d,0x1e81])
def n30x7:=(B n30d7)
def n30d8:=F Wd 989 (Y n30w 1005 1024 [0x3ce23])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L:Lo n30R n30T 9:=by
  have f2:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 1) rfl rfl
  have q2:L n30T 2 n30d2:=(f2 n30d2 (U 2 512 []) (by decide +kernel))
  have e2:1 = n30d2.length:=by decide +kernel
  have f3:=S n30cfg (nx:=n30x2) q2 e2 rfl
  have q3:L n30T 3 n30d3:=(f3 n30d3 (U 128 73 [0xd1a3068]) (by decide +kernel))
  have e3:14 = n30d3.length:=by decide +kernel
  have f4:=S n30cfg (nx:=n30x3) q3 e3 rfl
  have q4:L n30T 4 n30d4:=(f4 n30d4 (U 128 73 [0x55ab8307005d09e0d157755ab56ad5678c13304cee5cabcaaedc182e43d572e60c9b2e00c9b2ad5abb6ae7d3d6aedabab4f3d39f5d5bf578ee05a2e5cdf719f0,0x55eb7c073d600064677f870dfb99b3d5cf4dc277ef82]) (by decide +kernel))
  have e4:124 = n30d4.length:=by decide +kernel
  have f5:=S n30cfg (nx:=n30x4) q4 e4 rfl
  have q5:L n30T 5 n30d5:=(A (f5 n30d5_0 (Y n30h 104 256 [0x11d2dfe4dad568dc5488fffaaaff00368a5baf35b6c746b0dd60b3d55103622e5b63aa4b53c559a4d3df56a78af529a9e69604447fca5287fc44a5295f594bb8,0x94a5a924922ebba3ab64ecd7aca979068d03085a2be89a4bb7bdea907393c10b93c1ce2f36ac9b5b4efa4afb7ba97e44454ad29ffaaa27f5fe02539b9b562cb7,0xef9ef7df739e68354a73e7bc43b31e08731e0d6cb62abfcab65311ad80c5604452aeb88829159b4e27c6124fd13e309249edb4acd85ed959b7564e6da9ba3ff2,0xd56f3717aeb595a6e49e5ff949240309525249a0e4a5de1ffba3da6556b13bbffff0a4210bc3af817f5b413c1cdbfbceed77a6bae108424508421ddf9e228421,0xeb16e31eba9101a90d94f5d68bb0aac2bffd75eabfe05fd3abaa387e4434fefeaa8a57e700e8d51ca59b808e3700471381c1807c4df9943a9f5ec5aecf6df1e,0x1fdfebef120920dc4132f5d7798720d77c335b937834b18433110e41e6872ae49e8d6dce39c1bd488b6b28f5d615c8bd410d575e3de0000d2c6a877514f6112f5,0x67d80250b12ce4c3106eda34685ffffb778a1407f8a000ffff9f62be8d19e7ffff4675d51575ea71d55039c5574345a15435df66b90ae6d87179ba67297f14db,0x122155aef1ddbb5656ce8d15abb0768f1a15543fea5f951b2ff555294aa1ebb2aa94bb996437a76a9454a91aa5d257c895ff691533ff0868984207fff8f2976,0x1e16dd5c0eb49fd568bdf6bef3c564be232a386ca8af84eb25af590ec1e37eee1fe0e0d7375756ee1d82ac8a9f7bc8d6baa6e8eaa9d637361fda8f5d2628c33,0x6aa877a22ae38e03cb65bd1b98ec2b36ee18006038195556ffd96eced9da3b57b383d2606c94a71110222c67ae549555ad4a7fcb29ffb5bbeffe594dbab4dec3,0x310ea888a8523a1542c1e38de3a126fbe376ea84a]) (by decide +kernel)) (f5 n30d5_1 (Y n30h 104 256 [0x16d7a458c2770f6d7521aec2f9ebaea36847a6c8a298223e0bc71202ae99c55e3bb6d8efdc4bbe606ce2f85d5157ba0280ceebce466f5deb0fed57ae9bfd86a8a,0x128894be0501ff248d6b5b248d6c926dbd7a056a158fa86d32d5bcd72798cb72dc3e5d73c6cb42a86836869d973d94bb4a3ac66baf28c62ba67a8a326eb11dfb,0x3b9486f3ce0df71b8df721be6b10b72dc6e269908e732800a5284043b6c0543ce636fbebb036fbeb30001b81b8c00275cadf7adf7a070b79271392a16e5b957,0x4210877d75dc606fb842175d708575e09ae00ac63caa5fffff97fd7bc3faa77ae8a89ffd5573aaa817f555b1020000080af9c7e1fdfe7d736dc2d0b85bc9bf1b,0xe7355b021bec002b65d5555556ba]) (by decide +kernel)))
  have e5:375 = n30d5.length:=by decide +kernel
  have f6:=S n30cfg (nx:=n30x5) q5 e5 rfl
  have q6:L n30T 6 n30d6:=(f6 n30d6 (G 479 n30g (Y n30j 104 512 [0x56b356baf40749a52e5ce739086b3cfcfa5bfaf5c1b20a90875ad66d3c8af49445141d26956d6ce739f345f9d95c1b20457a10d6185adf6c35b05341d2694b97,0xd3ac9881fd5d17042026b0e85df5cab46fe3aac6a1a0e770f3355f9ce6cea367b1bc335999be3763ede8fccf9ae68d39d669a20feb5d0bfeb2e5d73172fda758,0x315acd3457487c9c6042d6be751e8517a55f7d6b04d704afad7bda3c0a3d7bd85b0d6b2e6ad66eae375944bde426361b824cd5d0bbf3d0b4c5d6f335d93b1b18,0x4ed233a4f36480919cef02a3394486c77a1e12ce411ce73e70bf67e761f667e739cedbbf79ae6e8db7c9b2f138aae06745b54358b1a7a7e78adc2d6bedcb3827,0xf899fc716188fc25bd4c20f3783e47cf776bd740d5d1b19af5eb71aacea3b5de5e73bc9c63cde0f33fdf9ce6be6b426b3334f807c062bd7975061c6468ceb1b6,0x1e1d137b7a682a08026abe6b0e739ce5789fe73bcbcfb2f54269d9f9ce6c8fd37d090bd9ce7bdc28a739e1e1074e15ff3c19dd333c5e2676a24371b84792b1a3,0x9d0d1a839ebf9d0b21e6fa22fce73582f419b021870bf0a1647719fc1b39cf54cdd7e758f91fc9ff023f39e26e30c4da0ee9c2424f37d380e91eef0020e89a2,0x484230d9411b02b5adf4374530d62d01d20092f0fcd81a898d99ce8bbf6fa32fce7ed82f419b0218a10d80a8aba7a6713585ad6c35ad829a0cd8111590e6c3f,0x415a8288278aed8ad6b6456b5f85def4c49a8ded9f5ff247bd333c24946f26a6b3fa6e4951625249c0ad95e2b7d0dd1cc35d7a03a4d2972f96d6549d619dd7,0x2454cac92bcd62c7b7dd36a74bc7df7e4f0f89e94b0307773381712aa9bd471b438d525d86712369f493a4c1052e9a9e40115bdd91d4cfbf2fa298a26d93f27a,0x156ca2815ac688115ed15b5b5dcb7de6a5d30d531d53a126c12e5f29746c0b2b65aecbe35856c71d63e62e9d740457577137698dbc70d5f52dc35879703fada28,0x68c82b7b0815ad3b7695691d3f66e628874a52a669b969514ab7d8376866e9ba299a2954902b38e7033517675f77d7d2d2ba51c0a5028bda9fd33553b37efa56,0xaf977165af79478347c062b022957388315fd15ad7d2cdaf616be5af5b475d47c93257f2ae70b85b85ae75071da9ca2a6815ad688278ad6bc97dcd4ba61ea63e,0xa1772f22772ed946511afa9806d651b374b48082041a68b0e4466a8a70410a82a30a451630115acb3a2cb9040955f02b081f248114ab9c57d83456d6d812d81d,0x26b3fb5603bb900d9be674077731022cda3dd6cfa20b2e059902e5cf7bb972e56fae418fe792739d437e739d876dffdfcaf6391bebf935767b6d2ea591dac2bb,0x6acaed568ddb5a3f69f6cc78d7b59db295e2bf2bbcee5af776b4d88ff773381b921c4f76bce6674293a702053f67e6c8f6f7b4669c6f6fe2bde76956bbe4950,0x16518f60a7daf1f640fb8aeedb5ab78c84cff6d4ad3ccfe5e61886d5bad28ec9f8ed7ebebfe7ebff0af1af6b295cfb823f3a1fbe47d969f9d7474fb7e99fed66,0xc2dc797b65b0172f70ed9d81dce139272e29cb8672d99c778e9a2e35deee29c82409aaffe792739ce76d5fb7dc97fd9c5bbc949a77675b62476db5d1b8e1574,0x62beff7985829facd1b60ffa128f2ebbf69c9abf17b952579de1b2d14c27e62d1bf795959f2c4c5e3c6ef0e2f42613f3175dd8aec91daeebb4111bb6438917b,0xb0fa9f11ae384fea4358a93c39ce743897bce398f191806f5aaf99923fa27677e5f9d1d7ed09947ccb95fc89bbfb4deff3b527dc765cfeaffb6f1a6e47ecbf6,0x3e7e73d30361d804e396e2f50e26050b049c9c269d3f9ce2b56652132e53fa46fd2f1cf06ad03b2e7f4c2efe674ed07bf66117e739c565668db07fd2abec3da,0xb2085f7048c42af1f8afd5a43c44ec75e8e34424f511a1d430f8182354e08b407ef3e2369fde43387d0414ca71290c0a6b1080d071cb7fe981d6f06a982ccc2a,0xa164655ae115ae70056d6d2e46629d9bd67104b1fb2163462a500ba3d8d04704a5cd3747928ff0d9087c0ad6caf5e85e65e2b412e3b0d0ebc4523f1dbc0a2d82,0x19c604456bf11159d28cc962b8fcb89c0ad84f7f8f2d74a82c849739d04ab5c285cb811d8cb5d36fd092f0476f6f10ade394116e9fa3d5319bb015e28ba985470,0x6fb58e3c508d322a95ad686c35ae107081115929d782befaebf4d9bebd6ba1f14d0748027af59da8f55e2337d6b3ae4afae71b8189d68e4b504b5c528ac03c7c,0x513872c351a1a9d0c30ff4cb2a58c774caea6da65b21c49f7d36f58614241ed49efe99354b0da64b5bca650d2a916f28bac77e198a15243e094a66e17dc5bcd9,0x187b52214346a3f7c2ec91fb62a2489a964430ccacb0f4686121e698c887d3291f2f3e24ea0de43387c0c16ea082e559e9c10602b353435a9850e910fcededd02,0x3838ef78f0f739e4b433ba135846db30b87275137e8abf7d0a6bddcfddcb5e72846c89a530a8953ddcb9733830521c4a2722a19cdb70c3b711b2c3387a955cb9,0x1621fc102d22851e65cfcf4ce93be23c3dce79344a344358aedf498f290e739e571e792189bde1b336679e123c0239fb9bdcd9fef3f3b679b510a63326cedcf3,0x495e6137ed2edfa8475ac5cb7e98640aef2df64797b5ed7320bed888d7eed5cdc793900ad6ba17656d75193ae739cf2c8f4a90c52665c39e7858f018e7ee714d,0x30015ea977c014f0075e88b33333a0e16521fd901504cbdda70657454aaf76c30c52863f3b70c36dbd9bb42d10b66a855a7ccbaa489d52101f22ab8e255a5484,0x6af85493a93a4151776f30b5bb509d35c6cb4c972165eedac2a4eb15eed8cc5a9090145a5be49367aaad01e498afafc9545e4992bebfd93264c41b3e49932513,0x170cb12805d1eca85b4cd943f73abd63653a6ec652b0f29ac3efd5e5c6c775221c4f6fed8292752748c40ead59602c51c274b6aadd971b102117ff79719cab4,0x56b657e8497af05ad551e66633970a166db592b14f4a5aa91db2b743c8cab5f5d76fafad75fab42e5d2d96629e69aece09458969b1d4cdf34619a34761b1bce,0x6009ebe15e143f32bc5d2857ef560a0caf5e76f8189f2b84b5aee9200fde7c9c604456bf11159eeb6c956b7738109eff265ae95a32125d96c92ad95e85c08eca,0x6009ebdef7bdef37d7bc1aa6af66e6faf7b3b65d661b9b4322b42c7bfb65da63cdd18c915aac37ebd6ccecc7836408af0869d782befac579bbdeb5d0fdb9f074,0x36f3a556c67eaf14d2056ba0b42fd616beeca4985260e934a5e028b6dbcddf44fb5de99c0ad6ca172fd616b92ca0b43e0e934a5ebfe73c565ff39cf460b4074,0x17f6c1680e934a5d88351a440c054411d339b40ad814bf585ae8cb7460e934a5c59ac0ad85b285fac2d743e2f41d2694bb1522fa084ae555d0b9eaf0b4f34f552,0x1369560acacc9d0673d4847a0994d89eedb61db084eeb5c95db75eecb8d0e906c497fb4ac3acaf4905486d56d5497199521b134981611d9f7e6f02b6165d0e27b,0x3ddb960aee0cd557a0d95326644c7ba9570377448645fe066aaa6eab895576aaf7a9d58b55b9567a7065c7d783634be7edcfbdef5bd517a401ff27ae3eb16b27,0x7112fac2d67fc4e63eb675959b115ebad7e456b785ddbd619dda7fc4e23f6b31d7a32bf8ced9df8de5f9ce739ebfe73bd959b10c8bd5e95f0077be1279fec1dd,0xd7c6fe7d58c8f0a347cd8963be7f431ff13bbc73e6636221a57c6fa6198bba7ef9fd047fc4eaf1ce998d85eae3c6f6145975061e1d37373c48bd447f86e24157,0x5f020b4a6d152040d877bb6da6de7d536a05ab2d8ae9e0c8713072d089b4b7aa6de7b5bf4240b55cddbaa0e85e9e05d3c2951f7b16a1c4f6f3fe2791fb598c94,0x61d7db808171edd0bd2075e0dd32fc3f8332e37bdebaab5ebf4d9b176def839e845efa5bf53df5f6e04e0f7c318a4a4da56ded35201cf4b2739cf015e73ce0f,0x31b585c0fc3f6ec7dbeb89c5115ad6b5b0c9c535887f0ef6e2f96e73d6a1627a6d553c29864e793c7c647ee463c872e321ac57fa9207ca4f395ef83aa844db82,0x1cb6f66ef2db12476eec8f893def14f061c57bde6f5714374361bc688a80b5343bb459fcdf475c4e288ad6b5ad6739cf0ec2b9f6fe6b3dbfcf571faaefdbfc3bf,0xf7657a0cdf475c4e288ad6b5afbd2d6b7bfbef2419061b36f7bde6de0fbb486ef7bdefeed8bdef79bebdef7bd6ba536a656a1b9b094389795dd75f6caf4091e5,0x58cfd12fbbbff09d2f7beb9cf0657ebdef37375714ef511b8af30fe142aa78c1eee188b2d338a23d3def7c1905e9e7bdc4e2858078ad6b03ac2f4d2d036aaef5,0x164e739e260765799b3610cf9a8d19a7cf562959bf47c68bb26f76da6db6b0e06c192398c4d3366c2183438d71c3413d58a5623586cf1681b0ec3b17290969090,0xd4843bd23b1e30d6055965799b3610c139fbfd056d1f26fce6b0e1fc195cf3350c21d4e75fa5c7f18ad737f917e73586b823830599b3610c139ea78ace8f8f57,0xc926315776c68b38e036da952a5ac4c2d74a754cb54656f97049d938b382208ec2a73d58a53ca9864eb81d93213a436b8c843c3238be4222ff09909d872e387f,0xece07ab6cad9c5e8bf9c517bc3f39cf5badef153cda1dff017c1458d344a9b602c6d8774f327bdef83a2877d7bde6e6cdbdef7835655eea2da6373647e56db1,0x3570b591c6d2af493aafb3e8afad7d6b590888aa0ddb2fb8ee645ebb3999548421aeab02a90973aa4366cd9beee1b6b777bdfd8baf7bdfb6ba0f70769034f81,0x20d7716e605ecea7055c52335b6b75bfaabf62775f5ca226fa9908c909b681b36a917c1b06ac7ea93a8cb9575c577425cdbbb9715ddced672e5cd5c52a1732b7,0x6dd23a557b47ef30c3dbbaed16db6ae1615da21861ba4889b37ddccb6345cab7f39735dd5bb817f79d5c51e838084d0aa1177e55df857700da0e36e4b9b415,0x5fd69f264c99201beac6fc93d7bc92b2bc93fd4a8ddd2adf57a72faff57d9f399adc2fb8f17d6b5b893fbcbcef2f7fcbcb972e5cfcbcf773d49cb97351a35746,0x9196af29319e7b7b7e7fe1fad7f385c73f9fc693cce6ffdb8a2356a6b4bf8e5708f3861f11e1fab6dbfe4776f888ac929a1e7d09f6c8c3b6cf393264c99327af,0x564e93f3908b71fcaa8612132f7fd49e548be4])) (by decide +kernel))
  have e6:252 = n30d6.length:=by decide +kernel
  have f7:=S n30cfg (nx:=n30x6) q6 e6 rfl
  have q7:L n30T 7 n30d7:=(f7 n30d7 (Y n30h 104 512 [0x2dde6e6757e6f694a5294a773cb2dcb72d8e2f1d9b7486d70f4e14e0ca74654efb9e1ee549d9b578687276e2ed9633933536cc59cd9b1b5294e22911ddefb6c5,0xa19fa01a5294a529c516cb1c71c766b779eda15fe27e67d68468178a644914cb14a1dfafe697f3c7ebfed94a538b2448978e6c6da099adb640d06cd8dbed6ecd,0x3148e2e54c34ab2aa1a75953beea67b9680f279a7d9a196a2e92d46d40f43a91c9334d348b93269c69371294ae452252bdd75d75cbfffb1fde43b6ede7c79443,0x258e5ab34bcd29ad9ec9d72ce739f62592c7662ad62d24f3216b3693794a339ce73a599eda89a6d9ce7897694a53b9ce73a9d9c8b72dcb74cb36b8a96a170e7,0xeda66f6dbcb6112c9db451eda44f6cab6739cebab59f1e576d70f2739d72ce73ab9d1a3468e2739ce58e38e395833735bb59339cebabde558d74d68f347125e3,0x4a16833532d2db45e8bc48b93d717552d47d4a53b91489acf7c54b39972fb6db6d8eab6739ff6db6d821db6db6d8e946739fd80d7ed84d82f0421d8e739f692b,0xedb2fb69f3dba9db6db6da22f6d237b2abf71a6e74fccfadaafacf7d563ec64b4a5294a53bb6192aaf7bbb35c693912ae365c8cc6cb6ca6d47d6732a77ddaef7,0x5d4f640374bdaab9b9deb8dedd0f6a976e67ab8db25b95b91a48888abac88888888a48c8b6db1fdedb6eab5f4fb6db6c10edb6db6c74b36f33b71f7add78210e,0x397a3c9d5ef2f66f27971b4a5294a521f0e8645007061dec26183b31b2db29be58773ca407bb033c19ade698de6f039d24f33f6f16b84bb9e3816486097cb1b5,0xee452286bdf152ce7be3edb6db1d60dfecfb6db6c10edb6d8e2f6db04cb070cd61fcf0421db6cbeda82f6d137127b6d527347b6d816c0827609c180cef5676e3,0x6429c6eb40bcc31c25e6660cf2e4694a5294a7787b2c71c71cbf9c8439248ee796732c41c2dc15a77de1cf728608cd8cb4d7077a2f126e509c5f29773ca529,0xe3a6dca59f2cf72879d9b4f4d9edb04210e3b6db6d164e32e6db6db043b6db6db68d3d242bbd9630cb8210edb65f6d437b67d3db4ddec54edb914b6d8a9c560b,0x294a5294a4571d02181775577a01d188c30a869d76260ef9690f961a8fb1070b7056902acc0db6db6d2b78f9953ced97db519ed94edb6db6c10edb6db6db6db6,0x1c0abcc860739cf4285007a72c6c439ce73a919ce73d365cb13112055d80c2679c33eea35a31d39f74d5af4be6bd7487473f508fb287d5d35a3a9be9da8d3d72b,0x9d5d1dc65bf5bf1a45f690fb177166739f57b3793ed4df60ce8aa55864ae08e729ec68739cea4678de6857447296db7124ea90ea4ee1ce78e6694a5294a529,0x9d9b7469e0a96a176363e9a4ea10d205658dba9068f7507dd456739ceb9673f510d0cea8fb2a6739ce75cb39ce773ba3468d15495dd2ee54e739c955555557fb,0xf7b0c70969c1ad30aa7669f62362b61bf5ea9ee8f39673e3b5a7f6fb70335bfa73f96b973cd6ef5bba3bf275b4a5294a5294a5d0d294a52948b03ad5ab6db0,0x1643633f5fea0fcf3a6bfe6b76db750eff4adeeaedae1d51f7c9d8d294a5294a52974b4a5294a52ad8592aaf7ba00e02cd4fb4e7d8e38ebcd6ef513a23f7a36ab,0xfe5fdc2dc4cd2fea0fe5ee60f35b8e739c9dad294a5294a5297534a529c739ce58b1681381b3436d3db63ce3ef35b8e739deada6e70e14d3835b61c8769f63b,0x15c279760617db222223a9d9ce73be1b61d71c3d875adb08514eb4c3aaf1d61ea444555644aa64444444413c3acb0eaa67577abddb5dd59c39a5295d75f6dbd7,0x4888abec8e73848e4145bb0b091111ce7]) (by decide +kernel))
  have e7:21 = n30d7.length:=by decide +kernel
  have f8:=S n30cfg (nx:=n30x7) q7 e7 rfl
  have q8:L n30T 8 n30d8:=(f8 n30d8 (U 128 73 [0x364cf533769f3d266bef33783060c183060c1fc060c183060f8e8f1ce66aed3386debc818307ec183]) (by decide +kernel))
  exact AF n30B q8 (by decide +kernel)
def n31T:=0x1bff0a001bff0a
def n31R:List Nat:=[0,1,2,3,4]
def n31E:List (Nat × Nat × Nat):=[(0,0,1),(1,16,18),(2,1,5),(3,0,8),(4,0,16)]
theorem n31B:Bp n31T n31R n31E:=by decide +kernel
def n31z0:List SliceD:=[(0x5050505,4,[3,1,4],false),(0x22222222,3,[2,3,4],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,4,[0,3,2,4],false),(0xff00ff,4,[4,0,1,2],false)]
def n31zi:=(@Index.leaf SliceD n31z0)
def n31Z:List SliceD:=n31zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok:AA n31R n31T n31Z :=
  (show AA n31R n31T n31z0 from zCons (mkMap (m:=0x62040) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64301) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x84612) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x20864) n5B n5L (by decide +kernel)) (zNil))))))
def n31C:=(BC (JC 64 6 0x81841450200))
def n31X:=cutIx n31zi n31C
def n31t:Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[1,3,8,9,10,11,12,13,14,15,16,17,19,20],[0,2,4,5,6,7,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp:TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg:Cf n31R n31T n31E n31t 6 14 18 n31X:=AE n31B n31tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n31w:Code:=K 11 0x724 1024 409 [0xcd2bc911e4fb79a]
def n31h:Code:=K 11 0x6c8 8 1365 [0x1d62]
def n31d6:=F Wd 989 (Y n31w 1005 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L:Lo n31R n31T 7:=by
  have f6:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 5) rfl rfl
  have q6:L n31T 6 n31d6:=(f6 n31d6 (Y n31h 6 8 [0x8000000cfffffeffffffdd]) (by decide +kernel))
  exact AF n31B q6 (by decide +kernel)
def n32T:=0x2fccee002fccee
def n32R:List Nat:=[0,1,2,3,4]
def n32E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,16,20),(3,1,9),(4,0,16)]
theorem n32B:Bp n32T n32R n32E:=by decide +kernel
def n32z0:List SliceD:=[(0x55555555,4,[2,4,3,1],false),(0xaaaaaaaa,4,[4,1,2,3],true),(0xf0f0f0f,4,[1,4,0,3],true),(0xf0f0f0f0,4,[0,1,3,4],false)]
def n32zi:=(@Index.leaf SliceD n32z0)
def n32Z:List SliceD:=n32zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok:AA n32R n32T n32Z :=
  (show AA n32R n32T n32z0 from zCons (mkMap (m:=0x56390) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x29751) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x49036) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n5B n5L (by decide +kernel)) (zNil)))))
def n32C:=(BC (JC 32 4 0xc4100))
def n32X:=cutIx n32zi n32C
def n32t:Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[1,2,3,5,6,7,10,11,14,15,16,17,18,19,21],[0,4,8,9,12,13,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp:TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg:Cf n32R n32T n32E n32t 4 15 17 n32X:=AE n32B n32tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n32w:Code:=K 11 0x724 1024 409 [0xcd2bc911e4fb79a]
def n32d5:=F Wd 989 (Y n32w 1005 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L:Lo n32R n32T 6:=by
  have f5:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 4) rfl rfl
  have q5:L n32T 5 n32d5:=(f5 n32d5 (U 4 256 [0xeb11]) (by decide +kernel))
  exact AF n32B q5 (by decide +kernel)
def n33T:=0x11baff0011baff0
def n33R:List Nat:=[0,1,2,3,4]
def n33E:List (Nat × Nat × Nat):=[(0,12,13),(1,16,18),(2,0,4),(3,0,8),(4,0,16)]
theorem n33B:Bp n33T n33R n33E:=by decide +kernel
def n33z0:List SliceD:=[(0x55555555,6,[2,3,4,1],false),(0x22222222,4,[2,3,4],false),(0x33333333,8,[2,3,0,4],true),(0xcccccccc,8,[2,3,0,4],false),(0xf0f0f0f,6,[0,1,4,3],true),(0xf0f0f0f0,4,[3,0,1,4],false),(0xff00ff,6,[0,1,4,2],true),(0xff00ff00,4,[2,0,1,4],false)]
def n33z1:List SliceD:=[(0x3333,4,[2,0,3],true),(0xffff0000,6,[1,0,2,3],false),(0x11111111,4,[3,4,2],true),(0x44444444,4,[2,3,4],false),(0x88888888,4,[2,3,4],false),(0x5050505,3,[3,4,1],false),(0x550055,3,[2,4,1],false),(0x3030303,4,[3,0,4],true)]
def n33z2:List SliceD:=[(0xc0c0c0c,4,[3,0,4],false),(0x30303030,3,[3,0,4],false),(0x330033,4,[2,0,4],true),(0xcc00cc,4,[2,0,4],false),(0x33003300,3,[2,0,4],false),(0xcccc,4,[2,0,3],true),(0x33330000,4,[2,3,0],true),(0xf0f0000,3,[1,0,3],false)]
def n33z3:List SliceD:=[(0xff0000,3,[1,0,2],false)]
def n33zi:=(@Index.branch SliceD 16 (@Index.branch SliceD 8 (@Index.leaf SliceD n33z0) (@Index.leaf SliceD n33z1)) (@Index.branch SliceD 8 (@Index.leaf SliceD n33z2) (@Index.leaf SliceD n33z3)))
def n33Z:List SliceD:=n33zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok:AA n33R n33T n33Z :=
  (zAppend (zAppend (show AA n33R n33T n33z0 from zCons (mkMap (m:=0x64280) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x64201) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x85307) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x84217) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x78053) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x83164) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x70853) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x81364) n17B n17L (by decide +kernel)) (zNil))))))))) (show AA n33R n33T n33z1 from zCons (mkMap (m:=0x6304) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x18634) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x42700) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x64211) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x42060) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x40260) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x63005) n0B n0L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n33R n33T n33z2 from zCons (mkMap (m:=0x62015) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x63104) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x60305) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x60215) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x61304) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6314) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x14207) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x16034) n1B n1L (by decide +kernel)) (zNil))))))))) (show AA n33R n33T n33z3 from zCons (mkMap (m:=0x10634) n1B n1L (by decide +kernel)) (zNil))))
def n33C:=(IC 147 (IC 79 (IC 31 (IC 15 (BC (JC 16 15 0x23922921988f4526816a185432431814724514114712110)) (BC (JC 32 16 0x2145935c1224e059e5164328741933c48a28516b8c3b0c9862831816b930448630))) (IC 16 (BC (JC 32 16 0x81649104590cc84824d112142947234a051a48f1412292035c90231e4328c2191045ac8a4d6432)) (IC 16 (BC (JC 32 16 0x856b93141a2ce0d16442d726b40945b0c9ac84826d641220856b9c0b449a10a5028f24167941224a1502502892)) (BC (JC 32 16 0xac85409b040a24d8a2c71856394410c88230866415d164342088219909035cc81ae4d31426792140b24d910a48ac12))))) (IC 32 (IC 16 (BC (JC 32 16 0x654292090c885a10a6c68f2456393023c9148648b14562933a0c995064c68b2214192033c902059e6c8812)) (BC (JC 32 16 0x8c88219904790cc82223c868d5187699349149a4864d2424136920934114885a244240d13206891140b44d198a48502cd3))) (IC 4 (BC (JC 32 4 0x8166945c790ce322c867111e433)) (IC 16 (BC (JC 32 16 0x2142d2166051b50e83a4122d10a2e9072cb920ab8d21e30e62d874d645a6bcc0b5eb0439)) (BC (JC 32 16 0x67cc0b3ea0593512c1a60c9166248b44241a20cb590e9ac84836d641aa7816bdd0c2b5ec828615af8410ad7b)))))) (IC 80 (IC 32 (IC 16 (BC (JC 32 16 0x4167d22c2b06d158348acfa4522d10a0e9ad034c598166d43b0ea3c8751a43a22856bdc3b4e9a72d70489b)) (BC (JC 32 16 0x8b21d4490ea22b224878411c43b20a98c21e104610ec822c87641591243ca92120d90b5e88481af640d7aa18769da133e90a05936c885a))) (IC 16 (BC (JC 32 16 0x40ca035e90215af70489aae8540dd642a06e15034cf0a81b608144dc0a2699c8b44516cbb8e21d4610e8859f44316c3b)) (IC 16 (BC (JC 32 16 0x47c9140a3ec86150f7028fa4562d22c2b16d95074c5068bb658741db0a0e88a0d1768b1043b218741da033e902059f6c881a)) (BC (JC 32 16 0xa18568d9140b46c8615a3702d1a4662d2140b36d950b442d085b6842d33a3ea0d974c68fa478563db023e8891f4428fa))))) (IC 41 (IC 16 (BC (JC 32 16 0x898821d904790eeb484836411443b208821db4916a8e1da76d243a692120db49069a08b442d1a212068d903469a334f02d1b)) (IC 15 (BC (JC 32 15 0x55c0b3eea2059f64502cfb228365db291699e248b6cb1245b8e8f21dc6c610ec86158f6430ec3b6121d4510ea2e288771043a)) (BC (JC 64 10 0xa2390e28d43898e140858616885aa143860)))) (IC 15 (BC (JC 128 15 0x89051e09041228301c4721b26a6280c6350d934316362c2c50d8b0)) (IC 16 (BC (JC 128 16 0xd047848b090e1c08366c508b65951e8b291a4b2c966928b25a64c8)) (BC (JC 256 13 0xc0b8b022a9a8a09820919088807870)))))))
def n33X:=cutIx n33zi n33C
def n33t:Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[[],[2]],[4,5,6,7,8,9,10,11,13,15,16,17,19,20,24],[0,1,2,3,12,14,18,21,22,23,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp:TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg:Cf n33R n33T n33E n33t 312 15 17 n33X:=AE n33B n33tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n33w:Code:=K 129 0x1d3f6478907f88f260bc9c993934578a8 1024 409 [0x39aaf244c695a5594f507e248c30f8f56bb381b8fe07933469bc4f42ce543e1e6784a02287f079f5a8ef778972fdbbf23cc0ee789e007e95442c6cd3e7d5814e4b837b3765fb7debf5d0a21cf2f6957ffdf]
def n33h:Code:=K 79 0x7d763224fe087f057098 512 455 [0x8dcad26f337b8da6c32f93e5b379acaa713151a0ce60f9249a040b17cce5f32864ba583f59c8c3f168ac2e6c00]
def n33j:Code:=K 201 0x1ff18563591cac694f692e453f0ce1d0f4c61bd868d91dcc494 1024 409 [0x329ccd33cdf221cd2ac4d3207f49c812e4bf43cff46cf70e4d93542f17cd4b3c7d0c4b719c571ac631448f2dcf32424d1bcbf2cd133ec6f0f00137ce741c9526cc321d006fd2326c8f45d1c0fc5b3638cd330c5fc9d3128c8345938c744f3cf2e4af1ecaf284912c0ff3bcd332c400bcc72ad0b3ace31c0bf1240b0dc4515]
def n33g:Nat × PackedIx:=PX 512 61 262144 113 [0x22a0b05cdc01350040a172e8102e6f16004aa55358acca492405c2e5b2d85caa55369ac5a6d2a95000010b964b0171505c0a160b8b4de2b358142e17159ac924c0b9aca83e1f8a80217359ac2ce67300456550b81432493505caa4d269502e653205c9a6b3505800000b974ba572b0783e190c85c2e2b159bcde6d368dc6e2d168140a552a00000160b]
def n33d3:=F Wd 989 (Y n33w 1005 1024 [0x7d595b9bd591b9aa20c4adce3747c7e03dbf01ede803aa4b418db12c31b9d41248d4c4a614])
def n33x3:=(B n33d3)
def n33d4:=F Wd 989 (Y n33w 1005 1024 [0x68d4be8de9842b23d1bcf23d5b81e9881ddc60f46e07aa92c7a377647a60d14906f46a5e46f46a4346e6edc3ac636c1609ae10731bdf70d60e35df609aa791dd,0x4dd04923739687badce5a09146f5640f5dbe07a8803d5271639cb4239b566449b9b5ae1991b9cb40cb8de982c735f230a31b6201ba929831bd3058f4b122fe37,0xdd4a3d1c2920db10415b9b3747398039d3e40738c806ea4b41b9b60b0c6e6e8191cddba0db12d1351b628e71f92fadcd9ba7d6f564644c6d8947d6e72d049637,0xf3640e4741cd912edcdeb839e06dcd90391db3737376e7ee37a8830823ad242b628f58040397bee1c7ab2328771691d])
def n33x4:=(B n33d4)
def n33d5:=F Wd 989 (Y n33w 1005 1024 [0xc7366921c634ebd366a1cc6f5e06b426e6cd4358debc0c1ecf240366f9458e71af941b35df63d1ac84135c2a14738d4338eeb7af038f46b200c46f46b20034,0x158f46ae11e8d7ca3d1ab4523d1a9f47a35228f4beec7a5894837a35902ee37a359025e3725d3521e37a3590216373664b1cdac48758decd47683a46f66ae14,0x36a7bc6e6d688ce8de8dafa66c6e6ea971c8edac736b4239b5a232e37a3530a3736c1639b5f74c18de8d4bf8de9801fcf7a79e9bea75bea94860f4640f470ac,0x15a28e6d47d8e6d53a9eeb723b6b1cdad08e6d689228dc7ca2de7028de6c9bcb49bc8eb79b225839b7ee03d5e49639b5a11cdad14736b3ec49b9bb65a9f71b91d,0x4dc239b356647a38cf889bd1c6aa5c6e6d828fade8b79be354f23736c153a8ce53a4d709b9b5a249a3736b41258dddc5bcb49bc8eb79215839b082c736b4239b,0x5bd1b611e8e38f471ac7367e4beb7382c073d207cf21b38e6cdcd91cd9ad7124deacf251f8e871ac738d6847a38fc8f9bd1c60e6cc967d6fc5c2de6e99671e8e,0x1373e40736def7a38c1cd992d06f5e00fca47bf1f0d9c7366f8c872e71af937366adb46e70586ad7c6e6cd5618dcdb0073664b44dcd9aab71bd1c6bbeb7366acc,0x9947376cb8ca4723b718c8f56700c8e6d803d5984239b327ee4397b307ab32c947a38df591cd9be9239b37ce47a38c146cc9f291e8e37c62b7a38de28dcdb007,0x2f7e4a3df908f7e3216fd925f379b1a5839ba6a03d4401ea9380f548c07e3a37f291efc7c7bf1729be9dcdf5c1c6fe22e9c71ce051bcd9379693791d6f3644b,0x3f94946d837e23754b36fa6c367ae6eee2de5a4de475bc90ad84397a6fa9df007ab207abee03d76f81eb608dfc9c])
def n33x5:=(B n33d5)
def n33d6:=F Wd 989 (Y n33w 1005 1024 [0x9b6fa38d639b35f28e6cd48a3d135c28366b428e6cd4338eeb7a3fa6a1446e7a46a1346e6e8966a12c6e7a46b1def044d4a981146e7c2ce3d1c6b06cd4c080c4,0x1355647366928e6cc8a39b352ca47d065bdee9286a56c14237aed9a8931b9b350e237a38d639b35f28e6cd48a3d135c2a1379d36df471ac73664419c6f409efee,0x18fc566a0f66ae143e8e4d4b291c9a953239fd3557049b9b358e6cd4ad82d46e6cd4568dcd9a8a51b9c3a59c7366528e6cf5d1f418f79d7bf3f85ee6facd639b,0x4738dcd9a8e51b97b92ed9ac7366a7c38c6e6cd46f8dcd9a8db18bb9fd6f389c6f37cde6ca8de6be8dfc4f7d6a3dfa6c3660e6cca4b1cd9bc3239b307366aaac,0x17b9bfa3dcd952cc1cd9eb9639be35ff47366a451cd9aa7723d135c25737366a3ac6f4f7a3fad2eef7a79f9bbd0cef7e750bc5dff6cd639b352b60e91b9b35,0x16e6facd53b8dcd9aa7519c9ba5de9efc2c7bd4e96f3614358f44dc23d133ec26e6cd4c18de8d641b9b3526e373fb66a4446f4f73fb66a3ec6f47f5bebaf73824,0x9b3f28fc46cc1cd9b853fd1cd9ad11f377be8d9acfade8159c39375fbbdf3a6dbe8e358ef7d1b3708f46ccf889bf0b0d9aa991bd1b3552e37366a3eb7267ca04,0x5b9b3559237366b44de8d9aefade8d9c7a366abeb7a7bea10b792ed9c7a366b1cd9b83239b36fe249b9baa59c7e3a17b9c163dc8edb7d3df8ace358e6cd6847a,0x75d1e8e35706ef7d1b35a0de8137fb8d9c3977be74db7d1c6be4df8586cd5ca8dcd9ab731b9beb356ce37366ad8c6fc46cd639b3570a35f1b9b37c24737c6bfe,0x1e6e9180727afeef7f7537d4eb7f159c71e8d994a39b30843f1b37fa4177367ae8e6cdfb91eacf251e8d9beb23d1b37ca47a366f8c56f46cde28de8d9bbd1b9b3,0x1e6e897346f23ade6cf8de08df3792135f8bdcfed991a5dcd951bcd911bcd8f1bc11b163782361cb073d2a920382ba7e039ba7a03d026bf70469c80fc46e9880,0xd3ddefa773ddefae0e3ce4f5f9eff74e96f38dc6fe5a3df3a7f5bce2f1bce111afcf7d1c1a379c0a379b26f37846f377c6f376c6fe225d6bf3df46e98de5a4d,0xf801fbd3df868f7a9d04df5b146fa05ad46fb31e977aeb7d77558df5a0c6facf237e771bc16731beb388dfcc47bf2b1efc747bf1b1efc547bf291efe3e3dfc5c,0xfa])
def n33x6:=(B n33d6)
def n33d7:=F Wd 989 (Y n33w 1005 1024 [0xc7366aae8e6cd4242846e6cd4468ddefa366b426f46cd4338de8d9abbadcfed9a8511b82366b1cd9ab7f239b3551647366a28408a37a36de6ce358e6cd4240c4,0x13073665258e6cd5c091cd9affa39b35c257372f73fb66a3a46e7f5a5cdd7f77bc11b358e6cd5c239b353e8e6cd55c1262e6ebf77be8db79ba921ac7366a56c,0x16f3671ac7366ad7c8e6cffc7cddefa366a44dc9aa811bd169772f7397cb358e6cdc239b33ec26e6cd4c08dcd9a8fb1b9b351f237a7bc117b9fd7b9beb6f37484,0x107046e9c80f4d7f73671c7366528e6cdfe91cd9eba39b37b62b7366ef46f46dbcd9c6ae0de8d9af931772f7397cb35ff37366ab146e6ce39b354937a2f725db,0xb75fddeff753df858f77bea74b4b9bafddefa3fade7138de70e8de5ee7f7068de7a4de7c1bc975bcdd31bcdd11bcdf379b32379b2a379b0a379afa5838237524,0xfa04df5d6ff73ce4dd7e])
def n33x7:=(B n33d7)
def n33d8:=F Wd 989 (Y n33w 1005 1024 [0xbf3d7f77bd16f3fb60e6ea480e6ce356e6cd5c1b9b35ff37366a7cdcd9ae137366aae6e6cd424dcd9a8a11b9b3508a37366a0c4])
def n33x8:=(B n33d8)
def n33d9:=F Wd 989 (Y n33w 1005 1024 [0x79b35])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L:Lo n33R n33T 10:=by
  have f3:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 2) rfl rfl
  have q3:L n33T 3 n33d3:=(f3 n33d3 (U 16 128 [0xbbbbb]) (by decide +kernel))
  have e3:11 = n33d3.length:=by decide +kernel
  have f4:=S n33cfg (nx:=n33x3) q3 e3 rfl
  have q4:L n33T 4 n33d4:=(f4 n33d4 (U 512 56 [0xa1506800b9a82e5b429acfe733e9d82c173a059cc160b9ece4173b05cee7883a0cfe8b3f974e25c0b0582c160b]) (by decide +kernel))
  have e4:67 = n33d4.length:=by decide +kernel
  have f5:=S n33cfg (nx:=n33x4) q4 e4 rfl
  have q5:L n33T 5 n33d5:=(f5 n33d5 (Y n33h 312 512 [0x36b0f9a6989b0f1f4339a62516c3c9cb4dcf4cdf8de9d9dad3c3b364f6ce8c9a8864f9c9ce8d67276b0f9c1ceced112ed2eee76b777730f9f9d24d6c3e827473,0x1b53cf312c529a651a98769e9476b5ad4b3cc247d14e69a69a80649a41e510c7cc3ec3e69a8c734d6b13483361e67c76b3b4c3c93403b0f23ec6c49b5a8476,0x1b4e7ac9922ca67b6d39ed863ef2758326d6537db118f7e97edeae6727bb19ce2ea66a676930738af19a734e77b6030413dc8e6ba9d40ed27622c26f6625ad4e3,0x5112be7625edabe64d9ed88f1f6af9961cdb65ee4936b93654c39b6434f513255f6c6a07583c36b4f8e636b574ecb638b5c3338349d9d8cedad98f16d378f6c3,0x1b1ece75a3b29eda99d98d549ac9da0d56b67673b0fb319f9e69bb44377776fcfdb538ebe76b79a1b21db69f2c264ef0b118f3dad3e4e4d47daa4767b603c44,0xa225ddddde2bedb3157309b3e97ebf6d61f6a2199f9cd773c36d6e338f3de8ce3ce6de4ef060f69d2d4674ba1b8924dad76be35dc0f8cb61e7112d777777683,0x17edb69a45c8ce8c7b89906ede66937667c77573b71dda2574eeeeeeee7476f334d34dd92493563780016d3e1b5ad6aa9d89b5cced6aa1daeed777773f3]) (by decide +kernel))
  have e5:170 = n33d5.length:=by decide +kernel
  have f6:=S n33cfg (nx:=n33x5) q5 e5 rfl
  have q6:L n33T 6 n33d6:=(f6 n33d6 (G 781 n33g (Y n33j 312 1024 [0x17ebbbbbe525eb5ada3066c604c7487cf5a4047db44c9a759abd4bf24fb256b5bd39dddf7a956a9d6ad549c5d5bce4fd5cbd5f1ddfa617ad6b7fe5a26fd6bf952,0x254ad3696d6b75acca81adaecb07b53ccf5eeebb31e6c04f3435d7349a28babb53bcd8eee5287bdddc8b5fbed6a2fbebf5ddddf292f5ad4a83bb9f7dad45f7d,0x179733572b485f77ebbaeb7637464936d24b3b98ad582f9ee68e96ddcf75df7a7bbbbef4ef27fbb50b2c6e3792fbfc77ee985fbdff2d8eed3fccca7daf15b1ddd,0x3cc9db29c887710fa8f7870ed3306f7593b2a3b904a26dd449bdee6e26f0ed25d6db57b821bf9c96d76f1b3f93cc4ed86ce960bfa77ab79b8ef579ad6ae3ebeb,0x17f733e589eacec19ec1206edbec599f18a0d49980df28dec9edb34ac8d6fd733e38db0066b26ee0c5a3e36ce35df5b5592027b076d22e79ced02f109d6c40b0b,0x1ab9e65fac06f994d240df625e7bf5c5c47ba82bfad6ab21e2fa2408e3cc50399f1bbf811e51accfa80e33c64e70e2f16ff24ed8195d3d07f006f85373b1208f7,0x5178b0bcf988fa6b45a2b8ecfe4468d7c5c77cce73d740c5f6dfffbbf633c9932748da260f75440681e536b17b8888ec19de1a0afd6aac3e715ab35f2525eb5,0x6bac6c208767c71c4f1d0811e214f0bc5a3da03a989f23a73c207470d77f7b2768c817df3dfafe7d4750b0bad5b2fbe7e78bed173fbf51de1617c47c7db99c4f,0x40467f265364afbd4ab7df5fbaeb566a5eb5fcdf3eb7df5d490b0b198ec3ebea0ff4e2b1ad6a17de6b517d9fc167ae8208c523678ec67bf52ed4076bbbeb5beb,0x490671b99e10479823b61fe2e7cdbebb404dc67d4340d75242c2eb505a0d55a86808c89ca22239b1919f13c8b5786b79c5bfc2c2f997e3bac9233d47d5c90a46,0x2997f6bb0580932fed14aca5ea87d0738275ecb697ad5a0f7315a9772af5aafcbb9672eba527e2e785ec51f1c011db593b1dde6b5af6737c5fad4ba0d41f3ce,0x3150d699ec2b7ff924dbb921aebfffff1af9b24ff2e8a020bed7d91a2e79ced03b238c8213ad881617cc9db1f0f03e81bd17c3587d7c90ae9f88e320493e312,0x6fe772d69eead5aca86a7bd35636f4f2a792a7939cae655b2a5895572a3b2a6aeea792b3938cade53f65e3b85f7553714cdc55f29dbd3fbeb40199247f48a69,0x7bd43664dcec4a3a503e928c09e8e8e8e8ecb07892efbde5e56271f44c9d7dd4e3ba1a73939d145c97ea991111eee671117d55fcb06f7d6adeeb2e8a06d2f7fa,0xfa75e730fbdf5af5acade7a456e60df7d1d060f8570a1653e72c51d1d520e9a21084210bbac95d4a4af3eef5e3309bbf508da2ebcf49d7e5e583c4d43666d316,0xb321b65b662a588a38f131398bcf2f249292c7d528eed9ebd88d5cb92524bfdc2fb93a86c70f9bca7f473cc62f023872ceb13b7872ced70e1ca29188cd6ef7d,0x3d26958f2edb764372777865733968b78370ace5d7e1469ed62cbae9eb5663b4b32f1b1e7957b3d27472c63f57368808ebab33f1711a86eedaed43776d37ae4c,0x3cee635bab26b47abd1dcaf5dfe564cbbeed53c451d212929313990dcee3bd251ab599abcc8eadcad5b25988c413e44891223060c197b25b534471341118c8e8,0x5a87c80bee4f7df5334dec5ad98d58bdfa15cea15b6b909984cfbefbe93b16b65f562f7e8573abdf6384cfbeb959ae8d8783777f165d10c962b8361adc467cb,0x1e4436734b0f836b0bda7bac22a56488525bbc3870d95d0f9108bde5f41e3ffbdc82735dd510d8bec43fe81ad47d58b0d972b35d59acaa1da452511244cc8868b,0x14bfbe857fd0ad82cead79a0ddf29abd66873f7cb98379d259a9759f15e982d2b77a7d82cf66b7564da7bd291931b37b9b6ef0e1b33a1f22166dbb35b93f8cce,0x2f3e9a292ed3654f97cb09cc67cd9616e48fb47abb9c9babb5c0d6ecef52249df5dabef68993d8ee8329ce195b1d6c32c2e94e4fbefbe9c5f7df5aeeb122c15b,0xd590cf975e6ad4eae96efd59edda911f0fabafabe3bbf4c2f5261c3e57143d117df653fbecbe82f109fe915b39eb25742ba1b9b3bbfdf79327dfa6899da265d,0x1af65bdd81d4c2ed766c9a3499b57b9bd3264e3d8f32d873b634fa326e3bc36776fce73b4b8add6673fbb3f80543afb519621b794949985fd3fcd2e5573f71d2,0x491355dbbda4a8e739cf5d5e8b2a1f1f8f1643eb555b3f7158d7f2a4c5e7c95ad48fb1f896b27eaec6af8eefd30bd6f9d6b34ead99aad10bde6bf4ad9a730b9d,0x17eb5ab3541cdc6aefadb9b7dc8ad593cfd6b5ab6db84cc847c70d40c16cf3659b06730655b63830daddbd3e34da2948c98db0dcdb77b4951ce739ebeeb08ab,0x1246446111827247398b0308fb5bcc40add617df7df7f307fa456fdf57ccdde141eb62b72c39784cfb9078991449fdcc76f200f5d556ecdcee51fce3ad59a97,0x1ee9f74efcbbcbbbef25ea57f3be2c6e3b8b5b918957b6ceca8ef0e18b649798dd46bbeb26f12b5882128e953de9ee26233ee4e7c8eced251ac0e56e6848fbe,0xb44f8d13264e326c7cd153cbb26e5e6afbebd73df7dea4f9e97ca7eb5ade4f77d6b0ebebee9c3272877decdead9ac4b61ab2eb4bbb76b6f71bebbdc6d7deae6,0x7359d5111111110d13e76d671b4250d13f44e72dfaa2f49fdca7eb5ad5ae565cae75344eb5fcdf7fa147ddf7ded36d74b45344c993260680d0238da26e67b959,0xda2c3262051a7dd46be693d907beb40be9bdbe95eb62a663d957dcedef7d2492490bf97452ed1f015bc819f0de1cf81f5aadf9bfcff4bf5ad6b0857cdce10ae3,0xc2d27798b9c52424a7bb19a50fa0be21493654b8e70715d2184b1a357fceeeaca9abe5af1d716cae19c0c52d18e8e9bdcda9297a26ff37debf67737befbe809,0xd6befbefbe922ee56f692a2aff9ce73fa0e60df396e56772b7b495157fffe4c3fc9a37d1e0d72da50a5a71d1d37d9ba07df7ca7141b20cf65c4dab54549d9ac9,0x3e835e30d76d28ff4d6b5a974ba4924d79ad6a2d6f25d0f2065cb962fb52165573ce1e7fa60fe72eb5aaffd344c99376334fd6ab9670b3ef9e97ceaf264c9b75,0x1ae471728b80a368c90b0b8b74f60f435d5610124924ecc37f50f0befbefbed61cbef692a26a65bdf9c2ff9803ea1ef2f2487d65e159ff576d28ff4d6acdad6a1,0x49349ced88fb5c9dc6a33c3ab27b005c8cba6e34fab27bdc2e3ea7bb1ba50fa082b82bd76d28747541a362180cef6edc6c0f41edb2bd7b6943a3ab6539cf7d7,0x139ebbc319271864ffce739e1001398610864ffdfe54f217f95b34c64c6e560108cf2a193fff4544bcc3fe7910c1b09ce109702ab84210ff9ce73b60a257936c3,0x1eefaf20f6736ff1eefde5997c35d652f67349f103fb1df7e739cf0842158365cc444444444444446edc6df646210ad9fe8237e7ec7d64df60be83c40fdb3ce7,0x1260f103e719e3271939ce4f3be3eef0771be505c7ba17dcf90700e739ce4c118cc7dde0ee37ca0b8f742fb9f20e01ce73b65f1b44c827d17a4d4f29a264c993,0x2a2650b3b59d9cb2b2b2b2ebe59888888884eb4444353b91111901d5c2d4360038ce60a8ecfa71c6fcb9e3a0143295b1a])) (by decide +kernel))
  have e6:235 = n33d6.length:=by decide +kernel
  have f7:=S n33cfg (nx:=n33x6) q6 e6 rfl
  have q7:L n33T 7 n33d7:=(f7 n33d7 (G 781 n33g (Y n33j 312 1024 [0x1bdf3d2f95da9575954eb56bf9264efbfc5f66d5e3cfb359be2fd30bd6ad777dea55ad6fbe5ec9b6977ebf952af1bf93f55bf57c67bf4c2f5ae57b755d757b1b,0xd75858cdaac1abd8d87d06ad137d39cd3f43a3ab6539ce739ed960ad04e95b2a8435672ccebb642b8072652d7806acea7794c699ce4d39cd769c6bdbf4d13bef,0x11085f7d7c57d6271f7da904cd0bb76fa4ae2fb41614821605592bd95a4cc0b33d6fda1f7adb4ddafd282bf5a87b52b5fafe5b7cd30bd6b4ce3adbbb3df292f5,0x6eccd5bd8da3e94cdab410b601056f27dab255b3e586857c5f7df7d7ebefbee4fd53dcffe5b7cd30bbf5f7df6a2ee879497a9656aecfeb0b19b5ac73ecd668a4,0xdb5e3af913929ded31a76ef2daeae990dbe57ebfad540d5d501f5ad6b52737ed5cf85fad57fbbee7556b50fa0d6d2093cc9de10842a536e9b62faf8afeeb634,0x152f464c6a56e6aeb7870d49dbf39ce73c1ba84d8e18dcdc0f12a6d263bca7ad42d6d74a477922fbda8d85eedc7d555289941ca3e51745d948ca1e8cf63c749aa,0x18e761902fefefe18434820521ddbdcadcaddbdf879bf032d6a16b49802326353f73517bc386a6e8d4ed1be0299a1a2f1e551c3381be09b7870f7fbbaf9b141c0,0x1aab99f8d6cd7823c9faae19f078f32179efd408f198d48064661084338f3d511111111119f22220308188f265118167b372222222210842b06cc210842108433,0x139c359fb04fbbb3d60b6368e33c64e76811be056362d2fc39d5dd2c70051b8e32018ac00f63fbfcf8c5c5e2db8ed00cc79c6fd4e3ccbf5ad559d48eb3c2f992c,0x17ea71dd153ca9f9bf5d6555ecfd6a1ed488fd6a17f5957b754b0017cd30bd6b6bf6be71dd6729cf5cda54b015bc054f3549e979e7386f97752f64f6134bfbfd3,0x1b65ff83fe76c0df2db2f64f6d9a4c69cadfa0b40ad68c9c79cb38cf0b0b55700e738c9ce7b8b500400cc6ff1b1eea3265cdc0f571a9dc0633ced8fd1f2cce3,0x637c1994028056e85db3f9955f01cc6d8f8c9ce3236e3ec198ee3c1037ea38fb03ddbb6fb0c67c6282806819db2db47cab4a9e56edb3e8ab6b4e738b29cf72e,0x1aabc3e823082e93a3c9445e042703359a491fdc719002a2e79163d3d175c11884b8e20585f32f816bc08028dc718b3c2f996c6270031b71db1863a476d00aa6,0x16ae2b1fca966f92b5a91fce37f27eab96af8cf7e985eb50d1f2c27d27459574b54f5caaecea96027447f8f5252ce77be5371e7f596b3602dd80b3ecc423131aa,0xcfeef25ea50b1b8db9af6fb1bbf2befbedefd6d2e6986cec0b6e8d64c0247903b96068742e3af5eb8237e278edb5a806cc5c68f198d4c6d62d6465ac5c0cb55,0x6a592c11e72d65d7c795e0eefa6171e417dcf5a70168d1ad580f833ed73d3d75a51b71b7186fb6f760f5d91df3c2f996c76b02f05f5ef5216f169f74e7d3cbb,0x78bf5fc23eb560f3059faea80fad6abf8b5b51f8af58bd766b1110b1ecd73d98787d7e2febbe7f5555cd5aa203c3c3c3fc5fc79f9887904fee8569e22fd65f2c,0x4488067f1050f8e27d9b03819af79f5ff3f27ecc0c0603e7e0c185c61f5d85fafd1e8f7eb5527e621e15f7765abf60afe327db0b327e0a0153e0b221b226cbe6,0x1f65cc56c6370051709a5fdff44e7277884e16231197e97e1ce5824d8e4694520bbcfb9d61728e9422f17d2518128d932f18a76f474460c24bbc82924bf260d0f,0x1cbe5fdf7df7df7d9330a40e5dbf630bf872fefb97cbb91468bec20d9ec2108cfefbefa4158cc2ab057f7fcbf67befb97842128a250e7bdb5db5b1dd065145ce1,0x17c24257e97e4c1befbefbefb08c3087adb0dbd963ecc460bffa2597a2508432fb8b97cbfbefbefbefa250865dfdfc4891ee20b2b17849fe1dc32e250522c2197,0x2dc1ab411c73368c9980742e3afec6333c765b662e3ec198e3201f2d8b4b8d6b170336e76e61f5978c558f31d8e3a3345bd16c5178b8c1d974b4b3e2bfc0ff12,0x1037d990aa8603e785c80df480a9ed8c8b10d81b7b1b802d0471fb1e60222c2e36d87c019ce7b0b98ed3d172ed00946d950638c9973704d58585f32d8eee8edec,0x20dba5058c5247f98fc4523a3a3aa5bb694a5299090148b901be90153db194ce2c56ca5294a0b18b6d28db96dcb6e5b731ea60a0478a346ac474747545ba5281,0x5beede4779d7865c99061dcb9d0c210842104e34219cbae2105fdfdfc39672e5cb6c397109b82b3b3f0c0aed48612861c0c294a529286140c8600b683060c183,0x16e7437848210996c47ce23060c195daed76bb0739c828b9ce7fcb6cd52cc427cf3235847c37848210995c4ef54444444c88a688511111db7db7cbf388ee58888,0x197bbe5bf7471b1f5fd8cdbf97d8daff5787463eef6f4745bb7bcef9dce5cb10999d3afa8e915c2b900f1a4688d692887d07396d05a209fb876724d3e4dbd1d1,0x2253328799bccc661766cd69d11fd5557356ad5a995dc98cb6946cc3c4c1b8f3f311a21587855c82157888dd0bbbc9ddf9f77decd673db9ecae77cbf9df2f97b,0x153ab53459a3ca4edfbfc6a3da9d8b7fd2989aa41a8eeeb6a341a53e79011f9d7a6d726ece5cdc2fb939cbae8b183060c5256e95bacf694e739ce73884210842,0x221490e8e8c18306b6da561f67496ce72c469f12754e7aa22222221a4d0aaee44481a06a98881a1e437c8991253264671111110a6e5133519a6c2973ad2e9d51,0x1ef94d8561a6769fd9c4575675445344fb9713397172cac92229f2328853241bc241085da2eaaab856e95ba56e95bb2b7db67a2766739fb1a739ce76b771aedc,0xc44b6cb4e87d673a251d22a9adb921d29297b7f3b1a37b974946b2e5bbdb36c76621593894e620a4a49f4c46cf717e44891223060c19784928e26a59ee2298dc,0x64a9a3144ee8673f361b84d84b6edaee341b99c73b5ec9122448d555525a4b9aed9b5d9c252d4e659d4b218421088a6740db45114d899586e3f3b82144418c03,0x61bb694a72156dc86df72242dc88b8c83131e41a4edfae457e45cdb913214f23d1ff2214c376d03e822973ad969d511874756cb6cc68b0d1ad7e9680d9c66cae,0x139ce73e72e5cb97c1720c1fcd0560a7f04b8aa43039ce7b694a1254c46f312da51b735daed75bb7d71b8dc6ef7249badc3118306376d29424a788dce23988888,0xf663a329fb6af6a56af209fd8ee9ae14d049937c8268987d355da276a6689849ca4ee9cd10426958d68e8e893279d784210ce5d7842056e95ba56e95ba739ce7,0x13d75cedfe96e7ddbfd4941cb9d7944333b94b2f7e453bca634e5de1f77cbdded5ea457655fbbdeedf516ece73f77df29eacd7f6336f96fbefcc5ec10de05f7fa,0x68db44ead5c562f85fe97caaded13209faeb2b5213275af8bfacabfb9fd657c5fa617ad54eca2e733397aad137dcacd3ebad22b74add6bf4a7797376fdb1cec0,0x273b61f41ab44df74734fdc5625749a692b499a3c7396503b394ecb68b9cf8f95abcd563bcc29b7e76b3aed90f601c994b5e13b7f929de531a6739374734fc1f,0x603eb941122448f222294208427dcc44444374a52642bfb915df14c8129e4079ff23d5adc44455db91194447af56d29424ab88e9e25b4a74f4f4f49a4e739ce7,0x1aed745d5ab3972e5cb945c83081741582ac942c40b13260a34685fdfdfe21b4c8a762766ed6cc421085aa2222221be40790a7913045859972222221d2d0ae68,0x173d95793bbff32f733be76b1b88bec3dcbad79ddc2b9888888815b15b12e45a2b62cc893740b9722222051285774444443fc219d70c21076f425cb0e3eaaa83c,0x110993c2238faaaaa7953c8421365939cf0e74734b94acf0672b1051162658f22448d3c85f6f6bbf5ff5e1c2f6ca6bfd336fc85f7df7bbe9f74efcbbcbbbdbedb,0x901106011aa0ee9536e9f4cf2a7e72dfcdf1a46a9a37487797b44c8f2e6a221a03cd8049f351a184f3267689acea8886965ae344c993264c99353f28d9e2cefe,0x23a3a3ba2dd294a5295eb5d377086aebf74a52b5bf3f80679b694a50ae9e97ffe515549349ce739ce739ce739db0fa0d49420842dd126fcd111efa3c8169fcda,0x95b94fffcaadf25d7939ce739ce739ce739cb294a5281ee5cb972cabd5f5ebeebafdd294a57af5ebf4efff28ab7b4955299cbafcee526effb65f775e03abed99,0x17c34339624ac1548610842108421084210ce58b09532181244cf7e205fdfdfe0c56cdeed986b7cffc2fd7ad4beffc8ba5d2eae19fc0f57ac3ec460c183372b7,0x1ae2da2b62e4259712cbae389826ac4a044183cbeeffb95bb62942b70c987b975633e5932cee949bbf71f1246c4b8588a489122ff0afed7af5ebd7af0564210,0x4e739ce738a2e739ce7ce5d709527dbfe17d74b972ebd7d9d9972e5f1fe7f5555bb9ddcee56fff28aa19313264c9836b7f9e09bbfc79f98f37f44b2ed8ad8b97,0x1060cfcc4c4c4183060dbddcda5c93468d1a36d6eb706956c8a49ff02527e63cde1094f5c30bf342107e30492be23ef881560548610842103f0c209752184207,0x964caef904fcb971169d14c899939d511101ea7907f111109d680f96bfaf101ebfca22320d032d74ffc2bd6bc65df425abaf67e0d76d709676cd764e239593f,0x21adf3ff0bf2e5cbaefcf1ab4f73f836ade9cfe72e5d75df3d68b183060cdcadcadca7ffe556f929fddacaaf75f39ce739ce739ce739ce599cb6abadb35c861a,0x85f9633effed63375908421cd5a8a7e165f2bfd50bf0f0f0f0f7c879611fa91f0bfbfbff17e1ebf80f0f8cdf8133ef9ad708d5ad5cc4444536b5ad6b5ce5d7,0x35be4baf2739cb08739ce591739ce739c340c37c80f2179dc8aef904213f322664e754444444444440615ed01e410a4b282244891e46508722b8617f68421006,0x10139d7af67649d910ab24777870e1c3870dfeffdfd7329a21562dc74340bfdf3ff857ad7acfc29abaef86b2e84bab967f09cf27ace23060c19b95b95b94fffca,0x1fcdf2f72eeb63563f139bfca89ffefeb27d13006092bfeac5ac910ab25cd6e6b26936dded254ff7f8ddfde4eff7d8d76d701ef1aedadffcffdf92ffdfbce6c06,0xd3dda6ca5e81b3979a0d2c1fa5a0f43f998d856c7a2eda6eada67cb794a5202d6be1f597607017cc0cc5b433cbcae7b0cc773695b95cb77a68b7a2df2d1a36d,0x12421081f060ac0e6184ee3f384210842108421084250f030cd5ad7769d9174078817f7f7f842bb608d6d64db48c40cc19932f673ca75dfd3a8bc7bf85fc34f7,0x10c281137b35d7ae1aedae15ebd7afb35d7ae46aaab72b7ff9455be8e8e8e8e8da746b8503c6874bbf3795c9d9cbaecce25785ed9c791224747784217960c1581,0x1af2af217dede1c2f67f6d3de9a9b72a1d1d5b8fb6928d1b10b1b8d76d7076ad47d5c0da58d80d1c735e2498de0dcd51870e1c3b4a97fbfdcdd5cc886a21ae9ff,0x93ff2a273ac9f44c0f835b21ab0139d79889b6849221487f0c9530edde1c3b4b79ab6e712e9edfb4fabdfd0ba21c486baa2a1adae94a419ad82f07d0415c15ef,0x1cf8a41b35c90c26326a88888888888888888888de8126948235a0643471cf78926378b734fc2c952176ef0e1b7dab6f712ea6dfb5182dccd4369ecde863be21,0x91e6c23f060e78585b959599fa868d6a70d8dcec797c8983549f98f27aa3a2ad0e686b10421648b183060cdd2b74add2b74add94e739ce739cf30ab9d8147e60,0x10291810fe0457810eec86631364f38910e2672e6ed36eca3])) (by decide +kernel))
  have e7:98 = n33d7.length:=by decide +kernel
  have f8:=S n33cfg (nx:=n33x7) q7 e7 rfl
  have q8:L n33T 8 n33d8:=(f8 n33d8 (Y n33h 312 512 [0x2aaaaebbfffcef78dfffce3fffddcfe0fffffffffff9a39c1ce8e727ffffff3da7b4f69ed3fc000000000000007f80e00784c03a802fe60075d001dec9e00000,0x100000003ce600f8004f01401813003ae8003d0c00000ffffffaaaaaaaaacdfffffff8f38f9a69a63fffffcf0e7673e39e9aaacdc6e7f3f9e3cfff9dcaabe2355,0x1a79b9556a46aaebebebe8f9bc86bf9beab33aaaaaaebaebaeaacc1556f06aab463752cdd4739d9d28e906ea29d24dca7860c183235a8d6a35a8d6a3000380000,0x356375f5f5f5fa9ceafffeb593a19d60ceb46b4ebaebaed3b42ae7443abd1d60c5530dd51372aacce5555599f5d75d7661f30f9a69a69a9a7383a81d38dd453,0x120d88c1042855203af5ebd27b66bf3f552e555f31aa9003aebaebaaa5d53f77fff7557ff4ea61d74dcfaebaebafcfd4fd4fd4fd55ffd3a8c75c37554f5275b3,0x1161320da4c3af5ebd2000ee61d10cdf41f38dc6ada8f4c66e18ed86b4f5ebd7af5d75d75d74ffe6aa79e3b21d8cd5555556ca6b33d75d75d269349a4d3613,0x28d6a35a4c0000002aaaa800000748c01f00720dcaaab983f51aaaaa80eba000f43000002bffaaffeb5e74d3b69dacdebaebae97a5e9349a7e3ff2070cc83cb3,0x6e8667860c18355b56d5b56d01fffc0e218000b11800000001d01c00f718014018c3003ae8003d0c00000ab1e7cee477135555555998c183060c1ad46b51ad,0x173af86e55b01afe6fb9ce72aab9cfa183060d30f987ccaaaab33aaeccf54339ceb59ce4ef67743739cf95555660b873513067d7d7d1f357ff55ffd6c0e9c7753,0xbd7af48affe96bfffaaaaacdc65a72aafd0d555555f5d75d75d75d75d75d75d75d75d7556abffae29d20efc7d335555550b8b3514ebebebe8f99ce73e55599ce,0x5ebd75dad9e80f1e7e03d319fcfcfe714789371aa1d4cf2e65ddf3df1ae38d76275235fd9e34d400f5d75d75d75d75d75d75d74ba69a4d2410410aaaa40501d,0x172aaefcd72a6ae739ce55be1b955ebaebaebaebaebaebaebaebaebaebaeadb4e747943ba9da0ece62827973c998b99f1cdd493cc9fbcdd6535d59fecf1a6aebd,0x7ffff00fffffcebffffffd91d40f2877b37bfe37ffff9ddfbbfffffff9cd39a734e69feefffffffe010410471b9fcfe793d0ce847fa01ff2c7913c81d74ddf73,0x1ffffffaaeccd72a6af7eefffff9ddfbbffbaebaebaebaebaebae9ede7fb71ffffffeec7f1ffffffe31d28fe27d435d69e38d5d7af5eba7ffff5e3fffff3bbff,0x7fffd7cfffffceeffffffff8df]) (by decide +kernel))
  have e8:15 = n33d8.length:=by decide +kernel
  have f9:=S n33cfg (nx:=n33x8) q8 e8 rfl
  have q9:L n33T 9 n33d9:=(f9 n33d9 (U 512 56 [0x9e522ab51a5ce68d42a54ee89413983c1e0f0783c1e0f0783c1e0f0783e7d38a2d02993aa953a7b49a1cfc1e73399cc1e0f]) (by decide +kernel))
  exact AF n33B q9 (by decide +kernel)
def n34T:=0xda52ae2ed850dc5c
def n34R:List Nat:=[0,1,2,3,4,5]
def n34E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,7,15),(4,2,18),(5,1,33)]
theorem n34B:Bp n34T n34R n34E:=by decide +kernel
def n34z0:List SliceD:=[(0x55005500550055,5,[1,4,5,2],true),(0xaaaaaaaaaaaaaaaa,7,[5,4,2,1,3],true),(0x33003300330033,6,[4,0,2,5],false),(0xcccccccccccccccc,7,[2,5,4,0,3],true),(0xf0f0f0f0f0f0f0f,6,[4,3,5,0,1],false),(0xf0f0f0f0f0f0f0f0,7,[1,3,4,5,0],true),(0xff00ff00ff00ff,10,[1,5,2,4,0],false),(0xff00ff00ff00ff00,10,[2,5,4,0,1],true)]
def n34z1:List SliceD:=[(0xffff0000ffff,9,[0,3,5,2,1],true),(0xffff0000ffff0000,7,[1,5,3,0,2],false),(0xffffffff,6,[3,0,4,1,2],false),(0xffffffff00000000,10,[1,3,2,4,0],true),(0x44004400440044,4,[4,5,2],true),(0xa0a0a0a0a0a0a0a,4,[4,1,3,5],true),(0xa0a0a0a0a0a0a0a0,4,[5,1,4,3],false),(0xaa00aa00aa00aa,6,[5,1,2,4],false)]
def n34z2:List SliceD:=[(0x5500550055005500,5,[1,4,5,2],true),(0x5500000055,3,[1,2,5],false),(0xaaaa0000aaaa,4,[2,1,3,5],true),(0xaaaa0000aaaa0000,4,[5,1,2,3],false),(0x55005500000000,4,[4,1,2],false),(0xaaaaaaaa00000000,6,[3,1,2,4],true),(0x30003000300030,4,[4,5,0],false),(0xc0c0c0c0c0c0c0c0,4,[5,0,4,3],true)]
def n34z3:List SliceD:=[(0xcc00cc00cc00cc,5,[5,2,0,4],false),(0x3300330033003300,6,[4,0,2,5],false),(0xcc00cc00cc00cc00,5,[4,5,2,0],true),(0x3300000033,4,[5,2,0],false),(0xcccc0000cccc,4,[5,0,3,2],true),(0x33000000330000,4,[2,5,0],false),(0xcccc0000,3,[2,0,3],true),(0xcccccccc,5,[0,2,3,4],true)]
def n34z4:List SliceD:=[(0x33003300000000,4,[2,4,0],true),(0xcccccccc00000000,6,[2,4,0,3],true),(0xf000f000f000f,4,[5,1,0,4],false),(0xf000f000f000f0,5,[4,5,1,0],false),(0xf000f000f000f00,4,[1,5,4,0],false),(0xf000f000f000f000,5,[0,4,5,1],true),(0xf0f00000f0f0,6,[1,3,0,5],false),(0xf0f00000f0f0000,4,[5,1,3,0],false)]
def n34z5:List SliceD:=[(0xf0f0f0f00000000,4,[4,1,3,0],true),(0xf0f0f0f000000000,6,[1,3,0,4],true),(0xff000000ff,7,[0,5,1,2],true),(0xff000000ff00,6,[5,2,0,1],true),(0xff000000ff0000,5,[2,1,5,0],false),(0xff000000ff000000,5,[5,0,1,2],true),(0xff00ff,4,[1,2,4,0],false),(0xff00ff00,4,[2,0,4,1],true)]
def n34z6:List SliceD:=[(0xff00ff00000000,8,[2,4,1,0],false),(0xff00ff0000000000,8,[2,4,1,0],true),(0xffff,4,[0,2,3,1],true),(0xffff0000,4,[3,0,1,2],false),(0xffff000000000000,6,[1,3,0,2],true),(0x4400440044004400,4,[4,5,2],true),(0xa000a000a000a,3,[5,1,4],false),(0xa0a00000a0a0,3,[5,1,3],false)]
def n34z7:List SliceD:=[(0xa0a00000a0a0000,3,[5,1,3],false),(0xa0a0a0a000000000,3,[4,1,3],true),(0xaa000000aa,3,[5,1,2],false),(0x550000005500,3,[1,2,5],false),(0xaa00aa00000000,4,[2,4,1],true),(0x5500550000000000,4,[4,1,2],false),(0xaaaa000000000000,3,[2,1,3],true),(0x3000300030003000,4,[4,5,0],false)]
def n34z8:List SliceD:=[(0xc0c00000c0c0,3,[5,0,3],true),(0xc0c0c0c000000000,3,[4,0,3],false),(0x330000003300,4,[5,2,0],false),(0x3300000033000000,4,[2,5,0],false),(0xcc00cc,3,[4,2,0],true),(0xcccc000000000000,3,[2,0,3],true),(0xf0000000f0,4,[0,1,5],false),(0xf0000000f000,4,[5,1,0],true)]
def n34z9:List SliceD:=[(0xf000f000000000,4,[4,1,0],false),(0xf000f00000000000,4,[0,1,4],true),(0xff000000,3,[2,0,1],false),(0xff000000000000,4,[2,1,0],false)]
def n34zi:=(@Index.branch SliceD 40 (@Index.branch SliceD 16 (@Index.branch SliceD 8 (@Index.leaf SliceD n34z0) (@Index.leaf SliceD n34z1)) (@Index.branch SliceD 8 (@Index.leaf SliceD n34z2) (@Index.branch SliceD 8 (@Index.leaf SliceD n34z3) (@Index.leaf SliceD n34z4)))) (@Index.branch SliceD 16 (@Index.branch SliceD 8 (@Index.leaf SliceD n34z5) (@Index.leaf SliceD n34z6)) (@Index.branch SliceD 8 (@Index.leaf SliceD n34z7) (@Index.branch SliceD 8 (@Index.leaf SliceD n34z8) (@Index.leaf SliceD n34z9)))))
def n34Z:List SliceD:=n34zi.flatten
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok:AA n34R n34T n34Z :=
  (zAppend (zAppend (zAppend (show AA n34R n34T n34z0 from zCons (mkMap (m:=0x740830) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x34a781) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x920704) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x57a318) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x7340b9) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x96412b) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x58062a) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x5713a8) n29B n29L (by decide +kernel)) (zNil))))))))) (show AA n34R n34T n34z1 from zCons (mkMap (m:=0x7049a3) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x517b29) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x62b95) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x19473a) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x520610) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x826051) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x269141) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x280641) n4B n4L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n34R n34T n34z2 from zCons (mkMap (m:=0x741830) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x600420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x806251) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x219641) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x120750) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x193751) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x520106) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x268114) n5B n5L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n34R n34T n34z3 from zCons (mkMap (m:=0x380516) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x921704) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x521618) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x200507) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x206914) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x510206) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x16314) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x96512) n11B n11L (by decide +kernel)) (zNil))))))))) (show AA n34R n34T n34z4 from zCons (mkMap (m:=0x150306) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x158316) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x280047) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x520168) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x461029) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x741183) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x805127) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x217049) n12B n12L (by decide +kernel)) (zNil)))))))))))) (zAppend (zAppend (show AA n34R n34T n34z5 from zCons (mkMap (m:=0x126058) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x184127) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x400962) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x201586) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x710248) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x311865) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x60428) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x71384) n17B n17L (by decide +kernel)) (zNil))))))))) (show AA n34R n34T n34z6 from zCons (mkMap (m:=0x140268) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x151368) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x6582) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x12975) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x114827) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x521610) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x260041) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x207141) n1B n1L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n34R n34T n34z7 from zCons (mkMap (m:=0x217041) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x126141) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x200641) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x601420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x140271) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x121750) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x116241) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x521106) n7B n7L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n34R n34T n34z8 from zCons (mkMap (m:=0x206114) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x127114) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x201507) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x511206) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x20417) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x116314) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x600143) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x201146) n0B n0L (by decide +kernel)) (zNil))))))))) (show AA n34R n34T n34z9 from zCons (mkMap (m:=0x120146) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x161143) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x11274) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x110246) n0B n0L (by decide +kernel)) (zNil)))))))))
def n34C:=(IC 506 (IC 246 (IC 104 (IC 42 (IC 24 (IC 8 (BC (JC 16 8 0x4514712116112216816210)) (BC (JC 16 16 0xa769aa26ba6494496698e94796b96896a94596996296596798))) (IC 16 (BC (JC 16 16 0xa268a619a568aa469aa964ab045ab345ab369a8e62ab162aa267aa865a628ea8c9ab65a469)) (BC (JC 16 2 0xb262ab069a)))) (IC 30 (IC 16 (BC (JC 32 16 0x678b1c592314472688c622c90228b1468a0c48e2431438a2451e30)) (BC (JC 32 14 0x8a314c726b8a3a0498228518e409314605aa4d318923930c5aa2411))) (IC 16 (BC (JC 32 16 0xaf20d5230e9ab2d7963cb06503287966cb4e587241942ca0e58b38)) (BC (JC 32 16 0xa966d59316abd1b56683ab162d55306ac1074c519aaf41d54b06a308344119aac41d46663b2d19))))) (IC 62 (IC 31 (IC 15 (BC (JC 64 15 0x20218a860b3696ac1a5aaf226a3189a8e20688996466cd85a668c6a99adaa2686a3181a)) (BC (JC 64 16 0xa583aa0e1ea82a482941a6129ae80a88a942a626987a62e981a602983a68))) (IC 16 (BC (JC 64 16 0x6b81aa9206aa980a8820ea63a60c82a8322aa3a960a6c88aa8ca61e0ea8483aa0e12a6ba69a0ea)) (BC (JC 64 15 0x8a0ea8fa69e26aa489aa8226ab220aac082aa284ab3aa602ba4ae80ae2298aa68e26a6b83aac08aa)))) (IC 32 (IC 16 (BC (JC 64 16 0xa88dcab6232b061ca0f141c602bd0738bc627188c6071af41caaa3f2a18acaa2072aa83cac1a72)) (BC (JC 64 16 0x6981caa18728fc6350f2a28acb069c69227261c63718ab262cec90f2aa80cac10728ac50f1))) (IC 16 (BC (JC 64 16 0xab61c90b140c6ae3728342c986032b242cb2ac18738d41c986272816ac90603280c6a63f2618ac9a60f2)) (IC 16 (BC (JC 64 16 0xcaaf81ceb6032a980ca2aad873408aca298b2f4c1b369d2ae072836aca0d8b2a680cac903282c58b1aa82c9ab1)) (BC (JC 64 16 0x8169caa98b28a42ca2abd07369a18acec98b2a369cacda72a38dca2aa18738aa642cdaa862b389a861ceb60f2a983cabe072))))))) (IC 116 (IC 64 (IC 32 (IC 16 (BC (JC 64 16 0xa389ca26232888bcab60b2a982ca0ebd073caaf83cf22b60f342aa83cf12a60f38061ca010724342ca2a2f28862ca22990b3)) (BC (JC 64 16 0xaf89ca21ab26988ca210b24088cabe232836a62ce0ea58b383ad42cd869a03341a680ceb50f24140c9a62b2418acab62b2))) (IC 16 (BC (JC 64 16 0xc8a680cec9ab2696ac9a98b2a962cb2ac98b3436aca990b2ad42cab50328a6ac98a2b28a43ca2ac9033af8bcab62f2)) (BC (JC 64 16 0xc1aa83ceae0f242a883cea20f28188cabd0f2d3a642cf3e862b362a18acd0a862b3cdab83cd0a0f2438dc90a2b28a61ca0da72)))) (IC 32 (IC 16 (BC (JC 64 16 0x8a69ca2907240a18ace862f261a489ce229227340a188ce8623283ab61cd860f24183ca2a0f28883cabe0f2c9af83cd06aa0f3)) (BC (JC 64 16 0xaa8a83ceb6a60f36283cab62a0f3adc4a983d106b6033a16ac9850b261a642cf42990b3b142cab5072ac41c9058b24143ca863f2))) (IC 16 (BC (JC 64 16 0x438aca2ac90b38aad40cd8a23288ad40ce2a0dab38a8362ce2a0ead874618a83ce2a0d0b38a83af41d1062a0f388836ace220d8b3888342cf2a0d0b3)) (BC (JC 64 4 0x62b041cf0aaa3f3c1aa8fcf06a2373))))) (IC 64 (IC 32 (IC 16 (BC (JC 64 16 0xac81e9898fa8eaf41eeba0baab81ea8a33aac89ea8da7aa069eabd07aa960eb46bd07bb262eab107ab162eb12863bb)) (BC (JC 64 16 0x62ab81eea58ba62e62587a8fe6390ba418eeaa63ba8ee68a3baa18ee90637a898cea32ae07ba68ce98a9a0fb))) (IC 16 (BC (JC 64 16 0xa461e98796160ea8a3fa8d42ea3798ce507989e60b96982e9a607a69e58a2fa8962e98a0fa)) (BC (JC 64 16 0xa18ceaa60ba8283ea89afaa16be98aba2fb62a389efdf1ac98bca98fea863fa8e8bea3a0faa389ea8227a81e506c58bb)))) (IC 32 (IC 16 (BC (JC 64 16 0xc2ac89eecda7ac6b262ed0ac58bbcbb162eec6c98bb8e428bee3a862fb8ea983eeae37aa38dea8237a818cea318ba62a68ceea633a)) (BC (JC 64 16 0x8d41eab60ba8269e98907a6289e98a07af4d1af41f23907a8e69ea398ba8e61eb02a63bb83a28eef0aae37bb341eabe27a))) (IC 16 (BC (JC 64 16 0x60e6b10ba6062e982c98bb8eab81ef0acdafbc0a68ceeba0faa881eabe07a8180e98a8227bb2b162ed868227bb361e9818fa)) (IC 16 (BC (JC 64 16 0x8162ea018ba62ae80ee2ec58bb83b162ed8f9d16263eeb907aa963eaad87a6042e90583a608be9820fa60a683ee0183a)) (BC (JC 64 16 0xa28bea862faae8beb0aba2fb8242ea0f9a683eaa60faa980ea039ae80e9af9e1890ba4162e98a0ba)))))))) (IC 252 (IC 121 (IC 64 (IC 32 (IC 16 (BC (JC 64 16 0xb360ea3227a8c81ea3237a62a98cef26c98bbb1c6b262f2c726c98bc8e8fea3e3ba8d8ce90b9ae42e9050ba428bea2f9)) (BC (JC 64 16 0xb160ea3a8e27b898eea063ba698ee98a3ba618eeacdafac1b36bed8aa63bb81a28eef468a3bb69a28eeecd8fac9b363ee0ecd83b))) (IC 16 (BC (JC 64 16 0xf162a683f2a6c58bb6963eac58fac4ad41eeb507a89a461edae9187b616be9858ba6163e982b62fb60ad80eda583a60a461ee02c583b)) (BC (JC 64 16 0xb342eb3ea60bbcfa683ef329a0fbad83eac507a8182eab603ab16be9a5afa626beabd0ba80b162eec6a58bbd1628bef458a0fb)))) (IC 25 (IC 16 (BC (JC 64 16 0x60a980ed05818bb62a960ed82a58bb8e628bed8a3a2fb8e6283ed8a3a0fbc28e83eea6863bb8daf41eec50baad42eb12b50bbad8beb02b62fb)) (BC (JC 64 9 0x34abd07bacaf41ef368e27bcda089ef4681a7b62a980eeca258bb89b262eec5058bb))) (IC 16 (BC (JC 128 16 0x638284c0c70aaa0214041b160851d06320d931c2ac8184c1058e0d741428103060a0d8b1c2)) (BC (JC 128 16 0xa18e8503050aba0614031c2ae808507050ab20a14631c2a28c8543190b2ac98e1d6c142828185451d0a0206141c1))))) (IC 61 (IC 29 (IC 13 (BC (JC 128 13 0x78e75143c422ae8286c75d050d820a14141c2d1ae82870162c70ecac58e1c131c2b1b26387639564c7133aaa021b1d54043)) (BC (JC 128 16 0xa48d95451f2a99825314981931b26024d0c7ca8e930725864b0498f9319258e4c8))) (IC 16 (BC (JC 128 16 0xb16094d6c729ae4a149b26094d1261a4b1a04a63429554c72aa58e531b44a636b954d05288e4c149)) (BC (JC 128 16 0xa88195551f2aa63e553464a4093411b2aad8655430caac4294814cc12c864d711caa8a66096c925a18e551c6ca)))) (IC 22 (IC 6 (BC (JC 128 6 0x182891d163a24146855c0ca)) (BC (JC 128 16 0x69b2d30169aaca1d98fb315660eca059a28ab55507698acd9205a88b35b116a02cd5405a))) (IC 16 (BC (JC 128 16 0x8362b500c569a6aa02dd820da89b2c366c90ed5547da8db345116a06cd834da42b3622ecc159)) (IC 16 (BC (JC 128 16 0xa980b540d36a258ad40355ab262b550c36ac186d5446daaa82b554c56ac90ad20d98862b551036a298ad34c15a)) (BC (JC 128 16 0x628ab4c31569862ed30c4da6288b4c3116a0daad41b4da816ab502d36ac502d50c55aa188b510d569a60ed34c0da))))))) (IC 109 (IC 59 (IC 32 (IC 16 (BC (JC 128 16 0xb26ab55e836901aad56a05aa08db514d56a06c1a6db0c05aa28fb506856ab602d20c7da438db51a85690636d46a05a)) (BC (JC 128 16 0xb040b585551f6e2d8ad5145da8069b48115690a0ed4030da8041b483016b06aa3edd044da8042b5015e836daaaa02dd1355a))) (IC 16 (BC (JC 128 16 0x408fb51e81690aaa3eda146da408db487156a2902d3145da6289b48711690222d44205a826ab4d5056a09a6d35405a)) (BC (JC 128 11 0x85c786844c3832ac98ada1b55a6842b4871f690a3ed47a15a)))) (IC 31 (IC 16 (BC (JC 256 16 0x88478122816281618168818082467a457965227a4679657966792279697978)) (BC (JC 256 15 0xb821b123b1b064a967a968a947a944a9a845a123a1a09890))) (IC 3 (BC (JC 256 3 0x20c146c1c0)) (BC (JC 256 16 0x6ac967c964c98a23ca68c945c98c45ca40c946c941c923c921c943c944c947c9c8))))) (IC 56 (IC 32 (IC 16 (BC (JC 256 16 0xe046d9d844d16ad1d069c94740ca60c962c922c942c98923ca63c961c920c9)) (BC (JC 512 16 0x6b8cc6220d1094684904250212850984114060084f97c3c111d2e8))) (IC 13 (BC (JC 512 13 0xd54943a4a052691409c47204c90262873198314a65120)) (BC (JC 512 11 0x5e2e168b056182a2c7518e42a920d450aa350)))) (IC 30 (IC 14 (BC (JC 512 14 0x8b02cf818267c12060609a304d18141c0b5e0609af0485818741c131e0700c181)) (BC (JC 512 16 0x21c4a2e25af131e438a42c4c032e2a258b1504d78a8267c533e258f12c38960c4d4c790e2d8b1388))) (IC 16 (BC (JC 512 16 0xd86a10f4281a168d0e83319069c4b443a0e2e01a71514c58a22c4c3a0e290712cb89)) (IC 16 (BC (JC 1024 16 0x8a2208621082200237e5f87c1e8781d8741c8701b8)) (BC (JC 1024 6 0x96250922408e230)))))))))
def n34X:=cutIx n34zi n34C
def n34t:Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[[]],[2,3,4,6,10,11,12,14,15,20,22,27,28,30,31,33,34,35,37,41,42,43,45,47,49,52,54,57,59,60,62,63],[0,1,5,7,8,9,13,16,17,18,19,21,23,24,25,26,29,32,36,38,39,40,44,46,48,50,51,53,55,56,58,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp:TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg:Cf n34R n34T n34E n34t 991 32 32 n34X:=AE n34B n34tp (AD _ _ (by decide +kernel)) (by decide +kernel)
def n34w:Code:=K 129 0x1f7a2c65831e7c29e4a17b0753929b258 1024 409 [0x3dec67c5973c46424377a6866fe2c69c683eadfb7dc79244e6bddf7d7f5d4d8f425fa226759baa80e84b6e72affe3cd2bc699376fd88f87e04ba58f02f6b567175dad8b123effc7b526b8ddeac9954473bd]
def n34h:Code:=K 247 0x7b9e588c4ff6834b921ed08bf1f6015b8c4a9f761b0a3fc0d05eae36c187c0 1024 409 [0x23cae33d5628e651aa07296a06343cbf70deb4ccb3c2f1fdac5bdb2db40e2d9ae6fd9f362a86a0a7a9dad1800f466349b80e07cbf3bc9e184821ee6b195659bcce67630e8f631b4ff43786abdcf5c971a39aee45841874e28a6f5b2ea43c8c19baf53967e93645b41dd742f4c77f6383bdb98db73ad42d6ea7c3d4e800ab31dc8d69cfdef063ac9bddac02892bcfadb8494fdfe5d7ae42b1ddb73]
def n34j:Code:=K 513 0x1fec707da11f642c4be530d58c7e319f8a0dc2a74df2648b17163edb2271b641f865e4c9c871b0f37a03ac74927fdc98c64694e5d0b253b625f0938be911b5a44 2048 372 [0x375d71b39486bc20da81e7680d74ee6523f8791a919d36d0eec19f3be67cae68dd3966a07e89b6c3683a3f3e6c2d80459ec383d88bd9cc32c794d185b3d54e6f07533a969fa886b372d43ad1e4e8d6f54a5febde47523e3d6d4d46e11a9ec6d93aad58874d1ce5cbd386721a534845689afb1f5bea7c6f89f0bcf28da9f48ec57a9ac740ea9d4ba5929ec8d9462b428e6540f823a46c865b4f56eac785aab4fea82d50c615c29849b41a067dd9672b58018d5facda1c1480eff1fdbfa7eefcdf7bed7d2fa1f23c7055a5f49b2f7a7b59edbcb6e7a2344e987b492a11bcdda5adb433df6ece2f6c6d57a1adf6becd334e6f493d9698a036640a812fe5fb3f57e8c591521ad9e7a8ed0c624da1f4deb5d65a5531eae703a65a120a2acf71c00876e1b05730a6d779fb42683011a6b6383a719a774e6826c6b1b68eb96f03db4f331d14e299704856cf5c342d612ef44d56bdd199e40068bd7cf0deb058d7f9ff3d67b]
def n34g:Nat × PackedIx:=PX 1024 96 1048576 102 [0xdb7500232ed3280f57d5002801de801232c02353cb280a0077d436dd3353cb02a1df2cb5ad60ab4c318c6ce8000234c1df4c0a800d3048a0048000082d8b6b1ac6a002acb07702000d03401234c0aa80a00085a96a0ab2c0a8770033ad30081dc48f53d412280022800232cac6b1ceb3ade3781dc2aadab6298a61dc0894e5312077e2b8a1200802077f5bd6f47d1f3bcef4fd30a808cb008d0b42cc7310a848d3f4fcbf2ff27c902048cbb2e1202a0202adc370d4c2af43d0f0fc3ddb76f2fcbf2bca0ab531d074dd775d0f43e338cd4f53dcf73deb7ad1b4600000e1b86a02801dc771204802008d334ccb32c0a82a]
def n34m:=MX 991 1436 1024 204 [0xf7c4812048f7c4812048123dfd334cf7c481204812048f7f2ccb3df120481204812048f7c48120481204812048f7c48120481204812048123df0a82af7c0802008f7c0802008023df0200802008023df0a82a0abdf020080200802008f7c08020080200802008f7c08020080200802008023dfd334cd33dfcb32ccb3df0a82a0a82af7c2a0a82a0a82a0a82a0abdf0a82a0a82a0abdf0a82a0a82a0a82a0abdf0a82a0a82a0a82af7f4cd334cd33dfcb32ccb32cf7f4cd334cd334cf7f2ccb32ccb32cf7f4cd334cd334cd33dfd334cd334cd334cd33dfcb32ccb32ccb32cf7f4cd334cd334cd334cd33dfcb32ccb32ccb32ccb3dfcb32ccb32ccb32ccb32c,0xdeb7adeb7af7f73dcf73dcfdf00000003dfa0280a03dfd1b46d1b46f7f73dcf73dcf73f7c771dfdf00000000000000000000f7c0000000003dfd1b46d1b46d1bdf000000000000000003df0000000000003df000000000000000f7f46d1b46d1b46d1b46d1bdfd1b46d1b46d1b46f7f46d1b46d1b46d1b46f7f73dcf73dcf73dcfdfdcf73dcf73dcf73dcfdf12048f7c771dc771dc771dc771dfdfdcf73dcf73dcf73dcf73f7f86e1b86f7c771dc771dc771dc77f7c771dc771dc771dfdf1dc771dfdf1dc771dc771dfdfe1b86e1b86f7c771dc771dfdfe1b86e1b86e1bdfe1b86e1b86e1b86e1b86f7f86e1b86e1b86e1bdfe1b86e1b86e1b86e1bdf02008,0xddb76ddb76ddbdfa0280a0280a0280a03dff0fc3f0fc3f0fc3f0fc3f7fc3f0fc3f0fc3f0fc3f7f43d0f43f7f8ce338cf7f76ddb76ddb76ddb76f7f76ddb76ddb76ddb76ddbdfdcf73f7f7adebdfd1b46f7f8ce338ce338ce338ce33dfa0280a0280a0280f7f8ce338ce338ce338cf7f8ce338ce33dfd0f43d0f43f7f8ce338ce338ce33dfe338ce338ce33df00000f7e80a0280a0280f7f43d0f43d0f43f7f73dcf73f7f7adeb7af7f7adeb7adeb7adeb7adebdfd0f43d0f43d0f43f7f46d1b46f7f43d0f43d0f43d0f43f7f86e1bdfdeb7adeb7adeb7adebdfd0f43d0f43d0f43d0f43f7f7adeb7adebdfdeb7adeb7adeb7af7e80a03dfa0280a0280f7f7a,0x1d0741d3df1d0741d0741d0741d074f7fd6f5bd6f5bd6f7fd6f5bd6f5bd6f5bdff2fcbf2fcbf2fdfdc370dc3dfd4c2af7f53d4c2af7f70dc370dc370dc370dc3df1d0741d0741d074f7fcaf2bcaf2bcaf7f70dc370dc370dc370f7f70dc370dc3dfdc370dc370dc370f7c741d3dfdc370dc370dc3df1d0741d0741d3dfd4f53d4f53f7f75dd7dff2fcbf2fdff2bcaf2bdfd0f43f7c741d0741d3dff2fcbf2fcbf7fcaf2bcaf2bdfddb76ddbdf1d0741d3dfe338cf7f75dd775dd7dff0fc3f0fdfdd775dd7dfd4f53d4fdfd4f53f7f76ddb76ddbdff0fc3f0fc3f7e80a0280a0280a0280a03dff0fc3f0fc3f0fdfddb76ddb76ddbdff0fc3f0fc3f0fc3f7f76,0xf2fcbf7c481202a0abdfcbf2fcbf2fcbfdf0a808f7f53d4c2a0a82a0abdfdc370f7f31cc731f7c480a82af7f2ecbb2ef7f53d4c2a0a82af7fc9f27c9f27df0ab53f7fd1f47d1f47d1f7f2fcbf2ff7fcbf2fcbf2fcbf2fcbf7fd0f43dfcbf2fcbf2ff7f4fd3f4fd3f4fd3fdff27c9f27dff2bcaf2bcaf2bcaf2bdff0fc3f7f76ddbdff47d1f47d1f47d1f7f4fd3f4ff7fd6f5bd6f5bdff2fcbf2fcbf2fcbf7fd1f47d1f47d1f47d1f7f75dd775dd775f7f4fd3f4fd3f4ff7fd0f43d0f43dff2bcaf2bcaf2bcaf7fcbf2fdfd3f4fd3f4ff7fd6f5bd6f5bd6f5bd6f7fcaf2bdff43d0f43dff5bd6f5bd6f5bd6f5bd6f7fd1f47d1f47d1f47d1f47df1d0741d074,0xab53f7c4812008f7c2a02008f7f53d4f530abdf1204812008f7c08cb32cf7f53d4f53d4c2af7c480a82a0a82af7c4802008f7fd1f47d1f7f530a82a0abdff4fd3f4fdfd4c2a0a82a0abdfcbf2fcbf2fcbf2ff7f42d0b42d0bdfcc731cc731f7c2a0200802008f7fd3f4fd3f4fdf1200802008f7f530ab53f7f4fd3fdfcbf2ff7c2a02008023df120480abdff43d0f43d0f43dfd0b42d0bdf1202a0a82af7fc9f27dfcbb2ecbb2ef7c48023df0ab53d4fdfd4f53d4f53d4fdff2bcaf2bcaf2bcaf2bcaf7f4fd3f4fd3f4fd3f4ff7c2a0a848f7f53d4c2a0abdfcbb2ef7c2a123df0a848123dff5bd6f5bdff47d1f47d1f7f530ab530abdff2fcbf2fcbf2fcb,0xac7dfac6b1ac6b1f7c2a0a82a0a848123dfd4c2a0abdf0232ccb32cf7c77cb32ccb32ccb32cf7ca6298a6f7c080abdf0232cf7fc9f27c9f27c9f7c481202a0a82af7f78de378de3dfac6b1ac6b1ac6b1ac6b1f7f75dd775dd775dd7dfd4f53d4f530a82af7c2ad4c2af7f78de378de378de378de3df1df2ccb32ccb32ccb32cf7fd3f4fd3f4fd3f7c2a1204812048f7f78de378de378de3dfd4f53d4f53d4f53f7f42d0bdfde378de378de3dfde378de378de378de3dfadab6adbdf0a82a0a848f7f4fd3f4fd3f4fd3f4fd3fdfcc731f7eb6adab6adbdf1202af7c2a0a808f7c480200802008f7c2a12048123df0a82a12048f7c2a0a82a0a848f7f530ab53,0xf7fd3f4fdfac6b1ac6b1]
def n34a:Code:=K 757 0x1ff3c932596879c6c2d931eab924a4d6e4994b61fd7046ac4ee4c3c3686ec4ba19d93258fdc38af13136e41f2a2b856ba24f3b889b4664ecc97138fe499389c4c7be2987ac9724e4776a10f979262c72c62be4ac47751c1ddc1372a4b1da88 2048 372 [0xe5bbb75768b5405abb0f1ed7eadbb075dea6123b83c2ea5bf73e6e1e65b0bbaebe03072ba8704db7ac3b9eabe71cd5e3bda495c4f87bdd561c441475ae9fa9fa23db16da2800074d01d7382f00de9bfb5af1fde59f9e1f46698e2fa8f3fd02d0368bcde93c0f85f77dc7a60cd32fd6ee6f91f4062ddbb46bd96f1d978e6efd748a90d74b6ec7a8ed6c1d33b4d05156e56499e9bce4c7d93adee0e5fa39c0ed8e13bab928876a79e573742e41ba358e84701d674a2c67ac0eb78ea2d9ed8fa18f6e29cc78d6b3e1859bb1f1de37c237b6ccebd9ef5a386d0bc35ee3d70d1bada132e355adb52e9edf3af74be9118daa84bf3bee2e2958f58cf4e6780ee6ed1c9f7b858e5cdc3543d0dbfb23523b9e66f47656886e7b1f6976ad71a254874edf9b9356e9ad4c41b946dada1ae5ea3c860dca9e59bad76e59a0f74ed9b736b776ecfbe3786e2dbdaa5cd762e9bc5f4de93e78e30fd6c914dbd404136e83a848b3d8706d1b4b682658e617b769e45c4b7fe87df5bcf61eacdababf41e7f687ac9b6b7a4e6c99e675fe8fdcba6721cfad419d2d675235b9a718e2bb13b6f19e0db35e0b72e15c1f4969fda9a3fabeeee7da834eb8405494f9d6fbd96f7b6723ae2db67b36e7d8cdd43bb31d8bb974e686e6fc91cbb907bfaf346730e59d57ab76f2f5c9b486c079e51baa710ed7bb374bc9d47de1eae95e8bc3ba5748e6cd3de5280,0x62873739e53c0b6bf3d]
def n34d5:=F Wd 989 ((U 1024 51 [0xf739aaf25f83dc6]).take 6)
def n34x5:=(B n34d5)
def n34d6:=F Wd 989 (Y n34w 1005 1024 [0xfcc5dfb7d98be64f9fccc5dc3fecc5d4f9f71e2a2e9c268fe2a2eb8a9b9ff64cdfcc2062b998a87b998b073b998b66c3fe5564eba71f2a2bacee3170f718ae2bb8a8eb3e7fdbecc5c3f71c3cccdc3feccd711d01e666ae0e77f770e54dcf391fccc165d385fccc165dfb33500703f8a9af6379fccc168e5f7eccb32e3e74110cc16d49dfecc8e5f5cccd49dcdd776f15373d77735dfcccd401aafe2a6bd8b67f32a6bd88a7f332b21fbf6656f30c4fe660b68c0fe665643f7eccace7db395df30befe34d2b39995a5e7dfb334e77141fce2c834a1f71641bb8fb8ba50738bbb817dc327f4906ba6b1ee7014bf998b87f0075fc54dcf391c127f32bbe617dc107,0x274b7a695bece96f2b4bcff2adc7b65d055a4f01ee6aa573339aa95c59ccc1698dd7ecc168e1fe69a567332b4bcf033ef9982cbae3bf998b66fb6c60bdccc3321982cbb87f8d34ace6656979f571e2a564ebac8bf8a9523d671586bc4151f593ae9c78c581df7e54835f73fe54dcf665fede2a2efd97e7f15a08e65416d7b799535ecba3f998b87f85bdfccc5c3fe52eb12fe6f36c60bf55f7f33059755e7f15373feca1bf9840c5733150fd])
def n34x6:=(B n34d6)
def n34d7_0:=F Wd 989 (Y n34w 1005 1024 [0x14330cc8660b2b998b66dfb3174a1f662b998be3cdf662eee3eccd407ce8230cc165d73334e87733174dd773334dc776141fcc2062eb8c5dfb70131fccc3bd77eccd7b096fe6a1990d4165dfb5174a1f6a2c80fbe3ed45ddc064fe6a34177ed4dcffa8bae536bce3ed4adae6a6e7b9a9b5fc3ed4de0ec14bf9a86643505977ed45d287d952b6d7fca8bbe1c545d635ce3eca9af6fb517771f2a2e9c70fb2a6bd9cd4d371dd8227f3ed1d4adbf654adb9ff662ef0189fed4ada11383afe6543bf7eca5df37daad5d7787caf7b056826bb7da95b422706dfcca95b4157f1579bc5df951f174e3e545d38e009bf8a8ba82a6e7fdb8024fe654d7b022fe652ef98107,0x7eccd5c1b8ff654d369ddbc54dcffb1aefe65417a195177006b3f99510ca5d401a2fe6545f31a0fe2a2e968fe6556d732b73dccadafe1f656f0762c5fccab05d2c1fccab05d2bdfcca9af62b5fccaaa5d74a37f32a6bb142fe65407ebb140fe6503f5d89e7f32a6bb124feee9ca8ba45bf99535ec44bf99866433059747d7f3391bc5d1f1fcce46f174777f330ccba343f998665d19dfcdb182fd191fccc165d18dfccc3bd74617f36c60bdcce46f10cc3321982c8661deae662d9b7ecc5d287d99af6fb3177c2deff662b996198bae662f8f37d98bbb8fb3150f433160e743316cdae3177ece662f99ccc5ddc70fb335002fbf998b66d161fcdb182f73391bc,0xffb772982a9a6b9952a19ff002a2e9c7cea6e9f83e47087c8fdc395175d83e47087c8fdc395373dc545d669fedf2a2efd97d7f95177ecbe3fca8ba70bbbf0f32977cc943f99d15e39951a0e664a4ee664837eccd5c7d94bbc101e7f2395177c224fe6f2add7882a566eae6f2a2c56fbf2a2ef8445fcca82fdc021efe654d6edce87f32a69cefe2bdf177eca8b80fb2a6a00e67f32a6a00e57f15182a2ee7fd8e47f32a2b995177006cbf99527f7732a4b6ee6509ac1cca9073b8aa6902bb9952cdbf3a08c330597571f654d287d952c373fedb1535edf6545f37d95152fc07d953771f2a993cad045de1f2b4110ca82db10f954d35cccd5c1d0ff662eae0dd7,0x12a2eaf4fe2a2eaf2fe2a6e7fd9777f32a6aecfe67517433a23a1b64f6009edcc5219430432ba11cca9523b9952657732a586fca9a71f654d615feca9abc3bdbcca9af65cdfcca8ae654d7b2e4fe2a2eae2fe662c837c2defe654dcf59dfcca95bece96f1cca926732a4d2ee654acbf662c83ecc5819fee609efb67295cca590dfb31571f662c81ccc55c78fb2a67fd94bac73f9bcca8bac3baaefe654178b39950595cca82fcbf701e674b78ae662c81ccc5819f7ecc5d5c7d95373feca9b5fb8f32a2ea6cfe6509975357f32a2ea64fe6545a825efe2a9a56732a56979dddcb8ddbb9510ca82c82a9a56432a4bceae654ad97efd952b543e5532a194b97ef8,0x1654d629fc54aceef1d44152b374152b274152af741501e82a2810543bd054965d054b05d38f32a2ebc6ec3bf9952bb7daf619fc54adbf2a2ef8f952b6b8a9be33fede780a8e6e6])
def n34d7_1:=F Wd 989 (Y n34w 1005 1024 [0x64b4ee650c10ca1321955f3a0af7b055330568221952667432a5d7b05fb2a50cee65493399505ee654ad97fd9592bc732a49a417fb2a49a407fb2a568f9fedb182f73391bc4330cc8660b2c83eca9268d5feca959cce96f10ca95950ffb2a56839feca959cce96f15ccc5903998b033d9becc5b3404ff2a9a2bdcfbe654a15dcca8d05fb2a0b2ea5fe2bdf175db7f15ef60ac51e2ed43c55345d749fcdb182fd705fcdb182f73391bc4330cc8660b2b998b66d5c79951a0bf65451037afe662c837ecc5d5c143cca132eb58fe654510352fe654165df1e6549339840a959cca887b9952cdbf654d4bfeca9adebe7f995352f64dfd80af7c732a59b7eca9a50af,0x5b63a83c17fd9505e2df6d8c17cc2ff7e5ba7bbbd3dcc13d8413d801482a9a56fb2a56979fef0150effb3993e46e867237c75d1e338c00375ee3398af7a19588ba1957aba1cc568239951f5b3b9951f58bb995863a1957abb055b2ec32ad3780f732ba1553b99ccde199ccc334eaee6619a747732a4deee650c10cab01d0ca1321955f3a0aa68a0733a23b0ce66f059ccc16989dccc16981dcca92ebb99d11d8600543bdcca])
def n34d7:=(n34d7_0 ++ n34d7_1)
def n34x7:=(I 256 (B n34d7_0) (B n34d7_1))
def n34d8_0:=F Wd 989 (Y n34w 1005 1024 [0xa1951408654b05dfb2a2eb7aff6545d287d95175ac7fb2a2eb52ff65451039951ebae6545a878fb2a2eb48ff654df15ff6545d511feca8bbb8fb2a2ea6aff6545d4bdfeca8a20732a5643c0a30ca95975cca8b50732977c3995373dcca9b5fc3eca8ba96bfd9534ff7fb2a3d86574186509a21952ab7432a582195041ae654df0e65461951778399534dc776fb29778399535d88d7fb525975cd45df0e6a6d7b9a8bbc1cd461a8baec113836fe654ace2bdec154d10ca8a0432a582efd95373fe545d38fb2a2eaf0ff654d76279c187f32a2eb995373f802afe6545de00a3f8a8ba7009bf995177c01afe6547c5dfb2a2ef001dfcca92cba02bf99535d8047,0x7eca959cca9595cca590d73297c399533f87d951783b11afe2a2e9c116fe6a2e854fe6a2c86fda8badebfda8bbe3ed3d94c350221a8bb5ff6a2ea88ff6a2ef0fb517621f69eca9aec14bf995175d8287f15ef8ba13bf8aa68ba123f995175d8237f32a56736ca4b219524c86546821952b2b9a8b97b995161f7dfb2a6e7fd95175987fb2a4b6b995177c57fca8ba71f652eaf0ff6545dafe1f6545d399feca92c86d866e65175cca8bbe1cca8bbc1cca9b1076089fcca8a05dfb2a2ef8fb2a6d7fd9535dbeca8ba51bfd951748d7fb525974227081fcca8bbe01f7f32a4b2e83cfe654adbf654ac865461952b2ef0075fcca8baec0e3f9952b38af7c4352b57,0x4d67f36c336f19cc0a61951f177eca9a94b9a8fe6d8a8ba663f9b62a2e986fe654daffb19e0297787d9535d8b17f32a2ea1cff6545d762c1fcca8baec57bf995140bbf654daffb2a6bb146fe6545d285fcca80f5d281fcca959bae93efe654ace654b073281e86545021952c177eca9acc3fd9537c57fd9535787fb2a56432a565d732977c3995373dcca9b5fc3eca9a873fd94bbc0ee7fb2a69d0ff654d399fedbc66e62982a9a21952c10ca902beb99535bb7732a6f8732a30ca8bbc1cca9a743bb7d9534d47279fcca8ba493f995174907f32a21952b575d23dfcca959cc0066e62a21940f432a2810ca61952c177eca9b9ff2a2e9c7d94babc3fd94bbe6,0x59517781ccfe6545d36dfcc66d8a8ba6cbf9f66e9efa47290dbca808780a8f432ae1743284d1cdb15259cfd1719f96e33bbc673019800cfb4719f48e33e8dca60af7b0ca183055330dbcae83052795d0d030ca1330caaf9e21952b37432a03d0ca955ba1952aa7432a0b21952667432a1de86de54b05732a47eee6548f5dcca919befd8cdb1515cdb151752ffb2a3e2b9b62a2ef8fb2a6e7fca8ba71f6545d5e9feca8babc3fd9535edf6336c545736c545dc07de02986540886dbe476e6293d95d08c32a582a19516435cca8b5fc3eca9a94bfdb619b98a6195d088654b0d887d9534e87fb2a2e9baff654d371ddbc545d3835dfcdb15177edb151752f])
def n34d8_1:=F Wd 989 (Y n34w 1005 1024 [0xfde0298654088600545daff95175c545daf38f95175c5460a8bb9ff6fb2a2eaceff6545f37d9517771c3cca8ba953f9951778252fe65407a1952c17621e6545d481fcca8e65219515cca921a80f32a2ea32fe2a2ea26fe6f18a8ba88bf99517701f6545de087bf9b7950239952b375d439fcca8bbc10d7f15ef8ba7fbf8af7c5d3f9fcca8ba79bf995174f27f319b795174f17f3bbc673019f7ce330019f68e53057bd82a9a21951a0ae6545815dcca8a20dfb2a6e7fca8ba71f6545dc07d95175517fb6c52ef0fb2a6a52ff654d401dcfe6de545d3b5fcca8ba743f9950239b619dde336f19f56e530ca8f886546821952c15cca812437eca8be3eca8bc0e67,0x577eca9b5ef6f32a2ef85bdfcca8bab73f995175677f32a2fd9486545dfb2a2b994c32a2ef8f379b62a4b2fdb62a0bdcdb1505eae6545cbdcca8b21bf6545d4bfedb1535937c079ac85e2b99516435447f154d175427f32a2eee3cca8bbf6545da826afe633c0545dfb2a2ebb6e98bf9b619f98e33c0530ca812b39f98e33bbc673019840660033eb5c66e62982a9a218cf0155aba19524c86d8a9590ca928ba19524775732a2e5ee65458fddcca8b1f3b99516337732a02c83995150f732a2c1cee6545b36fd951752ffb2a2ebb6ff6545732a2ed43eca8badebfd95175bb7fb6c339814bbe3edb0cf00cc20530ca8110f07c8ec20545dcffb2a2b995175987,0x119f7ce545dfb2a2f8661fcca8baca3f9a7b6c54d64dfcca8bac93f9faae9efb374f7d239486de33002a021a8190ba1e02a3d0f01430432ae1743284d1cdb0cc00a61943092ce6549339952b39952517732a490ee65491ddc57be21952b37432a03d0ca8a0432a1de8654b05daff32a04732a49b58c7f15177e545df0c5bf9b0d8066f18006ee9ca60a80c151ec143060abcde20a92cbbf2a2ef8fe02982a0441525b6bfe545d635ce3cca8bac3bf99536bd867f32a04732a2efd9536bd807f15177e54dcffb79951757a7f32a04736c521e019b78cc00a88654965dfb2977c7d95373fef01510ca92db5ff2a2e9c2f0fe2a2eb8a8bb5e70bbbf99517eca8e654,0x255345732a2c0afaddbf8aa68badd3f995174a1e6545d6b1fcca8bad5bf995175a97f32a2eb50fe6547c9339951a0bf654587dfeca8a20fb2a567398151e8650c10cae821955f3a1f76e9eeef19800cfbb719f68e33eb5c66e619f52e53057bd82a9a21940f432ac15cca8b97b99516417732a2c80ee65458d5dcca8f590732a2d9b7eca8b50fb2a2e943c7995175a57f32a2eb48fe6d93de04f6104f7da394865408e654ace654acbbf654432a2ef8cff32a04736f])
def n34d8_2:=F Wd 989 (Y n34w 1005 1024 [0x16e62986547b0cae84b0736f2a4aeee6336f2a4aaee6de54945dcca8f61955f3c432a03e4775fb2a484ff6336f2a04732a566eb20bfd9501eb1fbfd9516367fbc054715ef8b1abfcaf7c58d1feca8b17bfd95162e7fb2a2c5aff65493399502341cca959ccaaf9d057be21940f590fb2a2c52ff654586dfef01516117fb2a2c1cff780a60aa68b02bfd9516cdf2a2bd8ff654061942688654aadd441be6545d781fcca8bf6545d77dfcc66d8a92cbf6545cbdcca8b21a97f995175dc7f32a3d86562cf175db7f32a2ebb4fe6545d761fcca8f61958abb0ca134432a556eae6545106d43cca8baeabf9b78cfc272986b2178ae654590d6f5fcdbc67e0b95175bb7,0xa18015010dbcac95d0c66de5646e865644e82b1c7430019b98a8f4602bde8780ac49d0cac41d0cac29d0c00a1820abc9d0cabadd18066f2a990cab69d0dcc57410568239952b7773290ca95b3b98cf0151e865624f2b57732a568ee6564af2b37732a562ee654ac1dccac91e03dcca9563b9952aa7732a552ee7e6b8ceef19cc0660033e95c67d238cfa37298650c182a99865580ec3284cc32abe78865407a1952ab7432a552f2ce6d8a9433b9b62a50aee6336c54432a4b199cca92d3f3b9b619b78ce60530ca8f926736c33c033bbca619502341cca9373b99526d7736c33f35ca8a0736c5417b98cdb15059cdb0cfb472a56732a1dee6d867e5b8cdbc6,0x2ca8af33f9a7b6c5417fdb64f7da3952b7d950239952b587d952467fb2abd773eedd87d13b1e9ba7fa4e9fdcb9482b2d7])
def n34d8:=(n34d8_0 ++ (n34d8_1 ++ n34d8_2))
def n34x8:=(I 256 (B n34d8_0) (I 256 (B n34d8_1) (B n34d8_2)))
def n34d9_0:=F Wd 989 (Y n34w 1005 1024 [0x16545d76235fcca8ba463f995174837f32a2e900fe69eca61a81174297f32a2e850fe6d94432a4b2b99516437eca8bbe3eca8bb5ff6545de1f6545d887d95174ee7fb2a2ebb044fe654432a4b2e840fe78130ca80c32a3d86509a21952ab7432a4b2b9951441bf6545da87d95177c7d9536bfeca8bbc3eca8ba773fd9510ca8baedf6545d235fed45d089c1b7f32a2e834fe6de98654061951ec32abe78865407a1952590ca923bab995163f7732a2c86fd95177c7d95176bfeca8bbc3eca8bb10fb2a2e9dcff6545d76fb2a2e93cff6545d235c187f32a2efd95177c02cfe6545d051fcca8ba073f9951740c7f32a2e810fe6545d01dfcca8ba023f995174037,0x1f32a04736c336f19f5ae530ca8f8ae6530ca8b20e654587df7eca8bbe3eca8bacc3fd95176bfeca8bbc3eca8bb103b9fcca8ae654590d399fcf014865408e65496736c336f19b98a61951ec32ba110ca960ae654590dfb2a2ef8fb2a2b995176bfeca8bbc3eca8ae654432a2ec41dbcca8bbf6545df06a3f995174c37f319e02a2e962fe6336f2a2e960fe654432a4b2e946fe654043c0336f2982a9a21952595cca920e6545815f7eca8baddbfd95177c7d9536bfeca8bbc3eca886530ca8ba773fd9510ca8baec4f3f9951e878066de54432a4b219525175732a2c66ee654590dfb2a2b995177c7d95176bfeca8ae6530ca8bbc3eca8bb10fb2a2e9dcff,0x16545d74dfcca6195022eb7afe6545d6edfcca8f8bf6547a1b619e019b78ce60530ca80c32a3e21952590ca9265732a2c86f8f32a39951773fcca8bacc3f9952597ef014865408e65496736c33c0336f198014c32a030ca8f61943088654965dfb2a2ef8aff32a2efd95177c318fe2a2efca8bb5e71e6545dfb2a2ed7af0fe6336c545dc0798cf015175537f329865408baa23f9951f17eca959cdb0cf00cfb47298654088654acae654590dfb2986545df1f654432a2ee7fd95176bf87995177eca8bbe1297f32a4b2fdb619e019f66e530ca80c32ae178ae6545861f7eca8bbe3eca9b5f10f32a2ea42fe6336c545d43dfcc66de545d439fcca61951f174ff7,0xb2ba08650990caaf9e398cf0152b577319b7952b37732a03dcca955bb9b62a4b399524ce65468399510ca92ca0732a56732a5839952517732a490ee65491dd7ec66d8a8b97fd8cdbca8b20bfd95163f7fb2a2c7aff6530ca8f8b1abfd9516337fb2a04732a021b619e019dde336f298654061951f10ca92c8654682c87d95161f7fb2a2c30ff6545815feca8af6bfd951441be6336c545d4bfcc6780a8baedbf995176a1e])
def n34d9_1:=F Wd 989 (Y n34w 1005 1024 [0x2ca95befd574f7ea3a7bf39d3ddde9ee609ec013df68e9efb374f7d6ba7b7327be91d3df46e52195973a1b795010d40c85d0f0151e82982a3fde8650c10cab85d055345d])
def n34d9:=(n34d9_0 ++ n34d9_1)
def n34x9:=(I 256 (B n34d9_0) (B n34d9_1))
def n34d10:=F Wd 989 (Y n34w 1005 1024 [0xb6c9ef027b6f290ca8086547c732a4b2fd9516437cca8bbe3cca8bb5fe6545de1e6545d887995174ee7f32a2ebb79951749e7f32a2e91afe6545d089fcca8ba0dbf995174187])
def n34x10:=(B n34d10)
def n34d11:=F Wd 989 (Y n34w 1005 1024 [0x16545d])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L:Lo n34R n34T 12:=by
  have f5:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 4) rfl rfl
  have q5:L n34T 5 n34d5:=(f5 n34d5 (U 2 2048 []) (by decide +kernel))
  have e5:1 = n34d5.length:=by decide +kernel
  have f6:=S n34cfg (nx:=n34x5) q5 e5 rfl
  have q6:L n34T 6 n34d6:=(f6 n34d6 (Y n34h 991 1024 [0x1b4d74d7bb8baa7b02bf82b95caf54a1c15d5228af2d6b5d2a7c57ddb7f13a9d7fe4fc65d95ef6a71383a9d62b7b08fc23fb53f12bd5f1e0ae572b95caf56efee7ffc5454b7198ab9c88bfaf4f1fd7dfbe851133f4f08ffc84544412dc4af5615e42b95e42bc8c895eaa8ae572ba8af2323f2eeeeefd7d7d7d5ad6fe3b57776572bc511511bb6b5aea7e3f8999999999cdada846aa155a23911ff5f5fbe7d7d7de3d7d8ada9efa3c78baeef77bbd777b508ed4f7d05758c88c92adc97170666666666724882082082082082082084dddd9999999a6bb446464535ccccccccccceeed445445a226d111f222222223777766669af2491a22d1191914d707c2efba3,0x17a7aff85d7efc674efaebaebaefc7f1fbefbeb9446ebaeb91c5c0000005e5e5e5e5e5eb804173858baeef77bbdf8dd75ddded4ff7f51eaeeeff1fc7fe118454a5199999f839c6d78fc5447f1ff9f8a88c2308fce38]) (by decide +kernel))
  have e6:89 = n34d6.length:=by decide +kernel
  have f7:=S n34cfg (nx:=n34x6) q6 e6 rfl
  have q7:L n34T 7 n34d7:=(A (f7 n34d7_0 (GX 1657 n34m (Y n34a 991 2048 [0x1ef5fe1f01cb2952bd45411451455307b8d0fe0781e905d9b408b26ecc31a382b581e0659f0a164de0be2fbf39cfdf077a88ed7c4eaff12d7ad6d5a6df1ff265d85ea1cba2b9e65bc37186dd97a3777532d6b16f0c5a06df5ca06e7e13f81561656ec36b9fe79c80b6082e584e36fcf2cc6b09016dce7ef83bd7f84e81f03fb5fcfc072cb42aa560819e78fc7ae83c0f00a61d31562a1d4b052f9e6678b162cf1678adf7afae2a7f091388211a4fe74c9becbbdeb4fe0424fe040f4f79d326fb20517ad3faf3d53e7e0726bbce9937d04f813ad3faf3ebbda606a6b9ac87863acf32de154b6125b234545a474285efa76714328cf37753997630c33b6bc0b46c,0x827d8c2de218d7cf0d6778a5e7fc416d4f94226daceb659d4e7aa4024026c1fbb004d8212b05f1a42560dda753831b46cfdda14155bd7d605bd1eb5f12687eff09c93aace5637cf7464136057d7d6023f33f19578bf264de2c58b62fe3fb0d802e3cd05c1dbd8584f1e68739fec34e6b8f34173988e2fd8584f1e68e4f9fec34f1a8b4dee68578bf26182c5b1ac3dddbdfe79f2dd802e9715020736dce9dcb2b338207302882756d2011450582b2c00b1c6e50eb85f33ef36403ce9dfdbf1de2d3d7162f5c5eb43c8f23c8f23c8f2381c8cf337c6f9fe42f0b66c82decca88b56be16c36e51e82d6db2fce948505bf199f482de47030bdf3643e179d72054949,0x1bfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfe716b9cefe9277fa892935477d05e7184c160b9ab18d2fd9348dab0bd0f13bc52527d0549e30982c1450ddef3e82b33488220d6cd03120aa4f5f5f5f5f9f96aaf957d5afaf10655f5f5f5ed83d7d75ed603257cabebf3ce504d2be4d839e6d821c3f87f0f973850a0fdc3ead7d7cabc8f1fcf81e07e51a346b1661462bea84c278e5bb009d601309ec228a19a1b8162ac541679d1a3468d1a3468d1a3468d1a3468d10581e98a2864947022ab569f2a3e744fdbbc7c7776d6a59410582f156053748132c2fb36ad3e447cc9f0b618f8e5b378ead4b2e0735e,0xe4ddbb43acb20125559c8a8c5faabc619173a363af3abced69dc676509321252795e929293c82f20a1196cecc27984c265826b4f25de6ee2c1525da4c160aefb01f9bba143870e5b22a71737717e157d7d7fa0b05e4179a3deee5c971df0bb03eccb2b21d662e79c5f24a4f13be49493b5e742211f4fef6b9c314ce5762a1da4a487a16ab91fea9d975416a90902a19c7173ce291fc7717cb9c79ade4b8433ce42ca97e79cf21345d53cf3766bb35d9bcc766bb142850a142850a15d5bce2850a15b9dde4e4f777bbbdddeeef7f11f7ec6fc9c4bd7a9a42878c5cf38b55bf9d07c27d30484821229f280bcd1b28b52f52f142850a142850a142850ae2c1bfbf,0x450a19a8cf3bf742dfb6a1a86a1a86a1a86a1a86a1a86a1a86a1a86a1a8bf6f7d1f5a5fb199c61861861861861861abc618618618618618619a86a1a86a273e73d66fd97786f0de1bc37c5dde2e8b9e716d24a4da0fbb7569c1a4f0a142850c30c30d26a04f13c69cf9cf9cf1b8cea38c76ab830c30c30c33e44445ab56ad4a2e79c5f76fdfceb8dab5282f19b8229ad1bbd3bed43a74f02d278289c3de5cd6cde8149e4ee2053a74f025273a7afafafafcfcb557cbb2ad7f7afc9eff5f5cb70192bd17ceda09a57cabfcd5ad5ad5ad5a2789fe9cf9cf9cff73d9341f6250e3cf578a142850a142a0927857bd1fefb53c0349e0822ba3442eeaba344e0b6a0b,0x17a7a7a7a7a7a6b0ad27ac2850a0a9292df60a771a4a49d829d2d40b0a158daca82cc3045959a13c2d49e8679b60d0f6f6bf655a8bd03ab4e4f93e4f93ebdf7e5891529292137d252524277bec09f61c998abd3d3d3d3d3d3f3c2b49c11537b0c466fddfbbf7e304c983a6f26f07f070e1c380d478b9d08b7b1aece764cd0bb0a92701a8f6a85086925f09b909a5f0e7a6a17614a4eaf3cd5d04949b5973826fc7f0fafaf5f48f23b173ce2b0a4a4b0fbb7a5a2e77823d69d0b10e9b7ca888b4478b9e7148fe9b6b23d6abcf3ef73cd5dfbc0f03bf68d1a3eb2cc2cdacafc2f3cfc1b49cfa3442eedd6ad6ad6ad6ad6ad6ad6ad6ad9cf9cf9cf1b2ebb7782850a,0xd7d7d7f27afafe57d7d45a6afc5f15f5f5f5ee6bdfe57bf5ef8147e4666e672594df3e35cb6b87256cbc9659657f8e779c821426870e1c387bf6433cddf23c8c9138c27641db9e1540a9f9ca112fc2e26d90a8602329fea85f424d4cc723e36cef77bbc3a05c4c3a8be4ba2c160bbc55bc3b679bb439fbbaaee12ec677e2aea60860d0b61d2e4ea4ee55f278dde351c5403dbe00ca9b130503b5fd50bca848549e3a13c304cbacbbcddbbf87181dd55080bc9dc8ab5331bbc60838a81152439efb76d4c57d8eaf3b1f0af3abce9070e083f00430685542a573ddef772c5b778df1ac062a01d06c1af0fe1fdbef4b93acb8a8a94949e3e929293cbdf673b0e4dc,0xf27dc69df9314d717941d7ccf7e0f279f6de760ea36f01e69ee9c13b54ed4df61fc3ff1d0c2613f4160b0509f9faa6755a31a673d26ab42f42b0fbe21309db07f0ffe82c160a93e05d5b7f09f9daff3670e4ed565fa6f4bf05fa275d36cf3f2d5e66e60d73b5fafac61a62d3e6f4d5b8d3f24c5354cd468d1a346885f2cb42a9b09372fca3468c25ad1a3468d1a342d00e84da2e33708ed28c7c70be595dc9eeec50a19defe3a32d525252526ba4a4a484040404040404040404040404040404040404040404040404040404042f31030e6a07782150150e6bebebebd5e2cb76099357962c5abce7ebebebebebebdfafcba2a8ab9afafafafe76685738b6aaf,0x4850f2d5e7cfa1cce756accf40baa7468e3e3d0912cb41adda9f13df63e047fe9d87b01187e5abccb67b3d9ecf72aed6bd5679e7c4f7d8d83c85d727f9e7c65d672793bbe870a39de3ca0b2d5667e498ae70771e8efacc402c6c8c14beaaa402c6cb93b5761cf85c7ca6f50d0e50dedee4287cf82947b61bef0b468f3d553fd6f0370f62f7f2833a2f7c723599efcf0588c1727782f19dfc23582cb01b82d51058b9a82ce760bc72f7f7fbc160a13f35bf9dfba358528403bb0f32e4ea7fb696e3096a18dcf909db78aa0ea0a9f9d64869be46d1a3471f1f7912cbbc9cc8a15ba239b9771cbf166777427599e8fe96da2db5c5c8c1b56ad5ab5550fa49f8153f,0x1f3b02e420b7dac1eaa7909595a5170051654bd4bd4be8d1a344d94df2fb5873373399d5a69082e9eb33f909595ac3d7e68a5ea5ea5eae8d10b85eedd574689c16d417977f893ddbb768109042453e503636363776ef217bb756f05468d7b403af379db699d994b6f414dd37074ffac555e41c3870ed43870e1c3eb43c2e9ff5c5eb8adf5030f54876ad8ec43f4e061e2f5c171a061f8870f81f5c59070e1c387f070e1c387ab850f282c143870e9ff5c5eb8b3accf9bd173fa6822161f54d9ce65c796424523fb4f2042dcddcdde4fa11f700125cca38f8f4244b2d092248533fa36e7789df558de3792262d58dab35baa39de27655fddf438d13336feada9d0,0x2767596afb6f4d7d890ba3d76df5fe9d65bdae372875f3acad8eca239f0b8efeab9ffb8713b54ee1b7afe57d7cb5f5f5f6d8eabfcb579ab5e89afab8e95cabf8f3417796af615121dbdcd0f8c42ebd457d57b289ecd5f84318e70e1c3f01c382485048bc054c75f3d7d7d7d5afcfcb557c224c75f09afafc75f56bfbdc75f5f5f5f17afaebf1b5afd9e5abc81b7d92bc6d6bad3f3e7d99a521417a03a074ef77f9036fa81828bd78dad7ecf2d5e4fdfc6d6bf6796a66694fc17a0224214ebebf206df413ff4ebaf3a06df503041d3bddfe4ffde74a7fd9bb33ed55e9ffbb3e74a06df503046107d3c9ffa23bf9217bdeb57d7bc56be2ecd679bb439fbbdc61b7,0x4549fb2565abef59a8f3acb551e75ecb2a1c6d515c7c72daa45d60e8eca2af991116ad4ad55b5293e5173ce2d7b9afdfceabebed5ad6c16bebf1af65950cda2b8f8e5b55ad5f6aa7e8aaf534850fa6fdf173ce2d56fad0fb6aad5ecb2fa7971d354397c758f8e5b5555668eb0850e8f7af534bdad7eaa875befcc6bfafb5515c7c78be78af0dad97d2ec76885ab56ad552ad2ad2dd84b6cb659fc9f0da2e3e3c519c78a4618618a6f6f719e56ab2cb2cb2cb2cb5fc1e4d7d81785b01fa17a0c6386e98c3b7b9efaff5c6e50ebe1724364ab22b76515aff3c57d5af44d794d5afef4ab6bf26ad7d7cbd9456bfcf15f56bd135f5e0afab5fdecabebebebfb336f,0x22ae0b074da3468d1a26ca6c8dc50c68d27be9bf8326f3835a3468d13a53a41c28664f8753d4e968357d88d569b5eaf42eecd9c6f3cc2eeddbb7782789e2789e2789e36363637764e4e4f77ac2f76eddba6bb35d9aecd77764e4e4ce9416871861865bd1f10fafafa99b99b205436e305f5390fad3913799cc76cbe1aecf3350e7e3371a13379611f88679c8c9bb76edd93939393dcdcf3766bb35d9bcc766bb9393939393df82789e2789fb8d8d8def5f5f3a8e1b1dafafafafdf8b3bbbdddeeef777bf88e53ca9bbaa2ad2ad99e2f52ebb76eddfda9bb35d9aecd765d88378d5eb06535c6e79e753439f9bb8c36e2aa15df04ff8a7f44ef9eb3a1eba08b5,0x1439e79a142a0a24d151a1e06b71c5fe56687355af4d439f9a25f3d1b83355ce21c3870e1f4ce111fc7f1fc7fc11a38feacf81d52bcf343ad98268a8d6b008fe035b4ce9fd5af4d9f4cfe66d17e08f833c6b214285091d5e79a1e1550c250c8d151a47f216b4fc15e7982b403b5368b8cc2e47a9f0579e66a1cfcdaa6c24d19299a56943f87f3782347333d9ede085405472bdfcd05fc79a0bb920ed9e6ed0f0ee6f473b4faa9dea28e1470a3851dfb4f3a8d1a344e94e91d8fbd25b93fda9bb35d9aecd77262854f553febd450a142850a142850a142850a142850a1429eb225967142969ce2bf6a6ecd766bb35dcffa6f31d9b3ca1dcaef6ee28676349efa6f,0x14fd17e8e71f2d55e6f473ab13feb82c9d75ea94d3e5ce7b0d743961616bc7ca0f65dec3e9fc0b49ffa7bb76ee8e1e1f1628540543e53c6e1ec83d7d7d6fd131f1fcb5579b45fafafae1025535ee129be3f965965356f468d1a32b350d4350d4350d4350d4350d4350d4350d4350d45fbc0f03bf6d6468d1a3aa579e6adf6b055e79ab0f81ac87468d1a34637ca0b6454f19749dc90a1426a134a6b0d60e24eb3a717e517d6c267d33f96a8d1abccb5596877291766bb34b438ca3f690fb8d289f4cfe5f689e99c651a377cd9ae0c1e4888a8b5da19227bd0e1f82346850a135f922b373cf3bf77eefddfbf3c603870e1c3870e1efd9cfc50e35585e1dfda2b,0x1ebdfcb56efb9eedd916d887f7c73e36a0a784a85c218d7603cf831b350496536ad8d0fcf050304818240ccea3f96cc7833d0fd252a8fc4bec7b24390c3f4e061e2f5c59da819352ed2ed2fa60424234f6fedef0671fb9e2c5490ff09922897ecc78321c86957b7f6fd7d7d6d43a0e83aa1fa4f13ec1d8ef564390d1d47fd717ae2875c0744de341e383143ae03bed13598e2ee247923a8ffcaf3f0741d075c075e78146bccf6f833f83870eb80ea542cc9d8d87d95aafbcf83ecd67153fe255b9e6fe6b16da80ebc9137c18dbb01eae368d810c329cabff38874ef77875570bef504ea7fec7af17adff2d5e517eb615a94fdfd9807210441aab4ead702afbef,0x3a71e5f2335df33753eb])) (by decide +kernel)) (f7 n34d7_1 (G 1657 n34g (Y n34j 991 2048 [0x2bf04081253f9fc753c445ee35fbaff272cc8c526b333bad11135e46a2222e9bc6f9bfee7ae4e57ba6f79f14f69ffe8888d656ba5710eb99998dd75755f8e77cb059cfbc8ad74ad3c07ac350ddccc3f9ededef33979414bcb98979795520072f264bd8764a8982051328a3e2d6cadccae43d1199ff44f3ed6cb2c3c1e0b3b97f8c5ef32785020408139ea72bf528005d6a00000005eaf02049491ff7ee65af7fddf331cb9be382f2f2f2e89740b2fa9da71800000006265e216392f2f2e89744a093bf7e80357ff373278a75e0408102450408102eaf35f52800000000000576f427f8f52a54a91f1e2200316935a70f6396a09bcccb10a31c779795a1111117,0x1e5e54dcd1ffabde7b3deef776b7612fd7ebf84a79ddee820fb3b3b3144bcb71a8b7f7ec25fc200941d77b5be3a2bf5734371ebee8caf4ae2b4ada5d6ad5dd774b500bdf4f915e95c5600000bbaededed30e110e169f2aed2b8ae10d1bb5e26d9fcff13de67f3ff3d3e53d9ecbb4b656e9e82047f3b3f9fc5cea7f3f9fc5d4f170b9f77be9deeee170ba9e2ea7e9d86e0811fcecfe7f173a9fcfe7f174505d147d856d27d3bd1170ba9e2ea7c184b097e94fd295c50fe94ff148a25bdef7bdeecf4a9e2220741d5c7666567e94aebb79d5d5d7a8a4517c517defad280002d42d980ec256ba57d1fcffd14ff67f3f8b85cea2e5efb7d80069d82e9d3aaafd7ebf,0xb0f6b6b6a1f3b2f60fe7cb5ad69fe217345d135a6f075fafd7ebf5fafdf36c2d7b1376634bd74db43d7cb72fc121496c52ffb9ea0d537eb4bae9eaa5b5986dd765d5ef5c7760040babb3ed6007575ea6a291486a54a9506c2b86a15c88459656e6c7c4daeb1aeffdede54dfaeba22221596def707eaf7bde5af37af6a1b94abbfe9491ea9bf5a5d74f550d0dcb9737bdff635110097957479e975eebd8fb5a28ab765b972e6f78fddc6868b3ff5a20ad74ad9faf75eb3dd5aeb137efd06a0d41a835ccb44442557312aeb994a5d7baf63e5b972e6f78a2f6edadfb8888040812585c2c76d60509d367ccc6ed7ad1111b7d3af355f3eb5b9535225670ba2b9ea5,0x296cec97ac53fddd233333333d98adbe67f3f847cce3b7b7b7b6d61cf30dbafeb765dad15b7140e76afd6522b5ad228cc39e61b584bf863000e363c925e3a0feef3d7f2f6f691983c44458cccccccc107d9d9d95e5ee54f0ff9dd9ea278054a9cb00ececec82fbdb4fcc4de0ebfd3c1e26b57e1b30f95e7f6cececd8d8ab06e70deae53d56eb0dabf84692a705ad0b30381d3d2c2def77ab766672cf5ef7ff1de5272cccc4bcaac47ff98ffff3e6c6c63e3fa9acc49a1e91bffa587cf9f27f3f8ba23f9fcfe2e89afb378b8de2e1753c5c7f16d6d6d4256ba0e0735a166993c441bc74deea6f751d7588741c0e0703bcec959f8395b5ad6b5b6f07b7af37af07,0x9fc23e6026b5ad6b797979797cecbdec9f838f3e26d9abf41d7e03ecec9fe26b0ca6d9e094ecd4d79217be7cf9f20ff41c6f01f67641077dc91b07d9b3adacc25fc201e765ef64fc1dcca626d9ececeb07d62ee40ea9fe21744ea2e89a0000f9b87cec8e83f9f3143f9fd5a8a0b85da60f09fcfe2e174505c2ea78383ee480003fe4c292f3de7bcaec522b4891e3d1eebc333389ad2144419999999b5ad075d1e7b3cfe7f67ed6d6d6d45f7ec7eb3d7bdef7bdefc81dd137f1dd72335fe56c81cae0c896657b33962214447180797b7bb1fcfeab75adb375f26e32c55f8f52a54a9136cdd7ca389bac9de083fcad9d9d0bd6b471c78e971c78f225a7c8ad207,0x9096f1eaee38d86d6b5ad8e38e32bb1072b4a4678f47b34d3278888888888886f2e5ddeef77bbddc58a8a8a6b5ad9ac746f75254dd56ec5d5d78f75d4841eeb758e38dad6bababababae91baba8291999c20ba8200eaeaeaeb18296b0f8f5e94444691c72ede16698fe7ffb2e1aa669a698ad57fe4a6ef77bbddeec2a796a96423d8c344a788afff2f71e8f44f6d683a3ff3b43f3e77b79d7ea51bc07d9d9d9d9d9e5e5e5ff3b43f3e6f7e5e5d69758bb92555ad6def7f29794fc1dcca5d75eebd569d45c2ed34b0ecececa5e5e584aec5295a5247fdfb111111111163f9ff3f6d2f5ae53b328f754814bfb6b5aeaeab564768686c36b5a096a4888888884a7f,0xef6f79f3e4ccde0eb253d94e5cb96b5addedededef3e7cc1bc1d64a7b290e148cfcf9f3e6f7bdfcf9c3783ac94f059593bddeeffff3d07bcf9f3e6f7bdfcf9da9bc1d64a7e8baf45d15206b5adbdef7e5cbc914ef4f95ad6b59ad6b5ad6b5ad4343eb6a6e54284aa0815acd6ffbefbed2f7ff9f2fbea9bf583eba7aa0efbefb0d613a4686a1fbcbd51b3d77b7bd9bdef74a7e97ba4265129e17d4a67c4b7bf9f3e797979797ffcf9f3af712eb4a1663850b8888888d7f41654f67b3d5e5ea5e7cf9f3e77b7b7b6a360eb27703a7ddee90ac0000002f7bde7bac1654f67b3d5e5ea5dd08fb7b7b7b7bdbdbd3dac16571dbdbc58a8a8a8a8a8a8abdef72bb1ae2b,0x41023f9d9fcfe6f171bc5c2e3f1b1b173a9fcfe7f171bece7c2157bdfc8243f9a5efff3e626d3f313783aff4f076cf59cf7dd83cf9f27f3f8ba23f9fcfe2e6b4de2e378b85d4f171fc5b5b5b4c2f3e7cbd4de0eb253d95b3b313bddeef6b5addede])) (by decide +kernel)))
  have e7:361 = n34d7.length:=by decide +kernel
  have f8:=S n34cfg (nx:=n34x7) q7 e7 rfl
  have q8:L n34T 8 n34d8:=(A (f8 n34d8_0 (GX 1657 n34m (Y n34a 991 2048 [0x17d8c6e0ecd5c4bf1ec964ec833cf1f8f5b00d3a0f023fd3c9c4f0228a28a221eb4bb4bb4bea6acf8d2acf912add60366458a3f6150f9507ec3fc595d87efafafaeac58b140fbbc19b49162c59cf82fc5f0378be07a2be092f2c8155b36b02f2bb9786d8556cb838f8e0e1bc8030d20b7540741a01c89d83dcdd9e2addfee11861864fe2194e657b9e660fc981450ac6e69b279fa6686bffaf99efbfbf8ad1ee2fc338f6e3030d8fc53a4c12d15cf3307f302bd3d63735cd7ff7b794c9a4f3e033a03f3bfc0f0df850ae32727eea73c7f2a33c1679f2a757909ea89ce8e15716d609d6d86c4ab65e9682db0b44f179b1fca94240bfbeff25eb669fc7f62821d,0x1578f8eafcd6ae6efca329cdc04d2b0dd06b3999941e41e41ff017af6543c79f3fcf83fcf10f97b07632942f90c3439e79b5034559820ae8780e21ae0f760a190363b11862b029026655a3f8fe3f8fc10cf8ade999ecd84299e857d2a8ffaf77c025f79652cb2897bbf3ce543c212918618629e32b997cdb38f8fbfb79224d29e1497f9996b9a5209e5dd2e46f3d977aa1780f815aaf17bf9ad0f9241dfa567dbde0c1880923792f65941574794a6efebebf79e3d857de8e0ecdb3e64947b2553b20cf3c7e3d0bb2c0850c7f81a1622f017b2cbc65d1550eb515f796af38544fbebfbe64976646a2f73cf1f0b0b9d948b4f57f6b1452793df22b76515f79e3d85,0x417d7eab158ac6456cd8fac7ebf5fae3d87efeacd31830d334cd3e497bf148c5f03e9a90e43fafd40ab15897f02ac3f7f9b1f6f5f6052e4b03fdebfc5ee4bce81f044fc4ff12c0840846dc6dc6e37059e72c40342328d1eefc87e529b5a3f87ab439e79a1560d09b72c02dba60451701c194714510dc67990ce46e30dba52526b4d72df0cf377903a40a637d80f0f93dc50056f26004a54e855815a19c03636373aa4a4c89227292b8aec46c21e862ef3a43bf1721ed59829315dfd693d6ef8a92cbfdd4b7a92f8229777e79ca1f80eb7a3c5e8d5e79abf35ab9a77292a70e01348fd377c118296595df9e72b0f0846186186186de59657e5979e97d2ca533d,0x14d6e0dc117937b4705ebd4d67fc6a2e49ae3babc5e7fc7b0b09f4ce84287b26165dc85e5a5307811653d6bc17bf30bb2aa42a8290bbf105af48ef4169b7d092d66b40ad02d1e84fedbedebec0b3906a9d86f2ffadb40b40dfdef5ea1cba7ec6cbeb44d7673ce7f65d971fdad4f8403c75191ba155e2f71888db5bd611c80b7b837043d4ded0006fbbdf60585df95c81ca69f0662080fc62e783a089f0c7896d46cbbd7b2f9f2cb2975d659787269fe824497bf9477c3f95975e90b68f5f6d6eddba0ab05f0309f32e2bad92f34f9b6699a681e1ecca5d9ff31d22a5b54b6132cb2cb54b5f7ce8fa2b2cbc3934ce8246073f7e899f81fcac5b01af414912bd2d,0xe2fcad616165672f75f1a1a05eed5a0ff683fbf4e83fdaeacff4173ebdf737678be9405e0fc71185bc5f7c6a95a367db0df62221afc2ec02405b1bfb217d97d08082ed0110018889227bd4474ed145cfe18291b7e7362b5a59b168e80eda95afdb58b82d5a2168170be31356c0ad63677b56ad5ab56ad5ab56816ad02d0175b6ad5ae1b568552b4005adbb56812f6d02f632d5a9b4fdefeb56ad5ab56ad5a6a9db6ed5a072d716ad5a20160ab5c49a04bd2b6d79e568d95756b7cd8b5c8c89cb56b89a8ca942d68ef9005a05a5ef815a7f83ec626eb58d9e1973f60f5ab40b431adb40b4029b6c2c4403900e1ca6a2e456f95e2f7b5c6fe78c14c86b233bbf1,0x8115cf307b2e17dae3f3ff03c0aa5ecb2a1439afb38ca53578b2dd811630e5b978e5965f558f71f1cb5ca86370dc5a69d350a19209e0b0f7cc9ef8bd6b42f6596595f524b2bf306867e32af165ae69d22e3354d8d845144fc97e302e6bec4c5a55fe20bf7bed7802c010be7f3f09f80b6ae3a4578cb85f6baa07c202f57a3317029cbd8e17b8f8e5bc37186de28b7cfeaa64555ea97b2cbe9e5d0d50e5e3d457d857d8c55c7521af73cc635a69daf22d3d5fcbb8d5d1eda4f27abfaf534bdad7a2aa1d6fbfb38bf796af61513efafefb125893a31efd1e1793a9e1806c3ed6bd457c0edf857de8e0f6152d1505a07a171503db09459fab0ff683fab0b85eedd,0x1db77b6bdec21cb8d97d689a3bd9cf32de1b8c36e366899156e01600d6969d2dde5b647e10b005f05d2cb2cb2c29006e0965976c1b0fb595aef5edadb3ad8047902d5a05ae21705a848c822965201eb5ef1d52ac5efe5ab7ab850e1c3870e1dac8f7c9d1f5b37d37aba3d52dbaa5ed7203e3cf3dc42f65615f7a380ef8060e46b313cd0c65c6c3bde1e47f57f5ecb681ad454b6d67fdbeaac3617a8a82d710b82d036c8b761c418ea5e2296506871ea2a5bc36d6ad553617a8aa55c5b02bcb2cb26d259b4d54c1e376e5116edc81b659416da3f3b28acb2cb2faaca89972f854b4544f13c1eb696596507812653c00f078117a2d00d87daf8f0a7c27e02d957f,0x9c10ae487fc2699a6fc62402e595debd96d716a5453a682406cc86af3cc0badae6cb94993920136476513beb1de58942c14b2cb1269debd2b6d262c59325e869db6995b2fbfdf21abc7c702eb6b9b6b94693920136d7ec5425426b8eeaeea97b5cf87b250406dbcebf98bbd7aefdbc5aced853a072b3189e680b971b264627727bca6bfc4ee4332da96503ee60da95a96d4bc3371d76f08eb6816807027bb6ad5a15037b40005cb2835b1d64ef5ecbc337a3cdc750bcf3e2d815cd03b9d68ee6d35c41b9bb7289dedc81b65940fb98277793bd7b2f0975d3b05c4f13f8b6965965aa09903b9d48ec053c313be100b006b63acb8e3541285e79f10b8aaa8064d,0x71cb5ca86370dc5a69d37c5b24133f0f7cc9e045145c40bd9650398bebd955294d5e2cb6207b6f8a626f7b7b16965079abc968ae3e381cf9e034e8228aaa3e3fc161e0f022f034397dc9d8e7ebd9681262da5f7a718a2d017ef7c5e4476b7f03d2f9b583f1451449898ffb7b7b76b9b0003cf3028fe781f001417bc2fbc6df077b680ac2d229104bd5713e748a28b6c91234c29634bdf2bd8396e59164591724d2c5ec0fabece60ced2b2d4c993269162c5a498b6bda65f2d5703fd37ce2dd0b002e77abe1585b5bb746cbaecd8ef20765b059592e8f72efa50b95b5bb15df983385eecf842dd1936ca129d73ee79cae84b415cb3670df6cb65b0e7d973ea42e,0x1cf321ef7a2620a1a87f509a97951d18034030d4274042454c8e536b2bcf3563006e07cf1823e2f9e60e3e780d3a023d51de1186806407e77fbdbdb8a6261bcc7207f2a33c103d81e3c39428509d423060c7f6f8d78244b2a396594e99578b5714516dade06b0c1c7c7070f3c0304142e8014f0c4ec03203f3be28a28bdededc5313266f4a979519e0b3cc02af3e661bf012f2a560b405768b262c98b709812f6589f6a4514568e2c58e57264c9936d72352af7c0960b713f5fa916459169935e94cf03eafb39833b4acb53264c993162c58b262daf6b80e5aae08a28b868c4af65950b943f5ecaa94a60b17e8a2880fc101c48b4defafd4b4b2cbed2fbd23dc7,0x16103fa9f6f6f6ed69607fbd7c5839e2f6701ceda590a8b0b00c195431ba5e48ebf21fdfdbf103e6c87cb6454585b5607a5f90050c6ee4b3c87f7e33207cd90f85b0b616cb791c0eabf54f3f24579e6afc6c913d3e9f631353f3e6c87e59153579e6ac62177b6ed0a62c5935ec686085b0b79e72fbde89ae6a1e5274e21013461d00c768406812f2a2122a64718216f17abcf356300ef03e78c35860e3e3838f9e034e816faa29e118ec0324d923b617e7990e3a7d3e983cf5f43c3f4ec763220179b1189a7ce2ab8af00219e6ae40db8dbf082cf305c74fa7d306e30dbd50787be3434679846269f02fec08642454c430f579e6ac621376cd4298b1692ba405b,0x137c6f9fe7a7d3db53e21785b91b22443ce90bdfba638dca19bc7cec82fdfdbf1d3236448a5e721eb4bb4bb4bea677e68d5fba69d8b6c2ccefd91ad0a5f4ef82eef6a0aa8b94bb7a07c1481bea7da98adb1d6db1a9d8ec7633b22c8b22c8d4bf1535a9b39ac2036ff6ffccc7c7c7c749c9922e93266d249df9b1b249967f2d913bf34c71b943379e74a42bf840b0bf7f79b201e99d288ed7c8d4f9955df8e41df238912449bcf3fc7cdaa88342eb9df3c3870f54de0f9b2df8ccd4c1531ba9a5a1a9f4f829f0a77be76f01e2cdf1b244f4fa7b6a7e0f4b39dd2c14bf254777e3e3d07f48a3bba4e4e80a142947fd99b803025f24bd11b688ed6fe07a5f2dac1f,0x3e77f81e61f7b63e2992161daf913640d7ce65b48cf3af468e6fbcd0a11ba9f601e017fd1d62d7284fbbdfe1cb08273ed8dca617f3a6d0a27ce807d9609ffafd46e7dfeff50dc9d378fd5ffe7daf8c1fc22bcf35676489b56bc80c4303ecb01ab8045871af0bddbbd56cb29e03a34413eeeddda034f9c1a669e4f4f2791f63f9dfe07987ded8f8a648de678c01cc7f17c59ad6489e9f4e4a09d53ec03c0d15f2923d052b98f928f6a5f532e669d8ec763958f98330101d0559833aea7db1912064f4f2791e657e63f53c735dfd3e244bdb19b8d3246d7199c81cabc59ad6489e9f4e791a966cb7e3335301a01ba9d5021a9f4f829f38f609090fd53da5cc8cf3,0x8264e2c500a8b14195142613e46d162c50494b8fddc2feffb839ed2ed2ed2fa994c3bc1ca900e46ff28b15271c5924dd76cdb62c50984cec58b1525bd497e2c58b3d922c58b3f522c58a88e15771fc0f4be5b583e3607f6dca649bfedec29c903b3602b03be783a7d3722c00a072a0efc40960440dbe0720ca1b9431b943e8295c3786d0b6bed4cafafd5feff7fa8794bdf02d87d7eaff7fbfd434d7a5f183f84578f9833c75603b12650cb00b2869a750b7c2df01da705e80107ed4f1cd77bb9fda70d28b152727d5b423799fd4f98d4103473036b9427ddeff0e584139f6c6e53246074dbda69c85b0b7420be489b56bc80c4303e07d413b8ee868d143ec7,0x1adf04d8fd36781618a7a0785edadb5292929285498a93a78df3130ff7fbfe4faa513130ff7fbfe4e75e1e7f88fbb7fa93ab88f37b9a22afcff7fbfe626262626260511f9009277fc9398397fe8f8c6d4a4a4a4ab69423468d1beb3075c2d6eae166cd0bcf730a8191b017824026c18bb5b882447903c1d76abe16e26212bcbf2f3e9f4fa7d7f8874e10c6902e768368368368328e06d05ec85b6ac2cb262c98b70f414ae16e26212bdbc3a7865f979f4fa7d4c5a74e10c68680e7292bf703ee0430be2b0ec3bd801bd46d11814c930bf6f61417daf400f3cd5f1f3c1b0ea812f8aa73c236080fa206c6c6c6c6c7ee61ff7fd84fbd8da369b02613214d81209,0x46b2a0f0f34fa92f2ab6a7a58d1de6b664dd73d4ae8d139f775cf58e940349b4a4a4a4a2c98b26a7b91ac42b1947d5c1cadfd477a9934d9e058b16adf04ceee08d03c39b6a52525250a931527d4d6468d1f52356ef9a5e61947ce08f6a525252563c5cac2e63e4991c59d313015d2ff50e9d00119164591e6d33130156a74d8da0da0da0da0ca381b44bf1cdc32e463c5a7fc3d052b98f922d38b4edb8139b6352762fa9d8ec672074d8ca4afdc0fb8a80e215b36cc4c4c637d021597553f823479376ead94be82948eeca85b0decc4c4c0150215da7ccc685472682ae00a2b916beb4d9d6d6cb8679226fec1d8ec7632e0b262c9a9e218d2b1947d4723ea3bd,0x339eecd1b931429abb367e14d2a373cf34a468ff7dcaa7a8a9c54e2a7153d3cba8d1a344e94e90e5b972dcfc6a6f603f9ee64fed3e9f2d53dcf51a34689d29d22714350198dd763e3cf22596772dcb154169e5cdaae7b268551da7cb14f727e4641cf336ea332c6dd142668ff3adfbd4f99c372fee4ac4f725c79439c8f1f1e70f2ca1c6191d47f1fd50787f1611a3aae79ea335dbb76e9bd80fe79af1fda7d3e5427b9e21a6fdc6999ebff13dc6e597793991428a79bfecce8440cfb7914c5b4f15abee74bae989c6c75030e9deefab2cace5ced5bac07d7162c58789147ef2628fd854798b179a62c5e558b162f31975d7e2fb9bc5f73d782d4b262c9a9eae,0x401dce3e361f6bed7bcf65e32abdc86fd306fc7382b0c06fb6b7e2541965537c7e86ea6ade8d186d3d9ecf41c023a628329fd96ef3ccd0fc075bd1e8c5fea155e79ab34e34ef3f853a14807201e7b40da06d03681bc11a3afce0f9b3d9ecf5595b830e47451066f7c1451a340822281a56a06d03687068c30c30c30dbbf8801e11ea7cc147a66e66eaf86ab4d1bcf3f953a3e86f073c01219e7212291fda79c1e1e5d76edd45f9e79fef9fdd3fb27e3fdaa19bf67bb76ec93fe5db663fdbb8c30d0b8cf8ade4a74b5bb75f4aa3febddfe100e403e4dd9074d486193fcf4baeddba569ef34efc922fc927fc999219e720e479e73e50c349e1e1e6ce6b56b56bb,0x3a2c8b22c8b9730431ae62f8e5dd4fa7c6f47f8f900b20173ddbb76ef0e1d5338d38de0e5959c9bb0f5324e8b939e4b2f87f2f77aad88f5779f8f1bb9a00e00f97bb76edd94ccf4babcf6514a7329e6fb73ddbbc48a5f2914003803cf681b40da00a0695a8d17c2020202020618a421f087c20369ef9ae1b00f973e62ccd0ccd8b4386ed94cf5c95bdb9ae598969fcda0051cda06d0e0d23be101010101010101010101011e6bccc03336f33503681bc4fe7816a6cba99854f07a433ce40db8db8db8dbad90c2468f9d80f5846d69b679e695fb2796fdf11d2ff7dcf03300718618197bb7779ecbc6577ee437f20de31e038029d3b8027e7e8e5ff4cb2833007,0x761f1c06c3e110e4adba85eae2322db29282f761689ca12a48bce0beeef7fcaeb7353e3121d8a88768d14451a3468a22848f3cbfcc2a8b99f28f2213f22595f3e8142211c6e7a92f8f814ea695c35bfc9462e8988cdc47a910b0f9eaa9f9deb462488cb3cf3aa873fd6f6fe7adb0bc4476c13adddeeef777bdb75554fcef5b17eaf57f8e09bf1d8cd45f0f7ef95e2f777bbbdfcf180dabf0e3b54ecba9fc5faa6630a6fc4d66b17e351631cd0af178bfb0b0958e49f30bf5fcbe2efbddc194d4c2ec507955215414fdcf22c2678920dbd5e6b61d09bda630b0427fcb5796f5f65fff53b518a894798ba22c1356c6c6fef7cb8f2c848a47f69e4085b9bb9bbe8b,0xc8f488f33cf1cea1cff9b8c37004a7ce19a0bf8f341772543df796af615139ae6890e23231223ccf3c73a873fb65c1f553cf4465b27b99a0bf35c79a0bb923bef88e2fde5abd857de8fcd1c905bfde27742c7b89321264246424a4c89462ec571b1594a2a5c31274218d57bd9dcbdb510a2217a4a4a4a4db315722ad018bfa5f21d8595379d8d8013bcd5e457cbf36aba5fca6f78772bf23c23fc218b916d94956d280b6a0b44cde666b61d0b6fd72b32c589da3825b1b04241090b29f09a9d134e2b5137754f7377f2d5e6489c44dad9a7f59666bcac2fc7e2dc461362e16f4497d381d4da9b5d505b7256abcd77a16e716d11dafc305381e918297a4d89643,0x65c02f3a41d52e1885fc3b4c3e4d3b10bd25252526a8dc1a4332051b8979462f6cd04ea5febf9a77fa48911e62f1c60cb2db71a08ab8f3bd442b88d057b5252644a85064390e43088440a7d3ec8437ddef1cc1e57fdaaa0d174a3cc5e38b04d5b71a0f37e3c218b909148fed3ea78bdcad5959c961ea97a97e212ddd4fa7d3ddeeec0be2f7f2d5bcde8ed6dabf1ac75f7762ffbef7ce04dcef16a431c848bb76da518ba2674518f8f8f8f2cb2ca6a7e89bb9f35dd4fa7cde4ae7795f95f35f671fc5f853578bc5fc458c396e5e3c485f557064c244799e78e750e7fc50c6e1bb8e407411f197fcd7d8e53f3a5a3c934cc04ee110b5f68a1fae778e24c0ebf9a,0x41888fe331c433ce40db8db8db8dbf553ea83c3df1a1a33cc16c8311e0f10d250a4a148a5097d8ec4eca4272139a5f527213a7698809a93a2ea73d4f2424a4a4a4db6760213a47aa47abbea7da77429292fb647afaebd4bb4bf87b81e072e079fcda97d275791d2af0fd34d2f46474d9d63b548e39b8c36e0d4d0a03bf1dd243b063b166cee46c9705dff1f1c2fe3899eded28f3e2a3455c74abcd05a4523d4ac6c770d0d753f9af2bc5dcb72c8b22c8b9751dcbdf1fa7e8af837e7b52bf5370b162dfa96283b9a3132e3900b48a4799fcee7f775088d03769b42479e6c4a0ad08844fa7d3ec8e8a1dd57114f5762126424f907e9293245b9875f8aec762fd7,0x25b5f747b3d9ec54f11d27bdc4847cb6ea9495bf2bebc64ec7bc1edfbabababa7e4dced8ca3c596b9af7f61b0bdb2ebcb2fc27f28b262c9b6f09b16ee075262c5931095bbe0ed17a2feefbbee4d115328ebd8d0d71cbbb6faa9fe3b7b3bc5455548243196c50ae2bcd49a4d81679d012fb14b374bd5c9bc55cf2fddfbbf77eefdf60aa3fe9a6c1c3870e1e5b1428528f11114777716a059e7c8b88bcfe71abc4b3b54e7aba7438e76d1ed7dadf0e1df77468d1cd5ab5c3f2726f8a14291110d38ffedef8f82cf3e3fcbdc5e7f3802f1c8b0df8ee97c7f831fe3e88766bb35d9aecdf3cd81a0f4ba9f0de1bc379e7f1f1aca9ea9148f553e3f87e4ddbb77b7ad9,0x5df9e6ff4fcfa1e1f4c02fb7b63ede67bf429438c30c306c98c1f99a8505828db80a551fcd95fccb2ca2800a1337afededbcb2cad6f7363f1560b8cbeb430d8fd332a9f38233b53e67328d1a39e6fa1e1f93028a158dcd1f4f1819efcb8f2879ebb35d9aecd766a551fc7f1f87965d6b36923a67eedfdad325064a9e0b17266bcafdbe1539fec26cf442adbf498c0a158dceb8f7152025b98cea6e767e8a043ec4d9e8b9e61e3d263028563e3cf71eed320121bea06df5036fbc05fccee02d939de2cef3c1cb2b25d119326eddbafee0edf553fc331d1e8a9315262b8931bdf03f20f67bbababa397b5e76c0f67bbababae11153844643a23cd5fcd11cfc05a0,0xc0f4c7e8a692379940d44002c0174248910d7ddda08d7ed3ae39b56809721f81c91491f91367300f3560373c7fcf2fea080dca83a3953c0d8de97e73e73f0316017a5e97f6c8405720b262c98b709884afa6fc53a7d3e9a14c58b26212bb5c1de81a98fd14506110750af6a0a26d70172d025f412bb6dc8d53adbc5b0e83a77bbc3a9224431a4aa3f8fe2c5e271f8e090ad9e52f4bea0ed37ddee6aa25ce97ae7ca4704a9e06e0c777e6fc7f6d47db7e3b24a59d89a8777599e6c7e2e3e3386193028a158fa5da8db9d595989a8b338aa7d2498a6a54808dcc6777e4bf450218d9979363f14b2cbc3f2605142b1b9e25f1ff63f838c30de2b7bf98b7d4f44ce8,0xaccefc944153f262b92cfeedf33545af4f6ad69dc6d2fa173d9a2e6626715d3ce673b3234ccefc98a35cb51aea899f6e34cc5d47d431b9f20d5f912e1e48590d414fdfafef97bfa760b9becaa77882a347d6807ec2bec60a64609667f325b529b5ab6683ac943bd33f94ff3d9ee86092c4ec569ecf6b86d6dbca5042454f1bb48bb936b37a7d3e21fc6d7c0178aa82a7e759ab3193d17115e65aacb43b948bb35d9a5a1ea83c056ede858c5a14285c99fcd3113cff366b831592222a2d7686489ef7170b616fb07747efaf73319fcd3093cfab3439aad7a6a1cfcd298ea36742c734624de221ccc61cd2fd3cf9082d23b53f659bb4dca4ff831bfb70bdfc17e,0x7acae33d47c5e3e3bfe5a93b79e5feb9afb5e76ff7bdd97bdabcf30e9148abcf3561df9245c40fc11a3461c0328f847e6b6679e69730112e62225f6017cf98e98ef72fd12e61219e35e2eb0a344105f017468f016c32ea14176e84f7f7f2de705fd51f88787d57a82407c305ecbfbfbf5951faa0ba1af8a9e2fefefcef67333bb6a3f551a34411d8eef3c5a49d67268c9dea3e220bc28e778f285fe67565662d22ccfede7599e8ca44939389a9262b860e622a3fcd86c38d45a6f50d0af17e8c6860e761c7930c162d8d61fec214285c99efccd4f3eff102f0b7c182df1a8b23fee8578bf5a01f930c162d8d6230a183dcfbddfae6bf9fe79f1b78bf7dbce1e7,0x3c0dc18eefcdceeda8fd5468d149a3468d1a3e598b48b33c9dd09ddea3c2fbf1626039fa86dcec5a4961382f2cceee84fa46bbceb339d7f8870e30c1b108ed89972c4e2da7b7f7bf7a3468e3e3ef2259779399142b7d875f9b9d99f7133a5236fc30de788553a5054fc98a97a9fd39e7e563d67d33f99b383fcd54dd7f9e9b1da182706b6544f21afb575c0966063e53b79f3073cebc5d42eaf21afb36d74ce1faca0ac3631a7f9e98189c6d1b46de7d99a97d98dea2fb4e6a23f92e46baa7c14b9cec930df8ce53e586a1d73560a7b5c5a291861869933daa3d1c4f7da74cc43a7e0b2b3c1a9d3bc47d1a6721f937e30b29915a86e61ef059e6aed716a6d17,0x822a787e90a4efacd2345973a3a96d55820f8bcc387186186186186fe080cee0f4c03e64a6e72ad34d8387e1f96c2021bebf9d15465bfd86aa19e60a8716861861bb2a85f6b19e3dc1f33a1cbdd468d1cf3d867760171d1e4c71d8ebfd86a36e1c3d0e21c38083e35d154e4745be43c0420433d0537480487842b1eed0f847299ecf67a1c381f014cf643de5a9a15b05f0160a6e900b17eb4a8db9b95121f7d829ba402c5d13c5ea82f55ac38643d2f0bae1617d790e3325b23a8fe8d1a26ec392c01c0eb3dca3897cf67b3d90f4bd11d521ef6d5851a2082f80ba34780b80e072ea14176e8ce30c5682fea8f333d9eca3f4ffb7bcf7943833b822ee158a9,0x1ddf3ad6fd77a67b437a3468e6b743c6f273228514d1c4e6f887f8fd194e6eeeafddab8579e61e2e22d2fbd3ebf77eefddfbec15486ec0aedf0e1c3e80fd34d83870e1c3f6070ef4f41c3e75cd0ecbe070137c9d7f6870ef9a35b57132af3cd5bed4f91f846de1f2483a46990e1fa3582f8234758f8fbed43bedee3064cbd3d14d737765f0e01348f3d2e42930299b33ced25acdb7eff4e8d8848c6fedea90b1f1ed5ae13b79e5feb9afb5e3e026be5d6af798cd99e76a24bf3c5876b506d5ec3870e1c387ddf34858f8f6ad70f9f531f08847d9115c5852d444009ae51032d2b83877c06a3daa0032a7cfa1fc1ead025f1faf3a67cf04122fa7a87bcb814554,0x199e795dc2930a3468e69ff2d5efe89edfc4b1aef746d38ffebe35f1f9bdb42b6cab69c1ab98ac577331da030b44c151a20a2c21d3a46c042ea5f6637b3055c6c9745d12f97b5986df305ce21c387d0e768dce79ae46dc6de6c0bdc61b7d87c1b9b8e0be849c18d95dc722c007330452663024e0a8d10515d0eeefc5644b6a36974d112cfb26fdfdfdfdf8a9c18da8b2189f15c173b9d87c1b9b90911382177b3a5ae22e78fcb09e2ba1d297ddf6b7e4e4df1428551a345928d1a39a7f835c7e8dae67c0421f2d81fbc3e05028243fafd40ab1589b1c72b33ba12316ad6f57dfe8e6ad5ae1f6f5f65fe2e5ecedee8d271ffdbdf1fe67c0435bfcc7c971bf3846,0x17c0520294c99f6f629ae777f148330078483430701c0ed46b7ccfe1cca8442b82cad230ac0c0096f760f76f31f3cbfcad46baa54f1c7c35de7df4c5436df0454c805a36f47154037aed01c62f81fda03c0a62602f6f6f6059d73b5f402a14df1d05f0297f03f9881fdbcc7ebf5aab15897fe3e300f6fcfd829b9b1ff207e3108503fb6e5bd7d97f94ecd807d1d47e17dadfe1adb61c38db9d9e82deb0dfc8378c5f03e360df029933ededb8b03bbf8a46ab0d56ef730b9c61a7d87c1b9b8e0be948da367ff547aa0f0f9c1f0d989d374ef5fec9357b8a7de852bde4c2e282cf3cf38a1746102f817cef42ea95f95e7c05681cb489e4da2396c6c0d6f99e75ce3,0x177029f4f23f1468d1a3468fabdfe41cab40ff893b9cad9a783aa9e1dab5dafafd562b1588c26bc9fba39ab56ad5ab4b1fafd7eb8df8ca8ee8c89d56a6ca9a98cef16f77726d66f4fa7e3a53068e556feddd94c43e76f7f9cd99d5742e31f319d9725b0fa7d3f1d57012f861cf73dfc92ccefbbac1f8b8f8df0fe48a1429c903a97c7e8400b03f8c18f890240571dc4513fc2b81626600f03db80e0bc0f03d2f96d60fc40bdf1c8a28a203fb6e53131ff6f6f6ead4b03e54c241d673a7f8037e3b70facc600f03db8370bd3cfdd60ff905ef87f07bb798f9e5feb9d7f316d90fc63063e2409184fed21e870059b20bb7051b715013f803605bd61bf906f18be0,0x2f7574746f1bf9ebe8a3d54c2e00e01b9b1b4a1b1b1b1b92cdb599456f2d644f2bad14a73297f7db29595ca5f299b5800e00eb28d19c1701c0f259b7259d52999ecf6d9ac599059828b41fdf6ca6af9f305abfbb5e14cdac2a78c7cc6765c91ddb51faa3b023b1d8d09c8ce8777e6eb33d6142251f10e77db7e4e54050ac74326ef090cf3910948f0a44167982e00d3468d1a3468d1cdc9785c25229494949ff24bd2d05e34c2febf558ac5632c5e6c7f6eddd785f58fd7ebf5c6f903befe03f2be05bd8f8a6f7e54daf86d605f2aa15cedf397ba664b6a4476fe6ecf1560aa8c2b5870783f8b63e298638fc85bdfcaa3b552142855d4f53cfb5219e7212291,0x1ab1a1cd1b7379c3dbfb7f6feddcb72f1fadd6e18e7199e3bf92aa346bf96aaf8584e7fab89])) (by decide +kernel)) (A (f8 n34d8_1 (GX 1657 n34m (Y n34a 991 2048 [0x1aadfcdb3e666e2a653e7afbc54d0e6879948f3243f78dbccdcce66f54ddc86e10a9fe489378de5c4da55468d18dc946b5f83f9f7c6a9d3786b5b8e921fbc6be899e716d93780d9f8ec1b42f468d1a29af077d8c4d9bccab336b7996429b40da06969a87cf5f6aaca09a3681b40da06d036489b137ce981de06bf3357df3f9bef7d4d47377377377353fd4fcfa8fec49872a7a6f950950950911e362700a893a6f32533502143cb579f3fab6a7ccabc4c3a3e1bc3786f0d194738c314c8516ff6ff332299ecf404efaad1f9df15a5c7942c6dc6dc6485e1bc3786f0ddc61b7a12a12a123a4e5b976eb75bb701b7fb7fc656ab9fce184746ee6ef244f3696fe2e,0xa37de5eeddbb75f4fd61a39bc92012105a452228b7f9109595ab2b392516a5ea5ea5e5adcb572d5ccf1ed32f1f527bae5aa5f1cf83f83f05bc5b8a6f26e608668d7b7a1df9e6fcfe7f6f1b5300beded8fb7d0a402c805ace1bc3786f0db6570d0cf1c99f47cad34b089ac2c25eb629b9d0ccd8b4184d05001ac34343da635d6e1a312402c805a4522eea7d3e9e6cc8e5fb4fa9ee6ee6ee6ef2449da7d3aa3468d1201753c7cc6765c97507d379d8da9cf73db95a76abbe810a1170dfde26efcde47142489fd7f86137468d1a2402d17eb74bf4bf9a1ed3edcad6dea3d577d02143cd03753c7b07a18f9f3d473aff5bc1fc1e671fb1fbdfefe67609da267d81e3,0xf3006ad1a3473cce439fbedebeeed554cc0bbcf94cd9eefb1fc0bc0f5a44fbf0bd4e7de6154c197c70bc29d5987cd9e6fa1cfdf6f5f777c359459835f3e5385fd8fe0513989179ee985b00de6712ee6cf37d0f0fb7afbbbe7fb0605c53d38f2f919ae9b570b8eb1ed3ef2fb2ebb76eddccecc05a80b5013a6d179ee9be300190ebcaee86b08e8d1ab8da368d9f9dcb54b6f660accaedccf8d92e170183cb397578f8e56c58584fb2f857235a0f67e0dce4cd7a7a6b743cc1ad4f8cf0bf0b3382c7c7b569cf4f0b09f177bcc0cfc9e6cf37d0f0fe698fe6bcd6d6e879835f0d6fcbb6a773ee95b2cb2cb2cb29652eafd3965db5f2e419b4f2cb2e6a42c9462e47,0xd1a3a7cc241d6039e3ea3ed975d6603cccd2dbebcf363fc05ecea5976de63e7dd7e77ca9e31831f1204b9b00ca965a686ccbb66c9679658c5f03fb705057041533797dbd8697702dfbd096567182eddbb53e67326c7e705ef84b2edb7299bbfeded9204bddf9dfa142410bdd92c1947363f382f7c25b503fb6e5bd7d97f025efc5f2a78e3e25cd8a965a686cbbf3cebcf2cb18be03b6eba6264bededed2ea789ae35f25109a0b2ebbdec6d1b70706b5f86d6564bbd47c0a7bbdee48d8df649ab931429eb2f61660a2cf77477afa47fbea09e309caf82b09bc07c574ea8982a34414f75cb54b6f660ab8d9cdd72d52cda12a3468d1a29af5a45e540d6fd4f2fad,0x1c9ef7246c6e4f1429e852b15272609a7d3604b60f215b0790b162d523f7384dde130e826d8213e42ab2ad8da361fbb13048241237162c5a709162bfd927162c57de85451fbb85c8b162bd62e88b15fac26e9b8121e10829644a85a9091d1a346850a142b2b393a717c0dce07150e72e6862cafa1e15050e3971a194b243c70e47c6e87b7a1dd0d096029ba44b2f0691d1a3468d1db45c7ccdcf1e29afcbc2f9b36b166e6f8df1bb9b42580a6e9ba594066eb562c019357b1fc0bc0f7944f996d171f3373c78a09f9785f366d60ac9515f477cdaa7cda1718fd8f88c35a9f1afeae549b2374f1dbd0efcf3367f4fd87ea7b6fa648df6f6c66ea4a66ac79628d1,0xfb1d57bfde929292929338978e89d83b1d8ec78a4a4a4a4a4a48787f5d5028bc55b631828e680a3aa508a736d52527cc962cd3e49f79ed8c2cfe8e4937d7d6d516509ebebeb6b1687fc62f0d6c2e1672f6170e4945dd733c7149d07bc39b57a7a6b2761097f64c4d4c97e26a17719f861e971c6fe082f80bc928b19c9bde4f363e3c8603166057a7ac6e4e861714b2ee33d0b82de2dc53793654daf86d605deedb298c397ba666b4d99e61f8aec45418beee43e09b0243196de9eb8af3526c8d91d0c5f37493602585f434029ba6e4285abc99378b162dc4c349839cab9b1f1dfd1e2cc0af4f58dc9a74ee23f983fa7da7465553985b5bb77bdba4db11d80f0f,0x1307200e00e0ff89503681bc5763b136ead4f5a970c799a9945373a199b16855db36542aa2ede9be37c6bfa9d8e8f79bb716369148ff7fddd46e50491f71e525fdb2e71b9eec4c49e35a1095ace6b65b0ef2d472c39c3aceae7d33f99eec4b49ce5746885ac2164abc9d393e67b6950b616c2d8cbc1d4cbc7a419aeaba344e0b6a0b7d97478477702ff989d168e7433a315a85828002d8726eddbb77d93bd0971616b2e17f72214dceb9375cdc2ba8dbedadd8d893c7c46b76edda9d12016406eeddbb76ebd535e1b5959cbdd945373a199b15a9a0a0035872f75611a391a3636363636363637258b1989293e513ca9bebeb49498b43f6b1687f17ae2a4a4a4e3,0x65b24b1235e21ea2a71538a9c54f4f2ed763e3cf225967ec83e92d9754dd9aecd766bb93142a7ec35766cfaef09e2789fa275d12bd24f88a152d10555738ca849eaa5aa4b14aabaaf65950a183c9d8bd97b28ae3e396d579f3274d428747be3d7bc7b28ae7fc7a5020c6394498e5965f49e4d1e2b555b6433ce44f76eddba05e3fa3878787c5373cf3362bb61340ec0d5dd5cedd858468f3417d5010eceff8bfb0afb18e275712f876c7c791c03b6ee30db94eda3f9811f471c15e79ab77c4d19468d1ac2c2c0c19bf9e9e86e35cdf2c73c026f1c49ba1acad3469095a1e0ddc61b77d66f7f5777b8c294757b95e3e395bead8c3d3d68f5cdf62f01378e24daa,0x1d1a78fbd7d7df129f7bd7d9ba8fc7f8ba3af448e2e29e3c4fd56ecd291492fafd6aad3cb8c36cac679e7e5abd857d8c713ab89caa6b20c2bebebf62db5af3d79227a7291092ec84092d970c07b55a727c9f2091f1248649009d89fc8946df5dad7a6d9e653f3a34f1af92fafbaa9a09ef7d7faf9a28ae3fc5d1d7c6bf16dad79ebe6fb180f6bd8e9ca4224bebf596cb97de9be149069d3ecfafd7ea7b9576b5d17f9d1a78fbd7d7dd54ce429cd1499e9c635268ebd1d39485497d7eb5569e5c61a94fdf2052521d2ac0b4aab4f2f218724fd17f96af61513ef5f667a4bb0ac6234a75f5fb34cbe002b82eff9e6ed0f0ee85fda9e888bbffb28e18b9f73f1e2f,0xb57b0b09e339538b1cd1dbf1b5afd39473fb2442767d73cef2d5e4ffb7bf8dad7d13620f64874ecfaac0c4ecf3e7d99a53ff4e74f02971e5da36e36e36e36fcda7bb76eddbbb9be37d53f39df3fdbf8c539260e6be4d734d19aa7edfdbfb7f6eb2b3bf9aefcc99e261b9a71a71bc707a19cf8713799ee7bc055e2cadf6e3030d8fd33e9c61ce5547d37f6c223216f23d8ebec4f650a1e98cb9ece2fde4b7c67b31abd8584fa67453d43bcff502f0b6d43b68ead10bfe97f88e2fde5abd8584f19c09cf734727f36f0e1f1d48a4eca1aa20f607e038702429d47531cf8dabf349fb364f09ce9febf596cb8603daf83d2a7c6956ecdd9f5fafd789b58fe98929f9,0x461c8d6eef6699632307355172889dd15650ec0ef79227f7cb83ea9876f650cc2651571235bbbd28964008dc18eefce0764724c2ec7605ebf2bf680bbfdf6d29f57a512c81861862b070e1c541e44a37636b02f5eeab7ccd507f1e8a8019b3cc6773e7648af92028622539f9a0baee3af4e64e7bcb57a7185959c7c79a393fa3dab364b716f32d9e23a16ce6f2b96d7ec4b8ea42a7650a1428639fd88afbc96d569cabcb57b0b0996597425c7b566c96e2de65b3c4749659795e59652dec4b8ea4227650a14328a2107b115f792daad20f45145145135038e16132cb2e8a82939d3d28e3fe42d3b1213b36719dce417cf8ff7b1cf2c1773dfb25c1ebebf79,0x3d8740650ef84327ac6ef1e7276759fbd0efeeff8bd79fe8318e80a63c5f395061fa04835e238410a11bb084457a5ba3f6799156eef7d849ea671e732767a16e116ec267c30dbfa4f9e9c893e2ff0cc36fd93b3f29f6273fdcb77d849ea671e7335ca4309cabc5e7fc7b740fc30cdf717f940fce72aa6c9bf97a00b07fc2217b2ec3f3e50b5ec82f89cf67b8f8f8fdc5848b772ddf6124496b5e16ef2dfd3e3acff87d1e7b3d9ef195aac8b491d2410ecb8dbe3adf607b3de3ecc7c79496cf33c77f796ee5bbec24893672ddf44e8ae7fc7b0b09f4cfaae260bd92e5ec8366941dd0f8ab777bbbe0e93d4ce3ce64e94ebfa7cd2bc5abba8dee3030d8f17ce34,0x9751049e48a17393a29e49265c047c7c7affadae6cbf70b8b87ce0a6e9b90a1e3d857d8c616ae25ff7e148f2ec6b82f43c55d763e3a18b8eb6b9b2fdc2e2e53773829ba6e4285abd857d8c616da8620c555f76cbb139b39b37c199ce9ce9ce9f7186dfcbee2561667fd397daf218746895bec2a2717e4f0302e5bf24ee2dcf4fcb580597563c2486751b505468d7b403af3689017ebd536325c8a0e96c8e4bc0142374234ec943b6c24f58dde3ce4ecee8ec97f9d35c45515cff818324fc2a82a0af49f3d39927e341928227a7c421430893b23dd849eb196e3ce45a69d2d23a14287456b957a8aa2b9ff0cc3bc101173f17b33cfd0341adf7babf169c214,0x276c32fcbdfeff7f9c03b8096ade035fcd8f9f80b41cd943197ebdfe6cfd7bf5df2ddb5cb63d7d49c65efbfdfeff7fbea1f2595ced9c8e867e338b2d735effc2d81c979fa5fc290ece0ecfcafa17deb1b9ce435bdcae37b7d0f5dffd6807e4c3058b63c5fc7f3fbf954e843072f757b9f9d73850a92482bb2bf0ee1d2450f7d95f941127596abd3641199ce9ce9ce9f77ac6f8d9e4fb26e9d4d2cace4f23fd73033c151a3eb403f26182c5b1e2f9f2aede5c60e46b3a37d53ef58dce65ff871a07ccf42878d0f0782a3450a1e3c9860b16c7c4c34e54fe55a4c1ce55611de9f9e71376163e3ca2e2abd4de757dffbe745d239161d9c6fe082f80b9b45dac8e4,0x2efebebf790557155e41edbf79c2c27883d8505505015547a0f3d031f19813f07013827ae035ae8c9107b03e5eca2bef20aae2abc83db7e0f8584cb2cb2e15fa80995765157f6b5bb74ad599f9d9456bf4f3f8c7c0f6dd74c957f6f6c75e402dc94b2d9cef651530c7c4a596596596a9ce8bece3bfa3c1bede8963dc5f8602ab8aa180f6df83a60c7b7b63965965d230e72a1b223224894a4a98987fbfdff2907352eac5e6261feff7fca50ee91e9cf4584f7a53fdfeff9898989898986df118b11e688f5c462fb923d395646248c29fa3f261249a0c1df47a37286372863770a1e3e3e3cb2f0a1a86a1a8670dfd37d49d3e9f4fce5f97bfdfeff3996fcabdaf,0x78f264de2c58b7130d2f747a60f4f8dce737d438908ff38577cd7deebda14bec5029abc5fa81a654f8d7f0b8f264de2c58b2c3fef7ba50fbff42d7e5890b97a1b9ce6a1bf5f85bf4cf3a185cf62f578bf5a01f9326f162c5962812181871ee8f4c1e9fc6e7390f8ff38577eb9845139ec5029abc596f9cff6099378b162d2ca61a4c1ce55d945405e818f8cc12ecca0e6c00101be9ce9b8e7d45d7dbb0d873b28ad7f39fc63e07802800a2ad784e7faa5afd4347c0795e512c806d7a063e33049dcacbaa658080d7e790e44b30bb25c5c2df343bd2af7414adbe299bfbdbd86e20f35781542405551ed57a063e3304fc965976d7965978aaf7edc841ecec4a53,0x1d815aa96ee5bb9bc097e7e532dcd922b9ff1ef3ca6a96f082e3a8fad605ef33f8f46dc6dc6e37c75ecb2f06ee30dbbf8ef94bfd7eb2b2b2a7009d5338d3ab5eff5facacacaee6ef53dea6f96ef17b39f673ecc52df16f0f8dab5f71867dd718a5f8d7f2975cc083e43c43c41cc7bc7d5f9595959592f2cae6bbe6b9db4bc748aa2a5be73f4b33f3fdbc7aa96c24b4640a5af99efb2dfe09fb7f3fdcb77378dfebf59995952b67f25cd73ba2b9ff1e2918618608540cb52e3abfccffb28a80bd72e79dcf99f2bfe80a1aeff1f92e91cfecaf150effea0c9cf45c79ff27e3d9ec54b2f3cd7447a60f4f8dce737f38908ff1cd77ebded0a5f62814c162fd40d0c22,0x3229abc7c7f5d7d857de8fcf7ef13033eae8f8918cba47fb09bbc261d04f184e57c18dbc03af9b026139074ef778759af359164591729877821dbc039798b162e98b17d562c58be7dc51fb98714c39162faac59185d9f8b17afacdfe0224514510583fe110bd9627e8914515af3e5b52b52db6b8db56122559429d96a56a51eec3d04d31fa4fa4935d997d1652d7a4ea4a2f6732dced452df16f0f1ab9db7b5c72d572d65e8f14515aaa02daa07663d07fc05ed9b3f90199fcd92242f1f1e417c4bcbf2edd6eb76f5cd91c1728f7e16fe5f976eb75ba46ef539996e6ca2f673ece7d98a5be2de1f1b55170da55e5c38d73a5d90767c5be21c0590cfc6ded5a2d,0x240e8ebe9ea927e1551d057a7e35f649dbfce26a0a152910549c7143b28d2ffb1dcb13acb5f4e0dbb7ce1a9bfe6a7e1937a6a2b36bfdf0b30bc684a119d3d43d3d85c3925173dda2293ca342eedf14f2913278e1ad485859a21b78364c50aad730ea94d2c9754e36a1a53578f8f1d70b09f65f0a67d55f6237d927735b7118e7f666801da2d20762b64de853b159c981789a8ee7e0762b4a7c30c37a7e35f4e249f17f1777a50091c473da9dcf9d9cafdb5c13bc63aacddbb282138913f738c2cace3f174b7c9fc593164db46f9098b164dd54f4b1a1ae2b194636751c8fa8ef46704d8ebd87816957a52d9194b1aafe1bc352f8ff7b9a95d644de7558c9d0c2,0x9a8bf7bae81be3bc15415a37956927554faa8b69e589ead14dcf3ccd8aed84d03b01ac2ee6461861a67407f246beedf364eff69fe96a99031c31c31c31dfb4fe154ce74b2b584a8d65524f709d89e2789e03bcea027499c2850a3a4ced138a259a00d4da86a1d9aecd77b8c31dfba2a7c27d0433ce411d1c84d0718693dea0904e79e653b46657223465276a79e6ecd766bb2b1aecd77a3f6ab89d7e1bc34e475f89efedfd330510a654a6f5477891eacef777bbbddd95abf123cfc999d9aecd01aee489ec4cca0dd52ab0183309a9dcf99c80b6ef77fbf7cdac11dba5fdc3b9a39e3b2d1e794024717f7f7e773e67cafdbe44e43b2952ffb00674a60d1fb28,0x35693d73b697a93731535b0252ac9e332f106661a0ca300ca3e11f439caa590750bb85292dd1d81795dcaef8432628549d7d7cf2bb9cecb2bb95defc6f244fed7d7d7c9415b32c896411e47121dcaee5965965468d1a3468e2cb9bbce58aef7978585dca5c6ef1cb277e76fbbeded646e78ef292291a79c8d1cba8d991cbf430a516239bbce2315db0c803b0486177573b623cb7e253b2d977b44f13c6c5498a9315262a4ee17f62789f3dd5ac2846b2c124ffbba8dc98a1526778cf12925924ef518e18e18e18e7a9cfad0edbd909d24f26c0904ed7be92b536ee30c74a74e11f9389d219e7206dc6df2917a57380dfa339e73c84d4fd909925be1d53cac4,0xcf8b61d074ef77875244ab8da40a40a41d3bddf56cbf2fb75badd3c7f46b56900eac1508eb26f8316587e3f7e62c58ba62c58b562c9178b8db66ade0b22fc58b5778b162faf8325736aff826261d3bddf2cbf2fab6eb765e6c13f0726accd6e4ac3b5079b45fafafae6f877bedf8bff5256d55d52ad62baa55cfa67f3d658b15d52aced277994246673a5d23e35bd51d63ab63ab3d62123f5498c93052acfbab13604824e7c0874bb4ece13210661da1d2e52a95e79ab58af3cd5cf81e07e6542d85b0b635b0a900b2781731cc46fd0afd89f627d0918b65f67f62743411afbdcf3cf38a32019613a6d17a178335ced01eae1a8fe3f9f03c0fc99d47f1fcbe4,0x1c669494cdf6fc77d38f2f945f26ee9e5796595267965b65928c69f14b6f9977af659e59753c72bca5da727ccde7626f965bfa738d9ea8de56a2f0bf38d734e9b5726bb62a65333c16799a87836af9f74678f2bd4fd3ddaa971e50e723c7c790796590c306d3d9ecf74cccb3b4f73fdbfdbf9768af32d747be665c797cdde6c5dd67a95afb85c5197bb76e8a33016a02d451368bcf74dd0026fec24bb533cb47c73ccb5212e9c2e7486ad7a4274d06252f368bd0ad74cf3243d8daf064ad3dd3a5e27bfdead7a6cfa67f357cf85ea6d6dfd3bed72fa5addbb764bb56efbbb3337d7d7a7afcca13d7d7d797b64abaf76ba727ccf36b074319a6e67d92fe4f364c5,0x8ccd40206cb4bf0b4288736d74cfe6aac59aed3aef2b0e7f4fe9a096dd38bd7d39427afafadac59bd775f5f5d53166dae99fccdb334fbcac3ebf3599c95562ce9e9ebe9ca13d7d7d73f5cca4ebaa627a01ebd726eddbb335066e1d520f0f0f2ee6ce7cf3ce65a452e064b0cf26b284e5eee80f0f971e591769f4fe6c5c9fe203b62eb2b25d88b7fb7fc7a1bb9cc1c1c1c1c1c1c1c1c1f901cbe319aeddbb28383838321b9dde3aacacddbb2d7965619eeca53a9a97928df097e7bae6bbe6a4cf2363432036657e777af65c9d4b9e5796596596d4da2fd633c6b7deb2cb8fd8f88c35f738d7a9e9d8f226c8dd1e5965d132efcf3367a9f62bd4d0f06a648df6f6,0x3a466ba1157852ed5bf6c616173bbe86b158ac466b6363ad5f5ab9424663aace5637c83870e1c3e99c211d7b48ca39ea8cea3f92c592f93d568fe3f8ffaf7cf39639f1b57ec93f6670f4f055a06ad0333a8fdf831797e0cdc4d2fc140d0345d0340e2f5f5a0681ce0a0681efd7d7d7eebebeb3c1c6d4f06ad1fc5c90790799eeddbbb73ddea94a6498734d3cf1e56566eddcf262e4f0ca793594272f77c5d77d39d7e7d3d7d6875bc05fcd3cd240855bd1a3d0f6d1a3c5a1d0f4bc2f0c210c8522ee229f4fa791d1a39eedde7ef1070878b20ad670de1bc6a36af34b411ae23468dcacdd4456a4006808309b36b075ab06868862fc8cd74da151a3468ff5bd,0x2d74bd6619bac34b158ac64ae5996fed8c28e0ef97a751b46d1b46cf9771d3a3ce87de8f7e4ddbb76eafa1f0b94d2a7c8956db3cb04aab7eeb29ccb4f45cbe26ab7cbf34b5e332128997692ed6ac58b0ec976addf65decbef97999bebebd3d7e6509ebebebc9e6e459faf2f6c9575ef97e696bcf397bb76eacbeb32e3eb281a06acea066751fc7f43f7ca8fc13c185facf062cdb5c0f03f337a3e919f2742462db69ce9735d0431a33c3c3d2ccf8da36d09545e22194f16dabf749c3d0b2186292e96f3dd1f24adeff253a4a6acc1d1fde52fa3a8fe3f19f27f8bbf594a2eb1ab5a704e1d1a34610ab162b158e867c1eb57d6ae509ebebeb6aace565ae544004,0x1eb8a4796594da1671862b67f999eb3633af228d228ab09cfeb7ab33a8fe3f8ffaca5aa7c6334b2f741e466bb76408e8c097de7f3c795959bb201cbacbb9175314513be79619276852645df20bbd17f7f59c35bdee0cd9b0b32b962b158b591a3474ea368da368d9f99f63f63298c0c63e2538979b69d83b1d8c9e0a40a51ffcc7f0fab75e84aa2f156d8e26efab02c494fceb434fd60b56a04ecc0ed40d43d558b16616c85dec85df035873c8a46bbcdf5f5ea79a4bf5b575b32509ebebeb6aefb6ab3bfaf78b17adbeb7d9031810340dbef081cf43f9b281d075c76670f4f04f055a06ad0333a8fe3febebeb3c1f3d67830f1287e929547e18b98029a48f179,0xabec1d8c83a40628d1d5a6c2558eb3ac7e0878997a29193268cf26655cd2b5354a608523052af3cd587e0393781654137a83dee8a1a287639b8cd74572c5e3d5912cb566cd593eb9b2e5284e4804d38eca94a3b9bd1f16af3cd587e03a2f3dd38bbc1e56aa7f2a30ab4d644aaa9cda85ca8ea5581495569e49dde3fcfde870eaf3cd587e03db282b353a361f6ac36a1bdb50f0c76f9a88ae58bc7aa172cb55ea6eb756b9b2e51b4e4abffefa84de8ee74e3cbe6ead9a7d3e9e6f5f5efe5ab77d975d58b26f272476476aa9be3f965965348f287e57c38c3148179c11a3475edfedff84c9438369b6ba67f3258b198d5ba275daef37d7d717ae2db576aaed92a,0x67b3d9576d97c36d7679abc73e39f1cf8e7579e6ae77f093f662e57012c6b897952b93e4f93e729bef72b9ba8ace45eae7da335013849349eb84b727d79f98f93d7d1d2fb0807201cbaedd5701c8d2bf5ee667ad6e980cd76e81777cc4c1201231cf8e7c7c4f8b9d5b54fe4b95c8102b86b8723473e2feedfb191b742cabd0b7b02102107fc4b17215897d8f92c6b8d6468d1a3014cf40bba587c9cf3579abc9bb7670a5d579e79989f54bb01f755bd46f269ca64c9c9e9ac9f9332d22cef5cc66bbdefb8579e61f8aec45521bb02bb7c3870e1c3870e1c3870f54cdb4d707aa71c3870e1c3874c7a0e1d69870f5cd0ecbe07013431daec31f070e1dab82bcf3,0x2b1e6d7c36b02ebea388edc5f3369f69d38bf28bace7197e27ba1309d5e08ea8c1d6d515484a5d321975d528851191244a05969494328d1a3468f1097f0a7f7363a9c29d9aa302b74fbcf9f7c70bcc610d9f4fd943e1bc999a8d7d3e97ab5eab6bc0c4a5f3b1773533ade8eac890dcd8dd5ad7372190cf39175dc019aef9b629878787d558b166146241caf2b1dc8102d9a783aa9e1db177d977b2f76eddbbcab282d9153c65d27726d66f4fa7e3a53068e7604bec484898c9e9dce9c5f97da27e78d9e0a7c14e747ad42850eb662a7bfdf289f4cfe5f689e99cec5f43e74a674651f5a669b9869eff7abcd2b48a4734ed585f38792255c04b1ae5ec4be7b3d,0x8aa853439a1c61861a17bb7666e673377ea7b9ab2c333097fb14a66f53e37039039971e50f3de1bc3786f0d238defcaf871862b0a2dfedff823468cef84bdcf0df1592a00d8c30c36943636363656bd8d81c8d6527f9ee508714a732996fb61b630da4535ca785296340cc1e563d780e799bd1c3c3f5ab1614fbef195c20ff98ddd2e4b03888c71128f7ef884e248eab2b30bddbb76edd0070079ee2f8af80e072b2b80e617bb333dba21c529cca65bed86d8c36914cb7fd294b1aea242078cbcea949542a3468d1a3ea4be1219e723ad3c97b5ce721ce3983d9bd1c3c3c3eaac58b30a3095a1a52525731f251ef8069a278bdb2c58b015651c31fb1fbdfef30,0x126c099a29ae99e84db3573f66eccf9925505273a6d9f2fcbf2fcbf2f5a727cabcef97faf5fc3c6f3b49de5fc605ec5b043f0281677e7fafd5aad31902e8eb2b33d0e21f3ab053e2f36b6806d4b64a6c94bd70267971e5909148f0de1b20de1a763e1c1e1fc26d9e79809de4077d228ab306bf9dd74ce4a6d8f2912cb2cbf2f96e403c3806a8078ee72a3baa763e3ca44b2cb2fcbeaad3aa6cb877255ff88bf3ccef2d55e6f47aa02fef3a11f7736766826ba49563d50fc551aad0bc90ebf1a15dd21410904240db8db8db8dbe229f4fa78deacddcddd65672f76edddced3c052fc1fc1c6186f15bdfcc30f78dbd4f44cd56efd4f7377e9ccdc6f2f699c69933e,0xc5b4c3bf0f8cd584e7f5bdf4ffdf5ab2bc80f01ff31bba5c9731f120ed3c1e71128f0979c89a9f7959599eeddbb76efee9ece7d9cf7071ac1586b386b2cf2f25aefb5af2cb2cb2db2f563cd461b82b0e7f3597706ab0d559977c6b7e7d20cfb39ee0c2560eb56355ecbc96b81ad79676a9d996d1efb53edc1ed8c2b59598f0962c06b49b0273cf3cf3cf3c68640c6092143c05f9e75f8840780ae850d7e00739644b541e1e1fa763b1d8e7285f2d569cd48bbdf7f6012692e8bc9dd2fe5b5dd393e6ae203b7b4fbcf6c6172f38d0b9638b1672476aca8d6bd5b783f6b9e75e7af3d7922517f3797f4bef4d2ff66ecdf5fafd7ebf55a727caba76e3e031fc3e7,0x87ae1cee2a8776747648ee924ab1eaf09904d8d37bd5359720070e1c3b56b029ba6e0e1c3870e99eded543c86686a709b23ed96d9070e1c39023feebb1f1e41f8aa3555bcee4bd7473cd6aa093aea365def78cd074e13647a52927736772fc8bf54e799a873f9eee823ee68c3346c6e562791fb12748f150ef80f21b1bb5bd1f1a1ebbfbb3aead6c4d719afc31000e00b23e3e111285cbb0dac8d1ca7b3de15a7bb6d6947ccc84bf8e15a5912ca476d605e577291fcf8ea324389ae24ea57673be08f276d6156dcb8f2879ee3e3e3cb2f06ade8d1cf67b3d970914adcd99598667867b8f3fccc850fa7f05a00591f1f12c7c7c797618ca3468d1a394529cf7,0x196f8679e5ea86eabeefbbee93d02794ce87cfae1b06c6da8a142b76b15de79e6ee2efa2776af756ee7dcef86c88c892252929cb72cfa7d3ef0cd4bab1772dcb3e9f4fb29448f4c4707721b3cc8ab9da2bbe688f5bb8b11e48f4e37b5df7757f40840867b8f8f8e850f06ade8d1a7f9eb362b4f43f0ef3df4bc2470daeb2e3ca1e7b8f8f8f2cb2ca69586f7e57c38c31580464d4ff3d66c25eac3619bcf78dedac969fe41da778aa6ff8f8f28806a8d37bd5e32e60c8e4fd5876758417c05e5e47264bf4491f764df2c527792778907154724d7492ac7abb461aa8d37bd534e8c070e1c387a6c090e1c3870e99edec99c487f4391f764dfbed96d9070e1c3c054,0x15ed7f207718ee0dfc82bed80f9e2892827418e00e30c300ac04fc138273670187bf8dbcf65965f3bd7bbf906e97c15bc837db99f3f472ff92a6f0e30c30382396596597836859c6299ecb2cbbbbd7b5d841bf0ff056f20cffc67ff3eb83800ca418e09128c1c7c4f95b85fb66bf29d2985d98b85be536cf3af3aa501ded80a67b7b260c101ca7737cbb5fdad6edd4fd969d2d77af65e981dc63b837e192240d63a0c70070071861b894b2cb2cb2f81e2fe36e02b070e1c3870e1c3cb2cbe56bddc6c047e0ad8112fc4b995100c7007943f0c7c4b80e4ccfcaf877236f3d96597777af6bb0833ff05600a009feb808e5375cf3219c89c61a7a7936909a9d35a6b,0x135d9aecd766e2f460cc0178cec6763e24ecd772ec339f7c2474a47124d69ae5be123a51fc3f81fef772bb39df091f47f7f0765de971e59036e36e36e36fc3786c8378691d1a3144a1e1fc0f56ef3cf319da335090651f96f7c0773be9416871861865bc3d611c42817ddb595a57262f65d5b341f1cf8e7c73e39f94f366468c4be7b3d9ee99994c1366abfb56cd079efed3c6e6e37bf3be1c618add49fe7bc79ee6f3984eac361bde7bc19bdcffa04200f3da7b591a3468d1a304f79bf272b073a1d1d0c30c30cd6c7c7c7965965948e8c618ad9fd3fcf59b29bca7ac51e77db29ab09cff42a7fcdf2ede06063e3704a596596594ee1d3730aa2c6cd73a5aef,0x1c704807fc220d7641df06c912178f8f291c4a614c296e468aa41e1e1f15de79e6ee2cac2ef87736acc1afede9afbb9100f0638240dca18dca18ddc286ecd7643cf1e56f468c3c3c3e2bbcf3cddc53585ded8cc9de3371bb91b89468c01c01c1ff12a7b5b3520fc48618a65d41b4f67ea0da514a73de2cac3bed94b545dad3e452fef970070072b657553c6f7c0f871862b1d7c815bc95a7bd45673e6294e652c3bed94cf7dbed7c83923a3fdcd3bfbb95deddc50cec693de3b74b93ae12cd055ea165c796436f07e17cb2259659653b1f0eaa0fc4f342c48e91d23a49ad35cb7c3872fb9fedfeaabfaa9aeeacb8f2c89eeddbb75437f8f9b1fc3f81eecd766bb,0x72ac2feffbeb2c65a5427acefafafaf3588eb0d9e6455ced15df5f5f5bb8b11a7acfdabc945462efb44fabcffbf0acbe385dba30bc8a8baa19224ef626f10918b17fb09bbc261d04f184e413ab0e0c6d2ac026139074ef778759af35d515455128b7083b48072f3162c5d3162c59458b1718fdcc38a1309f22c58b28b162bf11aa6ff019228a2882f19d8cec7c49dcaee589fca4514568e7d9d6a474b8038633a15a709da9c24749d9cece77c7082c9c276249b5f08bc9c26fa4a2bbce5cddc59585df047ab30487887087087885523c8871df1e77c760])) (by decide +kernel)) (f8 n34d8_2 (GX 1657 n34m (Y n34a 991 2048 [0x182cf059e0b38c314e4c14815b84ad3d9e0b059e294e653c4160af94cf6beed78723cbf83f838c30de2b7bc9d187bc6dfdbe899d1c58156eef71b6d65201997b4ce34c99f69f359cbb0eec38c30c306d2ca307e71b7767233af8ab777be5097fb14a64c80ef0e40cb2c98b26da37c84c58b26eaa788635d4ac651e570eae037db3bd4c99878162c586704d3a8cbb8651feed3e3fdee6a57591379d56473a7239de92f7abc7c75775393fe0dbf82c4d937f0affbcb7a5292773677c1fc1c387c7ec7ef7fbc9d0d77eefd87f21c3870e1c3870fa4387e62651e5b581def244ac2c7150edb46186183690175bc6df6a527fd33276abbdddef949fe48901d04b891d,0x140eb94f0e4625d314c7875ab1679cdfc28ebb5ad90340e294e6538119595c67c52b36d2ac753e13b25bb0f3ef8e146186de0bef796e88f4fdb52ddcb77d01b49c4f6ed6ea558ea7ba764b423808186186fe0a20867e30c36f0597bed5ae2663cad056b994d552ddcb7762bc3159226bfc24ff23b2e016ad10b4438b56ad5ab56db76ad6dc9670dbe4ca5af6feded6f2cb6ad554d5a216b6d8ac91315a2d3bb9df6f6ad49b494b7f6d5a972d5a9be00d57b6ad5ab56bacb386df2cbe2eb5edea90b442d70c9135cd2d6bc2d37c6fa17dcddedb8b3a05a06b63de3de5f6b0e3acf05f4de30b8e141f0ad16dadbf32449a2a3aaa6e31e1299f6da909c870974167,0xf80723dfc6cc8d1a347b93a6aee4ee0b0596e54f173f831d3b9b9ddbe3bddfeea6d608edd2eef9e885e5504eab2b26ff9a9f2b719a8dbb5fef8599ca2fdbd03a7e25077bd85c25165dd555dbf44d1f772c2b9de2a0ef2786a42c2cd10dbc07dc61ab5f13472696617dd353ed0adc7c75656f9e4066bbbd0de2a0ef24ea6298f0959c8d0d66fe19ed70d8438a53994e0436c61b48a6b94e2f4b1af7363a9f29d92dd80c337df3591f6267cfe7fb96efe9d6242a671c9ccc9a4f6f5ca7833a27731eec06186191983e81a686cbf9fee5bbb15e264514c9ccd7f84b7f1cf1cb6cc7ebd20cc784f09e106dc272347ba0714a7329f6fc252e81a078e65beb7d6fb299,0xc45f88fa22fc446c6c6c6c6c6c6c6c6c6c6f3561fc3f8dcc29852de795987f0ff173cf3cf38b9c5ce2e717b01e1f287f872310befb02f595cdee6bc088efb18aabebe2af0aa202ee7313005513a9dc84e9cbdc0b4ef376438b56ad5ab56dc5ab56cb251c3fe512ee6ddf935c157935156be56b9d689a9f8fbb9b8ebe2753a900bd5e00d57b6ad5ab56bacb337f0ff945e17a9f2ba6bc6fb24efb7a9cef9b375af1e4fa7a9f8de655e2d894941d6d96cef7867bd48e294e653810db186d229ea36647956d9495d658b2add7d7bf0a27d5373e55b652575962c4c4d3f3ad0e9eb2294e65269f9d6874feb35bad086dc6dc6e37e10e02c5f83737bb5daed76bb02,0x28d1c7bc473df14e7392ee7c986da5af7cefd0fe5525f87cfbf7bf4733df1ac0bd8297e3b4a7e5e170cb5ecacc784f09e13f2c5ece7d9cfb317b3e2d01680b7c5b22dc725f196c9987572d7e57f704cf92ebd5808080808080892e726bb32f98c6925cef765fecfbb2ff663d84bfd6dae4d7d413617be05a16ff23583d6b3b68eaecc70a4792ecbe337cf397bb2ac2feffbeb2cfd6648d4c8f323ceb438b11eb88f34462c469f371893431b213d688f5f5f5e6b11563126b7f7285498a9315262a4ff69fc2474b28e8589c28021d888b11ce239c462c4586402402430c8979f07134bce9fc877570e6c97ef9ca92585858c4c174e13c125d511e1185384e0418,0x68d1a3468d136537cbed13a7c7c4e4a43e1a893b53e655971e50b48a46dff98f9210c6b9b2ba19cf9d0573ed145434019d34e58b169d34f7bae618fe56b0b19af35fddf77dd258587ccf5837c032005802dbea06df5036fbc207d5b1d8ec763436daddfef6f036b2b33dd51d0340f751f864a213416d6eddba383754ac9bb168672ce84e0d849af0dacac973d46618363721be6b206383c83fe259fc4bec763266dc5659786a8d21a4d6e2a5cdc734ea970c6661936aef53e009042403fe25c21c218bade8d1c5779c47377172787c5b24fdae97e5ff4651a3595985eefb278f1674f5f5c85928c5d6f468eaf7b9c4737715abb04803b619109586b38328d1a3,0x6f04b826ef0987413c61394e0c6d1b00c261390dc58b169d2458b2938b1642af0726284c27c3137a82412098be8b1640420420ff89509684a25f63b19476945439cb9a18b2ca5e1b645dbd43c710bf42af0fa1aa868a13ba643dd4ca41c865d4cdee87c877420c70482c98b262dc26a06c83687069c58b1c37db2d9168666e74229b2a1c32353262c58b164c983adb15d4bea534cc73e679bb9be3773418e00b2c98b262dc26a06d03763b1d88a1cea62d0ccdce845365438646a64c58b162c9935eebbdc25fd8fe5752fa94dcc7ccff79bec4cb8f2c848a46518b9d8e2273411ae7512a12a16c725c6f47eb8de762e9ad35fddf77dd2e6395077a9f0a3468d1,0x2179d0c762848f2db1947e294c531e158b1614c3c3f4d096509fe0baeddbb76ed5afadcd78162eb0f473015798aac6271342e31fb1fbdfefca9b5f0dac0b8c00dfa17338edd56266ccf30fc57622a0c687a3b6a8e89ae0f54e3f154c7a0e1e4fae6e965f1a9f3431daec31e21e1fc3ec125487848fb7c2b66ab21a15bf1f1d0f0ee30dbd7350f0ee2135f35f3bc10a191a328fc53edfdb900b203776eddbb7629b9d1ccd8b4584d0100352124fdae97e4ddbbea2b09af0dacace5eee8efcfec9eca2a1fc6df6b075a9475fe6e0bc2aac3a1ac8f560c307a8995be59b242ea9cc2cb9292aed0cf3cdadd52b264e4de9acb727c5a19e79e4d3fc1e1eee8fe1e91,0x52f6bef76df83eb00f7ec3870e1c3829ba6e9656ae4791e4791d314dcc3e66c50ee785f9646e36a1f19b2cbddbb75fd3dbc176f05e0fe0e1c3870eb2b3921f99ec4f15bfc1fc1f8590e1f8ce1c39bccccd77a5ede36cbdb19bb1ac03d4fb1b7a1616285325bd8f8a6f7f30ecce77983fd89f120390efed8df19324f762fe33f92f9dbeb5ef6bc1fee6a3c558242850a143e2d8f8a6951a3468d1a3476f1daf8ac6e64f69f634e27871a07ccf1af4f9f99aa8ed1fe8d1420b8f3e47e06a3468d1a3468f15fb77143211a4f742fa10c4eb5214284ea1e69a08411d9f4218a1391a3af29e06181254876df23810a1c743a78f6ddde864230cdd09ba78879a97cd6a,0xd02c9fd6e8260528c8edc7e59659628a277af4830d6bcff29a99edec99a6fe97a88941f4d0d99414012fb1fcae595ebc371adfb704422227b9c6bcb2ca6bbf3ccde9fa85526abd4d8509bb75339f7333e4243d17c8cccfd4e3fcb2cbd8dfdbabc7955ca16e5220a588696b86f2bcb2cb2c52caad7b28cb5438378e57b468c446dd0b5e797f1a965732cb7b2036667dbfbfdcd468d1a309463af9eb1f1adc8ea68dde3b1b40d43c1bb8c36f273a1ac0a74c39558c2ae9af733ca3e2e8d1a345928f6be63e4bbd444e0c4682b445091244875209671d2d7c33f8972c27f1d29fd39f379a7a1705bc5b8a6f26e63f9beef307fb13fa7e17fdb1b94c96546035cfe,0x2776f9427ca990ac7431c9c9cebaa58023b1df752cacca4459599f48b3972a78f96e3d1d4dccfaad7006fbbd2f11171c82830be2b1b993950eaa1393b1144138fc514511ecf629f7fbfe4dfead1c5859cbf8c272a78e39f1b50538a1eafa17c003e1fda034200183680d33dbd8176262602af20157a13e037cc8037c0743110c90f08535a6bec0527cb2014b5482413ae4a82f1cf8e7c73e39e8d1a347619745a19e79e7168b0d00058283085c93fec8648b4e4f2fe5cfd07e77e77df624f4f50e9fb216a4b6d7f67914c3c3c3c3c3e8d1a34650b017ae0c76b7cdc14a3060c18032a8f2d097a6a3c5c574cf6f64ceade97fd51c6cca0a00968d1a34650b017a,0x6da2bbce239bb8b116176090076c321608798ac58b30b47cac2f5844d6163acb2504244b2cd9e633bd9c94b2cb2ca2a95dcbd31545c574cf6f64ce974b497eb817d00f5794109003365de2df63b93b02f2bb9585b5e7f94d4cf6f64ce974b497eb817d00f572a78bfbfbf3a9b99f1fdbe00df77a5e222e3905089f158e85da1393b1144538ff0bf0c50539a16926ff568e2c2ce5fdcf4f01d228a28807468820be02e8d1e028a27f49145144165d141660b30514139e17c14a863598668b38e84a7a4093b9ea7e8509fdb7dac2e46b421277ff54773fbea8c8e7803a344105f0173c18459599e293c9443b3a53d29125432e039ca97f49c43946a769127060c,0x3ee688f1560b88259b5e2d8f8a690c13a87a701fdbb8ac6f8d265fd47aa51e94a28fc46bc5e6035d074f3ffa3355fa53e1819f28203071f319d973b31742b83e77e8c445ce20a0c3e158f8c9cac4fa5f8f8ab9a0ecfb4e6851eda3d84bfd6a3468d15ef81687f2adc17d8c2deae6f4cfab857f17fbcbdca3f133fb28aa2fadce8d1a3468d1a3468d1f26819ff1ef35ac09a6667efb587d5b6cb30bf0bde4ad6de03568d1943f00d0b5cf4d0d144d19b0be8c83b781796af2fb18aabe8874a51fc5ed069d18758a6e677a187e94ea90cf39036e36e36e36eecd766bb35d9bb8c36f15de79e6ee29ac2ec0681db09b573b47f6b23468d1a3468d5e682d64a317,0x32778d661aa2ce37729e9524fc7abcec1152d617a35a1293d89b93ae794335e05b0f419459f4f249c9d79df1df9df1df8c27ac243fb40be1d21752c46b202dd0bd9fec242b1bbc72728edd2eff1fe017f73dc0430685b0f436459e34ad27885a15579eeff8310bfb7b82ca0b229fbce5876719f42d87a73f91e237c89bcca17b9c7cf5f4142da96055f56160cfac2471f2dcc6753725d56b8037dde97888b8e40fb0be2b1be5dd4fb53b449389675c8a80b817a1702dec7c537bddfcc1fec6dc4f0e5850bfbfb637c64c96546035d0e4c5f53e1c562d783ca9012cef16d33b9669dfdf150006f80f6b6b04d9b43bbdfd86763266f10afd0a86a1522a9977f77f,0xbba93271f1ae39cd79aeeff12e23ccf809de9a9f31f240e0d43daf0578dd78a1abebe4f7afafaff623a7caf775254e1c8d1a3e06195e79ab76d46adef5f03c37e7a1b88cdf8ede71ae6e8afda6e8e5734651fa8547366799b234cfeeb0defe97fca2f0bf1cd736f739a97cae6b91a7d8c6fedeae63366799b5fc7de89e06f42850a108847dbd7574995388286f1ae6e8af186e8e57352c683ccf2a782dc18ea6e6fc7f6f8037ddfc5fc445c3005089f158e85d7da9da269c5701702e54f18f98cecb9d9cafdbe00fcefd1888b9c41e8bc2b1f1939476e971af9a0ecfc4e68b6810914514403cd0291c48e10e0289fda4514523843842282cc16742282e3c3e2d,0xd6be3ccc079f63157479ce95feb6db933d6fdb29e6342e7b1f0bef26cf3bf47154360e3c711b071f615c5324cde60d01c8799f429be2405b9b1f77f6fe0cff207c31085982b638fcab01dbc1edf1814198d0b863e2430dcc773679dfa38aa1b071e388d838fb0dc533737988d1a3e67c05e74cfe513c9be699e543dc5df63155ad88a529cf3ba94272f7d6fd72f72dffba331b6a15b62f6d9a33f4f6f664240bad1c1edf152f8974910431a1ac5d13cd78113a91b0b31043ccf80abebebebf89dc7c90222efe850a1435e28557d7c9c9d7d7d7fb1033831dd49d38f8d71cd7d7d7d7d7d7d7d7a5d79091ccf80a43e307d11b60445dfdfd2ff97dac333f11171f,0xa67b7b2645c7ccdcf1e2da34d3133dbdbdbda417c4a37f0844227d3e9f531fd2fe9506d2821f37f0844227d3e9f53399e3770fe0fb9ba5ce9e1f64cf64ce1c7c7c736314cf6f64c8b8f99b9e3c534d34c4cf6f6f6f64c4cdb1bf842211bababa4c7f48a0d506d2826bd7842211bababa4ce671dcde3b9be30d254d4f1831f1204a20453300fcefd1c7228a2881c78f451038fb7b714c4c6d7e95a0bddc58014ccfa1100b8483ad5fa7d3300df77a5f067f9039e1f6601f44fbff56b4133c1e02c037afafc60506634221201ec60c7c480d7d3ccc03f3bf47155b41c78e3b41c7d86e299bc42d08a9f11c1bed94e6cf69c5f9848164fa67f33cd9e77f935c5579,0x74358b162c0f0f0f0f94738760da1dda63d7b3bf6ec4c760a1ebb04ff0fe92c5831e31cff0f798f9afe9140a80b81700700748f0b36c084040404040444948b5f1f3379b3af8f14de5701a7573b03cbc2785214014d6f6bd5cde10101010101125e55ea74c92a7e37737c6ee6c839b24c531c08475a2e3e66e78f14dc0d70808d0d62c58b337ed842c3f26ef53dcdf1b33e3666d991645916479c1c0da84eddeb80c33871c349ccd800a8d104ff0f9c58b063c10a1e1e1ef0965974d7348fa6b9b42a302102148edb536721189cfb3a2e3e66e78f14d34eae76079784f0b848e029aded7aab0b010101010101125e4b0b1ec4f15bf87d933d933871cd0b3631,0x629a69a64c58b162c9933411a1a1a0f0f0f0fcde989095f0ee30dbb91a1acdfc397e5e7d3e9f4fb5f7a669be973a737a62989a69899edededec9899168666e74229a69cc8c30c34cb411a1a1a6acdfc397e5e7d3e9f77ae6ee6d33437737c6ccf8d99d2e74c7ab2bd9c2f89ebf17b52928ea06d0372a81b40668d1a3468bed5f9c2f2fcbdfeff7ff22fb2df73a8f76197e5eff7fbff9101afafdcdafdcdaf7ebe78f67e32f7dfeff7fbfdfe479a3dafbde7fb03bf4b52f6c43cff61b0d851a34688404040404046335992a9d0028e97b6c4cda06d7f1ea06d023be10101010101010101010101010101011e451cc92e7497b3a4c5318c6da2bbcf3cddc534d3,0x1a18cdc74324d9cd9c139a5d8bcebeb7a3468d1a3468e745d3b2c48ab574577bbddeef77db72f6cced7cc7c977aae5995d5455154042bc2bdc97ca44c151a20b6b53a9d4fa9c7a5f6318fdfa6ac8494991d6ef8beebf4577b2e2322489ca4a4ad3b1d8ec64b863756d80c6504eb532490e921d2321252644577987cddc50e95573b0d895e7677da9d8ec7639af076970c7da9e3c885d4c95e68c4dca4717d90becd3447785f1100447110305800580c444913def361d2d4d87d3440d0d2c78a661551e182915262a4ec2feffb7e77e7bfbf3e9f4fb27debf17a08ddfdf9f4fa7d938a2789f17aa77339095964c593164c5932bcf3cf35718a62c59345779e79bb,0x3c4f9bbe2bf9908aef77f0173bbfb33a52577b1b006cf8355a037ddf627eef4c0b67ca16ec135a6bfbbeefbaab63d2b7bd309c293c7bc473f839cdfcd7be77e85bfce7fb0f3ef8e15db9f33be67edbe678d63081f88fe5f29ac7bcc7ab2bd9c2f89e296e7d9ccb62f652a45b8d98b38cb64cc9d292b8cc784f0a7caedfd5b1e8404040404044979f8be5bc5f8ebe309e3dbb14b73b5996c5b5e2de1f35bb76eddba316b0befb568eca3dd82cac977b2788326ee9cd7945d63bd7a0b81f9c4fc73c879c3f13b303cf9da17e790ed527264bbc2784d4538e7f352984f5f5c5eb8b6d9495d659d046d1337f8bd537b900b2016b3468ce17c4f168666e74229a952,0x21c3870f141660b30514111c6c0f276fb86e81f1bbab4ed03e562fcb9fc12e77cedfd2fea4e0efc304bf6fd0a40ef8d7dbc3e566bc09602f3838783481c3cf340fe76fbbf3b7ddfb9e6b508e0e1e1c2070e1c3d3c40e1dde6edde97816103b97b63778d324ed2ab00e694f6dd817ac26e9b816545059a1cc145427563a0c8163438c1490dd4171a90f0e69e0c9d050a8d1a3468d1a384e79c5ce2db7553eaac59d80f0f8f41e14015c49824f183c70bb3c69ca3beab8aaf20e3c71f20e2fbf7bf2fc5324065eebeb0be87cbbf651530c7c0c737678d37477d571c534301c415ac6038fb63e29924476bed7dac6b5f43e5ddaab7a562aab64df14ff62b93aad0b,0xe3f9595ba2f45916459169960506be67ac1be0135314c78533dbd931c8d0d14c3c3f4e6f4c7aa9ed0468ee9cdfc3a2f45fddf77ddbf56973a786db02d6bcf5f87acb1655bafaf7e144ebb5dedb845498a93e1b0bfb10c6bfbba9da2f4591645917bf54ee67db8b164c545ca4a93e2e79c5db9d35a6b93fa8a61e1f3e55b652575962c8bd7d7178513eab6cde98c5eb9e2ed8475962c32162ed842c39e4b235ded8b262d9e71738a98b168bd54f723435d80f0fa14241ad4fe6c7dde97c5efc81cf0fb3013bedad5badec2fb6975417fcc48e8f790c07e57c16f16e29bc99fcdf77983fd8db89e1cb081cfb6372992885d007dab8d0f4f25f338edf83eb0cd07,0x412be32b86fefefefeff859ddd9c4d81c446388a13f81a8c9817e1a20a7ea2a4fd59af02f7ead33a3afa0da2cfa7a24fd5e7dac83fda50a931526f5c2ceeece26da949588a13f3ad3e49d4f67b7fbfdff2675f957be05efdf2c16ec0f67b7fbfdff269af4be7da93604e79e79e79e6590a601602642878cf5d9e75e28abcb145145157e007396466f58a27cc808a28a289f8245145166bcd727d7900ab87878787cb8e402cb262c98b262c9b114fa7d3d4788d03769b424262c59346f47ebdee5056e8bd17f77ddf726c40a3f40786cb8e402cb262c98b262c995d1a3415cbd9b3fcbc2dc4c3435c72627433373a0ae5da28a888026a64c58b162c993259d30,0x1cab6ca4ad6ac58be8787db03302b2c98b262dc26e67c5795c2dc4ce4686bb01e1fc0599d])) (by decide +kernel))))
  have e8:666 = n34d8.length:=by decide +kernel
  have f9:=S n34cfg (nx:=n34x8) q8 e8 rfl
  have q9:L n34T 9 n34d9:=(A (f9 n34d9_0 (GX 1657 n34m (Y n34a 991 2048 [0x3c35be6c0e87b793136f9d67ff098a63c299edec994db4f0e6bcd72da65765d745e0904e8e6e1f6918bebd63aa40f1c268bee7147e3fa6298f0f5962cd70241209d1cdc3c462faf4bee4f4d1cb629a6298f0a62c5935ec686b37f0e6bcd64591645a6aecbafcd6c8c466d37ac77b8f575ef433dcc15314c78533dbd931c8d0d66fdbdf45e8bfbbeefbb77c29bbe24df9ad9188cda6f58ef7951329a5ef38271a0a05c8275b61b12bacb1666fe144faa4f7d2db362483fa0adf3741192fd9dea4ee9b3b7d52fa2756784f65657b267b2670fed3d320b9c2385a729cb72edd6eb76ffba737e5396e5dbadd6edeea47d320fef30d8325d4f58fa0cb8ff1ffd40f37,0x1c0df4241cf7dc9b660c60bd5b532186424a4a4a4b0cb790dc1a433a965efa9f6a76cd2399279aa5e47633b19d23a4126dd323ab52748e7ce7ce92f81e07c6ae035321d352741c8ff6a50381f8234640e902b0d95a7bb54df1f948c6199073823a3f50bc4e3f9907b79e8230a6ddf6f51c8e640363637c99e037e06149de3846dc6df6d969557e13861b8558ed3c397e5eb158ac4eafa4eafc4f7dbdf2fcbd62b158ef5d9647ab417e2adcd18cb8df1f15d020af239f39fe37ba831c01e7b8f8f8e6c51446f0468eb85e413fcf59b7138fca62db33c6f3dcff42f138fe6408112f145c34af4294ed1961990e98a63b611d658b337ed842c39df2a35dedb35a417,0x4e26c09049f27ef982ba1e03886b9d4d90e7c287538439f2a006cf10cf3900ff80bf3cc821e10ade8d194d1a347ec4e861d00d0337aa7a5bfd89d1b936439e79f006251d124913827196f40fa1903a7d3e9c5c3d42460a6e9ba5965965e08d1ede08f691d1d6b97037381ed9b83f56e0fb0cbc2c2f8c1919f7a19d4b5b721e3021bbeac173039812bc0e3d1c815e5e038d64641f1900cd004e12b903e00e00f3d05374dc083f01cad427c0328df42707f495861c8d1f138fca4630cc81fe0a5f18567de8367d8932fed99300d95cc839a64189473090666220ccbb419bda7f0efcc8700c30c30a5c803a4c84990914ae2bb1d8ed3a7590748399643d0c717,0x1e1972ed944bec7623375e08b7a9ab354ac32f0b0cb790d21a43218c881c40e8a221e8635ae5d4cbdfb90f10e08b7a7981cd52f56608301257d32f0181139a65ae06f40f9d2049aa40d4e0a4d4d504972000e00e25e17cb225965965e08d1a3da4747c6ebc4e3f1918c247e0ad3df50bc4e3f19f6f3d05c34af32cbb9c9c3918c30d754a18520dc01e3f8fdab63b1d8a3f2d6468d2a7d4956299417ab11c630ccf0a7f7a0d860cbe9419da53e33a9907314fa667b6490a67d4c9ad65511ca643be323066a8038108108db8db8dc05f9e72a1e10ee30dbbd5080e439af35cb674acb97b24f93f6c7fdb4d813ee27c50b0e806819bd53d0dc4a78beb4d3ec4bf04,0x8c30dba30909a7c06186196fab1da784f67b0aef2e90bf4ca7216ae1a50a1dd0ef145b6cb3d9ec2bba1994333e43c3c8774287743bf6cc6281408563165e0597c60f4dbc289b7b78219e7206dc6dc6dc6dc16798243c21dc61b745fa01a18743d0d5431adb465f6a0ca3473253c4a3468d5d5b3cf342af7c4a3c768338f1067a672390228a2cde36e36fc20a6e900b85ac86adc353b1997ae030c30c23b570ec1d8ec76d0ee87701c8d1a3ddcccabdbe6e1e09b6cb6de144dbc2a9b7223c6247e38523c20a6e900b848f364b8468eadc1a90c97f046d5c1a88e87743b811a394ca199f7ccf90ccc17dbebe1e12dbc7b783d36e7e123e05f23e078183c83c83f,0x749da75c090482464979a71451561374dc0b2aed76bb5daed76bb0261e70770f8cbaeefbd0c8cf8cde75058bf0e6a4e468c6c5bc6d6f468d1ab05cc0e604af03dbc11e6541972073c1f01c065c8fd6b2391aecf31b1b71b71b8cf8c17186fbd35da10838a161d0f43550cdf8f33e10e038878370a461e526b4d72df029e9f103a43c1e37e0f1b061824ed127b8adc56f27bc5e8928139cf890ec2c874fbdd4c854c53194d3e030c3738725e4b18f06186e35aac769e13d9ee56565784ba787734cb2e93ba65427213997b636367b3dcacaca9de43c3dcdd0a1dcef043ba1de0bed89f18c9ed8adb40ed032c069cfb785536c6c07708db8dbed85f2c89631dc6,0x189fca1080aed164c59316e131095c4fc5228a2b498b164c9db31572cc7b3d9ec0b7575757405cc7311bd5dae0e44dfd2220e6f5660eae6d30a5812dbd45f69c1a47f252f31ea26d3b2c9829373152a8228a2dc601e9b89f02b239416d6eddba379377870e4d1c40e21c1cb2b3977f090bbf742e6448737399a9c3275e066bb239f39f3a471f5aa2db5055b24ecbddbbb90f03c437073241931a11a903a0e263244990b210441b75badc5d2cde208836eb75ba77e68d5faa49f923f147ec8fd12505cd31832317f6cd334f9b7b7834d03c298a63c3ad58b3ce6fe144ebb5af3681c17dbe6e1d0f6dff37c5eb4dbf6dd520904d56e30dc33cf4d566bcd72df0,0x1ffffeeaeae9abf84c980e92f9fda3fa4f405497d7d7d7d7d7d7d16b096f0b0faeaeaebfffffffffffff3d8c1f603a4b5603248c20f23f02d204a65f87c3e1f0f87c3e1825605202dd6eb75badd3e73d79780e4b5c0cb9e96a52c481085be2de30310b5f2a68f0113c07ce802da9e9455207a16f1e1582d015da9eeddb498b164caec9bb7414dc4014514512272b2e5a741d5cb557015cdea2e5d75cb5b610fdaddaf2e03954114511d373cd26f6be05838383838382e0ff8941c1c1c1c4fc9228a219244c1c1c1c18ce061ecf775757527f68fdd20123fc4213e30670c2fdd1ecf67bc6fbfe47e00a7bfc17c597f04d81ffa3df404d54800808bc0f3fd4949c4,0x25d0492d45145145a1e6fdbab70d55979d26ef425b463799303ebcc9c7d7d7d7d7d6dc67633b1f0d659e589faa4514529cfbe123a5b48ecb72dcb3e9f4fbc247268e20715ae5b967d3e9f4e80e92e4c1442073fc4388411497d7d7d7d7d7d7d4ac32f0b09d23b19d8ceab7501d256f657ce2e3b87c3e1f0f87c3e1806779c69c69f796bcbc9792d7932e56ed0e8268778174d3d055086e0b709bc124940f8d012ddb4b7490612506fc41c1c1c1c1f9590707070713f448a28bcdb41c1c1c1f9e3cac39e02a358229ad9d86d9665eeb5a09592cb3a96d85d0c6556bf5f5f5f5f5d907fc355ecb13f348a28a5f3e5fa5eca28b6c0a4032fffffbababa2e947bb0,0xc0d42ee41649653b2ca0025b417db13f8743db7f975559c5e84dbbf09b7db3b6db6d11285cbb79705b230ad497da1809c1a1ac05558b1666fe17ddd80899782496a4ffd2dbb678743e12ec0f279be2f3a6ddf74db5642d01585ac04bd0513f648a28ad5b7509604b66697acdb4e74b8368ae598d81aba4b5ef95ec1132b646c2ccaea833aa04ecb31d24de3d49b89f02c5144757fc4f6c85db6da217a4388a2880b00b16263c260ccf3aeb4f0113d92420ba106b7527fa9a1c7bc243cac39e06256b82a842abfd4eb66fdbcf86aacbee9377e13acffbcc9c5e6401a7db3d9b6db442f4871145144b00b1647b18a270212b5c13421562eb230ad1a7573b40e42d,0x17fa65ee14225c2c4570d0d4294731fc3c3d5c35ab919e79e6ac8264c993262c58b169031ca217c080c7c8861220060c18f8d0790ad96c577b8389e4eb9f73ce1bed96c6b2c39e0523539cac18ff5a5446237f7a593164c593164dd425f17b18c2e74bd662ebb6bacae59b69d51545512572cc5ad5dae0e7d974104cbc194cbd3a0ea43f6b76290f2928e9bbf29541f595d9bbf5f5f5f5f5f5f5f50753eb27dc4e5a02d18c33968c636afbf7ddbb746cbaec0349df0b187fdf3d5207651eec165672f750bc1446b0090b916fb398336a0dad6ee5e46b3af9af813836a50d8d8ddea42dd193db298a6242317ed0c03559c9792ede5e59b580aab162ccdfc2fb2e,0x4105f0160a6e0b05144170c50031118185e9a144fc9227e291451440a6262eaeaeb4bf7544029ba6e0417c05cc4c5d5d5d6985c88885e9a616a698648fb570f87c3e1f0f87c305145102e186080617eeaeaea626262626263034c0bae17c7f8175df9586480b52ac173039812b04ac3140482f1831858c1830605cba496d04f81ced90c1b85f81e0bdc0e46df041f46adb27506c13903f67498a63c4514404cf6f64c1bdfc0fd7eaff7fbfee9fd2fe97afb03f5fabfdfeffbaf4274f42b4f4294308549a60b8085b7c7dfb78f6f2426df36e404bdb61068db56410815a12c98b262c98b26579e6ae284c91451214c58b26ea23fa64c310fd7ebf5f6f3fdfeff,0x138403edac35cb41ee051e18995d43f6f4d9f6e6c6c3a4d39fe20a43d4147b2bb398330197f730165a879cea02cb01bad736a8500f00f815eea026f10781201201ff0d4d9cdf33ec763b19c805f28f6a5f533f334c2d412e8b6d539c26a9d84b78586718d52f6f4d96a9264f5cde4fc12f3cae9f22dc8cc19b501ac8aa8b94bb7a07e448071ba1601e6af00ee36b51bc41eca1ba71ba7e82945cfcefcefb57daf97e5dbadd6e9f9a59b029b88022b7cbf2edd6eb74f5eeb539dccfb66c798670805fdac2d40ff0287c6265750fd9f9b3edcda7e00c3941443b4017d580839b1d59b93250f1831a8729d655e7bdd790c0700b2c040f809b56ea026b9e2b09ba6e,0x787b5faa5d64396e5ac562b150cd9866f0f87c3e195ae5b96b158ac543af3aa6a17a1086e9c3c798670804ddac35e5e1141a98a1fb1beccd8dd22887e8026e50082ac032feeea18c01943de750101c02cbdeb9be65fab9bb818404de37501341bf00f20f38e7c73e3e27fafafafaf33f15d8bf440c762d6eb3cbebebebeaa5f533c3446b0dd04bc384d30d93e83182e7083161f3c2c324c94d96a97b486354a1aa57d33f25b79c567ba6a45b82fcc0e66a064d545ca5e425ecb26a640df53ed4c9aa40d3c6dd4d5e0130e40dca18dca1ceb9fd2a41364136ed76bb5db6bf34bac8f2fcbb75badca1d7baf0d8f761e5f976eb75b94365b36f42e4f4344bb63cc3,0x441106dd6eb749f54f0c522024fb702324bf9c1a7582f4148e24022120145145101003391e4791e44870f87c3e1f0f87c304c25a08a13245145145116fffffffffffe56565656565791ae6f0de1b5cda144fd9228a205ffffcacacaf22fc87cd864974faf7c0b61ffffcacacaf23cc0c7d0c91fd30e134ab05983304ac11f101012e471831f223060c186edc668366f1e388df810913890272a080e3742c03281ff12e1bc37cf363b1d8ce03fba641bb00c8e100cf95c2289264fed3fb3369cdfeed76bb5daa5f533f3270b3670186695e1f200cb6809bcc283b2d545ca5ead702ceb204806773750136add405960243286e50c6e50fa0a54826c826f0f87c3,0x1ea9dccffd8c61bde6e405ec66d37ac6ee5747be756eb75badd848140f2b637dfdfa042aff2ed1452ed76bb5dafefd02158928cb89e9121223a3989c912d36e2c1b41b413ab906d06d071cdc32c1ed8b4cdbc3d052b9edc4c1bdfdb7eeb7f7e154c7f9cda737ede16582fefd0215cad31191cc4d4d2cb2171b5f5078db8f8baa525f175f6df6d8df6cbfbfbf40be810ad6faa9eae1ac416b577f7e154d1291dd1413a8e73c22621c94306c4a3b87d933d9306c4aecf6e7641738470b4f1750396e5ac562b1ecda774bd7d8172dcb58ac5629995e88a9ed3b76f9b6f8fbf6f1f1b52a407c0fedb08346dcc3feffbfec4f13e73ad61e24e208836eb75ba4ffbea,0x651fc3d6f47ec4fb13ec4e8adef54f50be8e68dc9b1b9e79b5e79961a4651f9ac8e8a20c900b2016d6eddbb779c1195ab2b25dc39adde0d7835e0d7850adb5931429e866b0b737c606eefabfde64a85eeddaed685a64a3a8fe8d1a3445807391bf74e14038c3159ffd51d3fcf62a227f9f89c7e523653189265fad959f7a0da2fa45e4dc2fa8ade0d9594f34cf060cccc41947899728337b12f7e653b702eea66839e3fb44f13c6e133e5255558b3fbba8da27d537be5c4907aab7cdd4c3fa059d5367654eed13c4f1bc6b073a7f5962c048241399135d555be6aa61e3c06818bebd49dd3653210d8a9315262a4c549d85fd88635fddd46f45e8b22c8b22c8b,0xf54a667b97f35ba9545c4ab17483562e1bc98c69977acbd6f262da65ce948c19d14f364f999e6985eecb25fe59747c366b2c97f263ca7993b6a91b1538a9c54e2a7b85fd89e27cf759efefcfa7d3ef6756b84f13fd75f1f6fefefc57b91593915527f45948b09efda7d3eafa51643af518e18e18e18e7a9cfe10edb7f7f27f83c3c3c3c3ead9e7948f9e8ac9eabc9e8b49e219e7206dc6dc6dc6dd17a57e8dfa339e73e55fdfcb7c1dd15d388bfd75d037ebfbfbf15e3e9f4fa7d93e3d515939551513cb13d36e27c484eba2b7bd53d0dec4f38c5d49fd3f08c88702799e79a57ef649f88a689fb4e53f7dcf55d4f1d219e7212291766bb35d9aecde08d19a2a,0x16bc1af06bc1a90ddf7a6a30cfd6eeddbbbf29e6ee6ee6ee6eeb2b393b9b378ddcc1fdea7bb99957fbcc943316c448bb10473b953ddbb76ec8eb59af06bc1af06b2de430c34b792d9e08cddd65672646cd29937797bf737d9320fef5f41d233635b25cee7c8e74805900bc9bb76eddefad65566a6ceb97ba43f4da269c56acace5e2ba6480ca81b2f7ee6f8ddcd907f79bf7cfee985eeddc1c9935ceed4a86c63863863863bf69fc273a73a73a7cbf2f3e9f4fb56ea475756d9e4564e0cd596cd3c8f5bad9d201c807474f6b66a70e9a0e30c8eba9b64a67529cbf2fcbe64fa7d3e9f4a62b273c7430a3f199d4a67bc6858fd28651fb128f89876b76edde13dd,0x78326e66a5559c59b4ee31cf55e4ea47c0baecf31b1b71b71b71b7ec07e273ce7ca4d69ae5bdc3c3c3e75b39718b67dc3b87c3e1f0f87c3e1d12016402ca2e8d19de8e5959ddf19fad9cd7a0a5475a1518df0468d1a3da4746ac8737398672da70a0e78979494c33ca7c73e3ca23a3214d8123630c30db8dbbd78629d6fdbfba0a51bc070de0dcddea714e7f5d43a6b4d72dee69d374078df10fca7a827917b6f984de161e266fedcf6dd339a34b2f985d0dd3cf6df10cf39036e36e36e36eecd766bb3786ee30dba2fd109d340de87a1aaab6d6e0cc60419468e643c3d1a35756cf3ccd5738c19c829c2794f8e7c73ca7c4e2a46b23f650db8db8db8dbff6d6,0x13dcf373c7f49df9e34a3eeea7d3e87a4ec43a42dab39ad96c57b5ab6a26343434b32c59ca1c8f8172964c3fef49bff9907439053b66398e63819ecf67b029f4fa7d3e97fa7592ae8d1579489c7649d4eda5ff310eae5ab96a96dea2e5d75cb572ae7b22be16bda94b3f5fd69dfb3d13f686a3e76ed8bda91da90b614eb8f6caed76bb5db6be848e69b4f67b959595946c465c6d4213fb5f8e49b654f67b3de37e41a47043b1a53dfe38a322c8b23cccb7be9b66ca6d9137f2372786237a4a4f247548d4837e87b68d1daaf2ad93b66398d3a3d9ecf6059595959592ba9d0deaf6b505a271ad0e9cdeacc1d52d9818b31bd45f69c8044be08725e64a2b916b9b,0x52b866a594e5b96b158ac4fbc39dcece76762ee5b96b158ac4fb1e9310746d439dc7e4977d888d9e6455cedc8f49cab1a51f017ddd5af237fb88920f556eadb528eeddcece3622b9ddff7dfb7ed2de21dd3d7d7b743db6165731f24c8b22c8b23e5abca271e10ec7e458b23ea6872b36b2d226b792b570bcf4de1791f37cca15262a4f2ae10d883dcd4b2bffff7fbfdff8f91d91dd28c5fffff7fbfdfeff7747a4e7a36246b4f4784977df253fdfefffffffffffffffe606391e939563ca48c24223f1f123da0c1bfd3e4907ab5d9ed4afd22c8b22c8b22ddd22b9da54911f447dfb58128ba1ddb8b1b48a47fbfeeea367b3d9f4fa7d9fa884fcefcef9f4f67b,0xebb30c72c2353be3cd19494c3c4c97b73db2b52cbbc08ef46a72bfbca4aeb2ce4ba998d5e513b0baa51c52da7559fb5b907f66cedde4fdbf89faaf3416b2518bdb75097a52d99a5eb36d3e25c81410c69419512a67d1f2bc5d13275236166c7e8ae437e76c326f2125559c4bc528fca83abfd591a7afafcaca7ac59c95c2f2d5e513ea94744b6e53e9e3343cab6cafeeaac59c9585fdc459818b33ceb43a7d595946f4d0e5036427ad88ab1bd3ac6ff7f1241ead767b5296754d9d95bba876eea729f956d95fdd558b3929d65036427ad88ab1b93addf62236332ae76a7d595946e4d0cdfeef2483cfafafafaab6d4a59d53788bba8eef5dd4ab942a4c549f41,0x37526fbb9eacbf0dfd7eb75757527e777a4421848949e41e10bf587f41fb2fdc7fafa83c4bfdadf347e90cf390593164c59316cf86f0de1bc3785b89ba8d10a1340dfbebf5fa8af5d5d5d5d49b91a9148ae1a1a9108e63f8787ab86b566e79e66abe0c35f027321a1a338993162c58b4b84240bf2291f1a0fca5837db2d96cb62bca44c4321ff29f9718face10ad836fb582ff59651a3468f2f6cced76cd056657551545506c7595d1a2afcdee4bdd46d13da74e7243fcb48ae45ae6f913e056190380aab38feb4e9bbfa957976bb5daed76bb5d9a5c1fe97d8c63f7e9abd05284bec63ba760c84bec76897f32866063756d80c49d698e69a99659445b65e7c,0x191c8e648a79907842bab0f36ff6575c7757d41e25fedd74e7bcfbf7a834cf67b3d9ecf6fcacacacacacacabf26fe516b95a08404040404040404040404042610e31570d26a89057e6f610101010101010101125d348f4baf257325c3add63e4bbc295d71dd5f663c23999cbfe929dc00d806efefefeff6a50241fec4f13e7cabfbf959595ecea7af81e1bbfbf95959593f3bb5d23135d3c83caa79aea952fdc6364aeaffed6f9a3f5179a77f7f7f7f7fe95959595959595f49fb2a9b1bc46c4a93f5d9e7a646a14e7f655fdfcb69869d37b118eb8120904f103e65a5357b7b7b7b71565f30d21ad51fe23b716362a4c5498a931527d54f1bdf9df9febf5baba,0x157ec4fb13bc2462d97d9fd89aaaa601d7d89f627456d7d7a5bfd89d0605adfcf3cd2fcbfa94b6f517da74451fc97395185644f1810958db8db8db8db9095f4ebc984afb8c36fd45b234a751bf4f792e9b8822091645917bd7de4aa6fcd6c73bb0a5812c66d37ac77b40aba3df3a5c7943cf71f1f1e596594d47437bf2be1c618adcd8cea3f66c9fd594f30a3a65325927b9ff8494419728ea3f29da33719066b6567deb7cff7092b8cccdab42990c9095964c593164c5932bcf357d3af2492ba62c5933e3434358787f35b3430e806818bebd63aa40b940be5307303c8a93152795ce677029e37be07e73d9ee5656564df907fbf3c793d9ee5656564e4823ba7,0x32c915c8b5db0c9b99e9ad7ad6d6e6e5824dcca4ab5fc3aa5f97f5296dea2fb4ec7a3f92e72a7a8db8db8db8dbbd6285c92a522dc618e1bdf7f68fe9255a3f168bd1727bf1b1235a4aa47e52a07c555f77ddf776718a89a03e522795e8e6d03344ce4d15b18dc619eb1f866b4b345f5c93604efd9bb33e143a9fa4a84da74b61108844221108ef9bf5e53271fe4a74ae7554a44f5744f4b14f2baa55ac5754abe9e99fcf5962c58b09bc6868ef7beb3217f7aa4522f5e9c2d49449d339f67783c3c3e6d2680f9ac9c46fcf37fb33f2851fec104411071bf27d1f9408fe16b2a7a57a795e79ab58af3cd5cfa67f32a16c2d85b0de882208820593c0b98e6237e8,0xdec6a3820d1171c10695d1a3b85ef2f13798980aef2993751e67d299267d42679a4fa62ed897125e1d44b40d6df98989898408d61b457730da2bac7a395746885aca3468d1d8755653a59cd6c9b193734524b1ac45b7aae8d15616d41689ca5451ce6f731f7f0f4d96b4bf2fea52dbd45f69d74be25a838a5254ea3f8fc3c2f496881ce46ff10651c6d42395bb34f7eefbbeea165aa0ca7f5653cc5230a668214cf7d3328d2456728ea3f997f694dc74997eb6567de8acfdc24af33c7ee7a70a4c0369149d732a52f8c9095e8739095cfa67f3d626feb137ac58b0431a1a185fc841f439c84ae7d3387aab33159cd6c29f3bea4a6128994ca44df24a646067ab,0x7daf787512f2ba087a5ceb92a0b47435586ab71c5d54cb45755115340cd0f58eaab7a3d1a3468ec3386e14d1a3468d10b80481735d111a2f45cb673fd8c4c963f547298787cb54ec519c12163616f8902f312058d9d2d84422110884423bc9d0c429e97a9430e250ea92a8f73538841636e36e36e36fd47263a2b98c944605c4240b9a69c18172e0c363e4c8dfdef4d11ce985ee30db8d4014bd8d117cb639e735b370bde6426f3130ff7fbfe7f4a74973dc9994e9b9d99e694098bb6258da5e5744b7fc9bf313131302af681c3698bc36837db2772420b1b71b71b71b757468d0574624450882f7186dcb5d05744605c1f40b9a4940605cc8c30c34c8d3fe4,0x195959e54a3596893ca249e6a2026bc3e1f0f87c3e1f0e86254c4892fd281d727669a71f9348e460ce1617c8b22c8b08844221108845664c2f10205f02f8172611f7fcd447f25ea09186186dc6ddebd8ca75bf0c0db8dbbd646214e61a7a2e22dc618ea118078c3fb6fc5a2f45cb7bbf1cd34cd847f4f83e646783c3f48243c5e97c9e610fc2c2fcb61108844221108ef9e787925e26d7f6cc8492e8f73578b580c4c1680ac2c61861b71b7186903182416371b829b82c148b40b83e809a68098096a28609145105ee30db8875401c8d015c351c92f60a6e9bb7f5a903c0ded5adf89998987fbfdff544a84446fcd2853176c4b183060c18f8d3fd31f98989898,0xd0f26ea4df342ae76ae6f02f816f9ab3df38d2d83a815bf543e593164cae2c5b84c425723915c3381898b164c425660218ce0ed17a2feefbbee3a55a1d35d0ebd8c1a617c6868fae6d859316da5ae23a44640eb6ce2bcae16e267c8b1bd5ed3a6c21da2f45fddf77dc98c043954874e10c6902359cd1a09f5cabcf35636e36e36e36eaf3cd5f4e1924d44e9ee30db94e14a680f91081e1e1e96343431f1acc387c3e1f0f87c3e1f0f87145145143148a2989898989898959595959595959594e17c05d1a3c05145145143148a2882cba84fd07be9c971fe3fc9517f86798989595959dffd51c151a20a5724ad4f4ac4dd67cb32e125ba6f2d902f80b989895,0x166dec7582b7cbf2edd6eb74fc399b78c275603ee6146d144f841456e55d43c7e7ac7cd8d9e492af39839aefb53be45be6cdfcc51b451501051d998a1f7aa8be6d39d9e90a52046b542830143e288f013789862c82b58422b4d9b58b11a346facc1d6af0abc26eb7ad7aa179ee6b6d99b96ae5aa5b7a8b975d374399ebc264d9e9148d9fd386693a13a7e7f091d23a474bcbf2eeaeaeb8474494e943a5c4cee9ef39937f2fcbbababade6fa4de4de7224e04de433540f6cfdfa7d306e09ca8c3bd5cec819c49cdfd3911fddbddd635a402c805aca06d03681b40deb2c5938525430fe6ead37d39b9ce925833563a24d9b44d38ad44ebccd5cdaab271a6b40f6cf,0x4221108846175747973e352e3cbb46e9c6e9c6e9c6e6a6ce6ce6ce69c8d1cfc19468d4301fd3aa6e6756026f363ab9768a27da009b250f19b8f3ff09da8d67dadfa8b602fd58065da28b90828adef5d4319f7a199b35ad5a35aea20cef21ef23717dd576afeee716415e4ddbb76edb0d5656acace4a6af335734856c961b6584fa461ebd30f6b72c2b9bc3786c8db65b1cb572d52e3f77efefefefe17736b915d92e4cfc9d3d7d6aeeddaab141588d1a392b95cf145722d76db66e7ca6b5eb5b5b9baf37cd6f35b1cb572d52dbdc6b075b2b42f92f00217f971e5da37286372863728637287cd8d9dc939b3dcfb9f73dabf3bf3bf3bf3f97e5dbadd6e9ebc764,0x108844221108f2225d96fdad4378ac497438b580c4c1680aed39bb76eddbb76edde6b6029de85c038874f8b4b2b3929ab5cbcd6c4b612e7c696298f9ecf67b3d975d72d52c805901b1982cef35c29ee8af6a57ebd63eaadc929addbb76eddf51584d786d6564b80710765fbed7bab520375fb1ac98a7deb2f8391add3bd9325527d3d7d7e6d962c58b06f57e5abca26b39ad96c18056afcefe9ebebf2b0b5f15b5016a026e86b1670856c9bdb373f126d67ebe6cc357e5abca275cb804deb1d29ea9365adcb572d52dbd45f2fc2e72d52f16415e4ddbb76e90ad9e56d7835e12c1e987b5b6a9a433c3ab9b8bb679595ab2b3929abb58b5db3372d5cb54beccdf,0x68122bda95ecbf2fcbcb78fa7d3e9f5353e9f468d1a34728669329972d90f0fc422f04d0bab50b1b7fb1ac98a7de9a8a9390dad3dee0f212b2c98b262c98b26c453e9f4f1bd5dd4ecd79aea8aa2a89e9e1d6d831c9d736b915d20ff79408072ef5cc6eeadf25b5292b26eddbb7414dc4014f04cb9c4228a2896564ba7724f77bebf165f8585f18d64c53ef597bb2493264c23eafdcc0b9bcaeb019fffffffffffffe3e3e3e3e3e3e3e3e4d5c7220a6e9ba5e1b5cde7abcb2b5723c8f23c8e9a13e0861f052ac3ffff8f8f8fe476e965bed5e9bbc0b29601b4e21ffffc7c7c7f233335aed76bb5daed76bb3f86530c24e6f17ba720fceb472cbe1659164591611,0x2af8cae108844221108f1feff7fbfdfeff7ff136071118e228594f9760617ba0a8d10541d30276056564baeff726a69be31ac98a7de9addbb24d3264d23f8b02b2c98b262dc26212b18d4334962da55c0215b23ba075f2bf607819df5fabfdfeffd2b0b1ec5db1f5074edb9d23369bd63bde0844be25d3693dc964d959a7f5fafd7ebf5f3fdfeff7fbfdfefff26c082cf30523530341130299edec994229863b1d8d0546aec463ae048241321b51a6ff635267b3f367b076ea675a69d01e42565a72d3969cb4f8b9d5e5172ba01a258d703af95ac2c65f979f4fa7d4dee2c7b176c4b6172ac0963369bd63bd817f52e9b4a7d097aecf30b15262a4f2b8f30c3,0xf3cddba6d5c2ac23468d1a3468d1fb13ec4fb13367d183d9ecf67bd6dd1749659e490c3219e7227bb76eddbaef3cf3e0d7835e06f5b0ab7a3468d1a3f627d89f6266ee863ffffffffe4532eeb553c9c6190cf3909148bb35d9aecd7669c8d1c8d150c11ca61f3fb17a2f779e79f0dfcf0df48cd545f0ab7a3f627d89f627456f7aa7a6b57d1ce342e2a419d39e7e7439debe74cfe66f470f0fb658b3de1f6953407d9e4298cd1f4e79f9d0dae79d79ebcf5facb1622f048274736861d00d0317d7a5f6eaac7c8a78b02b2c98b262dc26c5f15e570b7132b809635cea15ede0e08845feff7fcf4191a9dcd6c7d419f6d2c66d37ac6973ca7fd10ed3a19e9683d,0x2b15e79ab9f4cfe66cd81a1a1a1a18b658b06717c6bfafafafafafafafafafafafafad4ce0fe744f31f253ddbb23ce4ddbb76440eca51e61e9c5bb059599eeca24cba2db5f09f938051abb3bc78d79e9f8b09683c06be18d642bcf4335d93fe7f62ed8415bed60bfd65842213ded991d6d9a0accb7a3468d1beb30759b89f02b0cd826c66b5e96fabc26cfb57313819e79b310810810ac1582b05ae73909f802766219c13a123a3468d1a3468d1fb13a1848fe0f3e8c1ecf67b3dadfec4f962d2a2deaf352343918bb64484d2517d3f38b848175b8b9462f549bc68696623a3468df5983ad5e1578616b7570b365ad8011adcf730a7d5bf4e79f9ba8bdaf34b5,0x1d1e7469e35e4bebeeaad7a762d925b14f07bf6c538bd71cf8e7c73e39deb3c3449fa73bef8679ce74054951f43a7fafd65b6b1e127a3c93c861f10f6a099488f5a389aea36809974fa6f950ea829475369df5fafd7ebf55a727cabcfc9727af27aca44aa747368f3a34f1f7afafbe253c6ac9f6611f8ff8852c8271d3d7d7e5641c1c1c1cfa67f35562c9da9ad83ebeb3bcb51cb0e7a268d4e94a34b6839be69b619b04dacba21ff5a5460626e0f35231ef8f7c7be3de518b9c8d1c807355ce468f24e88ca65def28377d7bf5f0dfcf0df48ca3a269c24a211ddd5df25dc1c1c1c1c1c1c18cbe34e1236cb790c30d2de403c971dfbdb67c30ed2a7c655e79ab,0xc9fae048252acf3af11d4a111d7f45640f0f0fadd6f8cb8f2c81b71b71b71b7d73bcf3cc06588514a5051c06186e707ac89659197e5f2d9d5e58f49c3804dec07c564e3d4139e798a3680ef50d1db2fb24f1451341453b40197f6a988f13e3236e8b929a2b7bd53d0d556c12d7a7b137490eaae687acb727e7aecf3af157a4e95e5bcc9b0262aa136a32830e27cc949522bfbf96f3af1e5292257d7027445a2da2688f18bfbfbfbfc7556c10a681b649c5eadbc1fb5cf3af3d79ebc9128be514501925499291a452bfbfbfbfbf5a727cabcf1e527a4893d7914c3da93604d1a4d7518404ca289f3a4aa125224db2bfbfbfbfbf5a727c80792e4e02f504e8eb,0x1e5304e70e5b349e9224f7ba8c8f8c7ebd73cf3cee7e773f3d7679d78abd3a4af9dcfb9f98276bf085210254547e28afefefefefe5b93ebbfc8f69c7c0517f344fc0b4812951d1f8a2bfbfbfbfbf96e4faefc7c48f695191f01d70241316109b02412af473688b46224d0814debfbfbfbf2dec5f54cad8a71b6496c50a61f2e3cbb522916473fcbd366dcc7c93238f8f2db2cb272dcbbababa900dd699a6d6471f3966032da28a88828bababababae6dc017a95ae5b977575756eaf15d33f9be94a9ef019be95e6f21beafe01922d80fb9807de407da407d56ba7fe7df3636ad791860547c065ef01028d68101365a39df3d46dc6dc6dc6ddea740743a2cbf2f,0x273fb5f957ab1c5f0a1816d2e42dd87ffff2b2b2a76d3997d9199569c28fa1cafb3cdd9e6ecab2dbfc9e698a16f6f039a8a861e78b0cbc2c32916459161108844221108dcf23cb6d925499291a1839a8e8f8c32fc30c13224f93e4f066850f017e79cb1455c1c000c55f8ae8739644af5a06885f3a02a2a029aa218b84331312de7285f2878787edaa412099d7c1eb14cf4c4c4c4c7b555c94e36d134d56744c4491ff285498a9315262a4fbedd624a6dfd9e2dbfafbd2c7f5feccd29dd73d6c8dfb677e4396e5ac562b13807114cd3928c5dcb72d62b158c9f9dd4ad310773d2a90c28f24eae23cd11e688ab913ac81baff77ddf7044221108844222b85fb4,0xa6b93e9fd80f19c4e87bd65b93f3d7679d78abd494af2de6f58a11254848afefe5bcebc7c4a8c95c9b0262ca53604e8e6d1168ce89a103d9ebfbfbfbfecaaba49c63ed9214d07bfd80f05498a937ae2c7aa7ece66285713dc25b3145b7bee6a7a0c9d53d3749e2e24797e5ac562b1ec9dc8ee8f7c6ffe2da5e85bb0f2fcb58ac56326eea529cf4a94f4fdf4b62e53249584b78587df77ddf7044221108844222a4e5e5294e5b749e93a4f2493d9d5311a5494a7493f64ef6787c3e1f0f87c3e1a2b0292dc0fffffffffffffe56565656565656573b9f73f865af65920923d392d7978fd3d4a7895e59659653ae7dcf946f8a28a28a05245145b7ffff959595,0x73cf366719bd7cf1e4eb9f73f866714b844232df0f277929823f87be8bfc42d0c3edbd0317d7ac75576538f9e71f32587231f8ffd41a611088442211e0aeec7f3c0ab5e90f37bdc14c58b2610e31468f87c47c091d1b95bc3af655f90325de10ce09b1f9e96f66706678fbc2f6d6dbd7679edcf3cf3b9f9dcfcdeb95cb9fccc6f7e0823fb72fcbe5bcdfe3f545061d507f0a6fa2ff10b430e807996317d7ac7555b3bf78fbd61ca046b58bae5164c593164c5937517589493ad524bae5f97e5e75efb33a7d3df1a1ac43956b7a34dd5e23ad972b787588abf2556f826c7e9b3c0b0c47f0a7f8fbc1f1afdd76798d8a9315262a4c549e229f4fa7d539e73e526b,0xc7c7dfdfdfdfdfdf8b669e3e55b100b5dfae693d58f9fd5fd3bf5f4f5f5f9cbddd25dad595ad2aaccbb32add7d7bf96addf776675b5a9255a530fe567d6edba7375bd26efefefeac7c7c7c7db172c9609540f6cfc9d393e679b45d13592ad66e67d93c38d64f5ec93f8cdeb94b4f99bd76f1b6fefe5bce7824c3aaa830f883407f061cae4187e987cda187db7a062faf58eaab7efdd16a517dcee9951bff7de32b86fefefefeff8ff7776733c0e2231efb9a9e83a606ab2606fefdfeff7fc9c83fdc44d3aa8925f7f7eff7fbfe7c47a56a4ac4ab29e9fbe904082aa21a641feff7fdfdfdfdfdfdfacb55b3eb5093d5349e49a7b3b26264ab0955d27f6d833079,0x228f228d228ab09cffc24d6b1a8736cd8b4ab14cab75629945b4ad7352e526f3d1456d4ae33333810a5f19c5b8a286c962922922629589494c4c5d5d5d4a78a4ac2a4a27d49621229898bababa951c48b896112c024a5925814944f912c324575313130dbebe24534b0495a130ff0feb72c3fc3fadc9b49b6ba67f3a1d7f4aab27afc93b31aaacb0e7a368d6adadafa928a6ec3a4dcc4c4c55babababa9bad293760d3ad2c92af5e9ebf3284f5f5f5b5ace96c9575ef67d9edbc1fb5af3d79e1aa57ae493d794c1c3fadd6e5d39571495fdfc7c7c7cabc7d494f5cd27ab67f4df4a5704e9dfdfc7c7c7cf5e2da35ada95e52c12b7259f67d7619c15c13b0d78f,0x19b3d9ecf756eaeaeaea6e3cbad964ca4aaaf3cd5ac579e6ae7c0f03f36dd468d232cc848c5b57f7e74bb22998e6398d3a104411040b2781731cc7a8f2c2bf627d8be12316da3ac4fec4c7f33d5d8145721bf3b6193791135b366ac9f375b926f20255ab5644f57f33e3f8fe786e9387391c11419471f9384f2ab097cf78e4d0bc4ca798a7c94e9990f5517c2ccd52b59947d4df6012ac532add58a65b4a6e5a15a4f456956e6655b52bccf257413852301b3e5276ac794cb7aba7afafce86d6bcf5e7af3d7d6ac5963925e6add7d7bf96add13aed779bebb188c8db56f9ad8630db66f405b2c8fd6dd55537c7f2cb2ca68ca39c618ac03c11a366ca6f29eb,0x19c3827007598507812a059c5b2cb44956add7d7bf83f0f0370e1f7e382c39e8ea35df5b66d2561d2ed6d05ce15b30842c967d7ebf5ab75757575a9ade9a9cba9c5667a351095acea12e25a69bdc5e5ce97acd9376a937ad85b0b61bdfafd7ea05959595959087d623a3468e4d055d8545722d6471b9bcd29ad9b3adade4d7842e19e1c8dea3367c6b630eca26baab4e8f3a1f7a3df3ddbb76d025d7fb1973baa41e1f0bf8b9eb61135d3bd73c9dc6f2731a353a4f77a6b27e4d7446b757d9ced3d7d7e6efd7d7d7d7d7d7d4eccd2d78cc84a27774972c5967d3acb2578b0ec99956ebebdfcb56eb0cef4fc3dcddaee7786b6cd24ac1a7d5b48227db0dcde5d4,0x4120904d7d47acba72b36921044196cead48759a43ab2a7ab1a788587f67d9f67ea72f8c66935bb77c975d964da6485f6e7bbd52b3fd3efcf7379fcf1e565672f76ce24f6291912e9044f0c6bda6a79a9e6a65a9dac2d786177acb8cc9ae4997e0cd222daf50d5d7d6adf6b07dfd6713e2e7573def706d93b662ae59313130059595959502e63988ca3468e4d055d8945722d76dd37c0ac3360d6bd6b464dd7149bdb6db4dea091907fec6531818c7c49eb394ec9a070fc74fcfe19e605ec6a763b195a343abf87f9aa0fd4bd6c426bb4eb81313579843f0b0c9325365aa4fd4d7046a96d6a5f74f9ab983f349700700784ac1d0d64f76bb5daed3b50276607,0x690235b569bcf7bde0e0e0e0e0e0e0d67a7d300c0b588c2b37f7f7f7f7f1f1f1f1f1f1fbc7cfcdfd3cb7f4e37cb74b5754ab58aea9573e99fcdb2b86868686bacb16566490c6bd237e9e607984cc4c4c4c4c4acacacaa7fc4aed76bb5da48a797ed323ecce3c9cfb3aed8b3b13e7d99c1d31312b2b2a751f43ad021d5fd19164591e6974ebd21cc3e78619082209f4fa7d956b4959f436191c5edc78b962ded1bf6c4e489a913136da64db68536fd7eb2b2b2b2b0b2b98f937c6471676d3ad1a1df5facacaca9d89c4d1e46a757e46459164798eda75a243841104fa7d3ecf5e52bba4f5cd273b6390d87aa4522f5e9c384b389d3922461c2a4a6c099129ae,0x228b988033ef38d38d3b5bf4dc734e34e34e72dcb58ac56275737f6dea7381b2019c095f7af7552bf8dde48b6026f3009de404ed2026d584b3636ad739f3703a3f5ceab852ffc102026d5de575b3d2291b3e287496dd229225ebe7d69e8afefe3e3e3c622ea7ad82575403dd74a295b5495fdfc7c7c7cab624ad9a4a59a7bdfa7afafce873d9f3e99fcdb61fca9b4dc5376d926efefefeac7c7c7c7cdcf249bb6693630f4ebbcf6c6167f5af4ab2cd0626ebb261fd5aa6b7cd6cc320481ad7ad68cab3c7cfc9d3b57f7ebfcdc1c1c1c18d38d38d38d3c1c1c1c1cf0e527e9973f3bf3bf3bf3dfdfc7c7c7b58fe93dae46b56c5efd3ded6a6f7f7f1f1f1f3d214,0x563aa7b7a93a2f1aeba06c6fffffff8af1f4fa7d3ec987fed54b54d1382779d5d8def27b8a142b76b5753d56934579ce92a8762f43a7ab5d48679c81b71b71b71b7766bb35d9aecddc61b745fa215a68dba1e86aaadefa1df38bbaeb7a3ddf76f9b33d823d511645916b7fb128f8ab779e79bb57b8c19c8a8332df1ef8f796f89a288d647ee1a55211d0d561aad28c5c8fc3e1f0f87c3e1f0c6612a7077b644cbd701861ab7c37f3fc77c7ebade8f7aefbb7ebade8d1dd643a23e88f223e88ef9addf88ccabab736fcced5d788671820ca3a768757911ddbe336351adbcb8f2ed48a4792f259659653b1f3848e91d23a4e5b96b158ac467f7822d80caac026ed,0x4546d3604ede21fb51782771b3858774cdfdb7f6dd337d1a5dc974df18a3bd2332fd87f67d9f6787990f7f7f7f7f7f7e81408542bc06dc6dddcaeebc51781c05777157e2b8738618eb3f83e34070b7e81f84bc22bfbf0a9d5dd9d5ddeeef7f3be3bf3bdc55b81dccdfdf8577a508eeeb745055bbbdc0f6cfaf145145145c6f1451451266fedbfb6e99bd434a508ef49d2590ec608769aecbdf285498a9315262a4fbedd627a6dea8b6febef437ebf5bdd6cd3c309180e20e468d1f52356ef9a23cced5d79d4651d604e074eaf276e6ba5d8e4900fe90cf39036e36f75cf8d6c61dc54d76d4ad0f435556f7d70276a57018e9b3679cf2081d3fffff2df029dbe4,0x35e4c50a93abe9cab89cd13d7bac95dea31c31c31c31cf504824e828876dffffe5bdea904824139e7bed3ae8a35aaf27aada62fdff641fed285498a937ae0ceeadf37da9495df73539ceeb829c8b890e5b96b158ac67fd2128f3bb78eae5b96b158ac64e94a3b9352d1084fdf658b958938c2ef858659393142850a939794a5083593092e32476d4e90e1f0f87c3e1f0f87cd2f34bb4ea8b6b3d0ceef8cfd6c8fc32f172f25aeff1faf2cb2cb2d0a8f691d1a3468eea8d59dcd2f30cd614e12b9dc0f8cdb943b7946309db78782394a4591d19045fe06600e30c30db8dbbd78629d6fdbf86e37766bb37853ae2ae0ddc61b77a9c53b809edbc074d69ae5bdcd,0x72b837371bdf8328fedbfbf8f8f8fddfe41de1483838383833b69d7910ebfbf8f8f8f3a95a7570bdef07070707070707bb2c0302f1a32efefefefefe3e3e3e3e3e3f7f52b4eaad9cb096748ebaabcd482c98b262c98b26ea2eb141275bc49b661dfdfdf8cfc7c7c7c7ef4fa7be3435887d655a346b669ee56f0eaefbd9d4653269b3c0b162d5be09b13ca78d1f784ffbf4956d48ed4ff6d85949ff3848e91d23a597e5f2b2b2bc1972e27bb2f7bc09b77cbf2fcbe565656565654a93ab790cd5fafafafafafafadd96018177d1877aa8be169527556f76f7758aa6ffb44f13c6c5498a9315262a4ffbfeffbfec4f13e7bacfffff9f4fa7d93907fb13c4faf75,0x3f5bfbcf0b0ef7f7f7f7f7e150acad4c4a949c3b6ded4b72872c259d23b6fa834efefefefefdf408542afef8156bd21e6f6ccc0a62c593087189c8d1e04d3a15315ae56f0ea5aafb38901a69933d702c58b0c19a969c086d194b6b1f785ef3783fe25f5f5f5f433819e7f091d23b89797e5bfdfeffe123a5c4f719c3bf97e5bfdfeffde96a52c4def525bb4de43357ebebebebebebeb718338587796f09de5bd4e4a9a9cdf97a52dc26f145144b1576c15600d8db8c369436363636363637bddaed76bb0df036208836eb75bb7cae27bede1dc41106dd6eb76f3a91f7bb55b9b7e6da94c3bcb7c7be39d79bf86d87791cfeef9d2df6e0f17b46dc6dc6dc6dec2,0x1d7679c8671298530a5b94f3495f94922fd00d0c3a1eb1d50c5f79a2ed268ca864a3f83b01f74d0a7ef29836836dfdfdfdf8dc6f61654823483bc1c1c1c1ede36dfdf85784c3be090707070707bede1defefc2bbd2f4eae12e10ebe6876f07070707070707bb2f85877bfbfbfbfbf0a8577f52f4eaadef239fddf3a5bedf7de32b86fefefefeff8810a8579be071118f7dcd4e74eb7c5275bfbf0ac9c83fdc46aa2604d34d5fdf8564fa97065ba4b64be49119fbec47c0aa88034efefefefefc2a159e9f3bb934926531c23bcb83981e46dc6dc6e37fafafafaf3c79dc61b7c5be52f7f7e15957fc9de6ad8b3bcf0ef7f7e153a9721d7b9385ef7fafafafafafa,0x15938d35af5cf3ce7599d6677acf0ed27e9973f3bf3bf3bf3844232de5d17f19c1c6761e2b2f58f42c8c5f79a2eb40df5fc3c3eea271ca885f5f5f5f58e7c73e39f1b5af3d79ebcf5f2784e74e74e74fffffdd5d5d4f5e4d653fd7d7d7d7d7d7d1cc3380e04ec275545fac73f3bf3c8e58585858ffffeeaeae8ee33f16b2c70e58ad9daecf3da91da9fedb0b293fe4b5d9e72db2bfa92cd79ae5b94f44987245fa01a18743d63aa18bef556fd572a8fd1c3f6d5551545515ff81feff79bf83300de79e63636363636f51b1b1b1b1b1b1bcdea37c0dcc298527e571ad8c3bf49aeca06861d0f58ea864b6a5681afde53da0e21f3a94f6dea0ff893d467032489,0x3ad2d792af274e4b3343fd72b616c2d8c9cbf2fcbc0ab158ac56321afdea26e75c9bb4351f363a95d1a2705b505becbaa8a65ef0a4f4cd32e757da7ad3a58ad26c805901b1982f9eaddc2c06920fe90d277de4ef9f7fbeabdf46c19aeddbbdf68675f36b29d726ed0b4cb90fd7aa6bc36b2b39320185edea170c1b3910df35ae402c805aca06d03681b40db6ea12f4a5b334bd66362871cd0af424b16087decde736326f232496704b9d48b31851f2b4d2c2c33961616c53a3bcb031892016402d651a3468d13689b6dc3e1f0f87c3e1f0e8f937526b33ceb4330e1bcf5736aac598192aace1d5d39d5d3d39bc58936b27aa48dba9c69ad7a95a89d799ab9bad,0xc8ed3e5f397bb76eff62789e27b521135baede5eeff75553a885f048eab2b30bdd9d093e2e46b2215b02df6b05feb2ca12d0978aeaf2cb2cb2db0d686b39ad936366dd5593bfad214482bf37b6647544e5595995ceb673a58b52acfa68f351e6663514bc2560f596509684ad5f035af427019c07acb162cbad5bb4d9c29b6108592c593f135b76bb5daede431085d4b3113aed6bf5a73a4b1624dddaed76bb5daed7669707fa5f6318fdfa649ff0cbaa4de1b5cde7abec763b1d89b756a45bd39cb3d4d1046a378e8ed5efd3546356ddb6a030c9325ed2f6926488b12ef566063145136c6a65ccd48c1b3990df351aae8d10b59d439e4514d297422f2e61205,0x190f6d6741f7fdb6459164591f3c7944f2a52e93ad3750626f4f5f5f9d0f6d85e74f3ccdacc1a9259fb55919be6ab3b0cd835af5ad1957b243fd9b45fed3ef3db1853b6f926fdfa3be3137aecf31b1982d916459118783135c95e7f5f7d5285eeddca9eead9a7d539e79b594ead652727a6b27b502b5e53f40787e20a61f93a7afaf6e873d853e99fccdac59fb5591ab3f3559d84e04e09b5921fecd9d3991ebeb3bcb51cb0e7a68874e94b94b6f7dd0c559f6e2c6d2291feffbfeffbc5caeb97a1e9ca189c7370aea3797e5eb158ac654f94e949c298192c724884ad62b8686869415997a1c8f814e8de7796a3961cf7b59df5ab282c0780ff98ddd2e4b98f8,0x6acfdf78ca043c4db07fcc6ee972581c4463937702698cd2fec4f13c4fc97daed4a93937a6a2850a18d64769e03a34415564c0df14c0acacc2f766da4f8dd3241d60f3a1cf76bb5daed3f1e64b36e6d66124969a10976ab54d6f9a6f4c87b7ad7ad68c9b9fc937caba517f81ef3db1859fd70126fdfa3be31368be4bfc0ffd8eabdfefc0829ba6e053897c209c5763d86ad8ec708a355094d7697ae7a902b500d34c94d96a93f533f51aa5b5a8603e31e21e1e1e0eb0795976bb5daed3f1e64b36ed965da6f9aae97cedbaab0e9fe87734f2ae9e0ebb75f59de783961cf4d91a9d297696def1831360eb00dcd8da50d8d8d8dc966dacdb6de68523236d5be6b6,0x189f6261e48a62602b5baf17d22f261c4b8495fd5eea7127b0e24abd1147363d085b4b262c98b262c9ac2ca38b70eea1c9c072730a5bd63bd8cda7c7d411a1ae62ed8af69d85d0e4d69afeefbbee9e9ca1d3bcae8f5759747f1601b2c98b0da50d8d8d8da62c593750e46d020bded37ac77b192da94ae1b05ec6a75ea158df074c2985545515426caf2bad522bacb23f8b02b2c98b262dc26212b19c0c38b163b176c069f69361eb1dec6486fe25e094bdb5006fb65b158ce0ecd79aea8aa2a83a9c21d8590ef2b862bacaa3ff5f5f5f5f5e56585143c48a28bcc966dc967ed5fa9be69b90f6f5af5ad193721fecdfefd7d7d7d79e3ca274dd0edc14eb4dc418,0x1ea1f8368fc5f5fa857b1cc814735dcf240a2835debe7da9e8bebf50af6718c09c6bf1e4604e35bafe7364508679c82c98b262c98b26766bb35d9aecd4c58b26ea3442c4d1145f5fafd7b3c810af676245268313779e79bb5668c770910dc8e8ec61a993162c58b264c97c7e4523411a1a1a21d80f0f0f217b1ac84acb262c98b262c9884ae287a988d224c58b26ea12c096c296f58ef63369f12d036c4b83c8971457f7f7e817d0215ecbdc8444bc0a8f824ed71d7f7e154cb0b1e4baa6460aeb308fd9e810a856b787f67d78a2af88122882b5c0f6cfaf1440ae0c3e8c35c2a15957ea1f8348fc53130153eb99069201339a39aee641a724022073922835ecf,0x32384384387c3e1f0f87c3e182f4934e275f027ef9de364c6a98d11db0fb6e83096844221108845feff7fbfdfeff9e4927b9438ef1423ba13f42541fa12ac262623e3e3e7b139a8845bf9af02f5594f2c738df34be48716ec262623e3e3e72745de9a88fe9b389a484acb262c98b262c9884ae287e98c92238b163ba84b025b0a5bd63bd8cda7c21204856cb66074ea0e88ec628768bd17f77ddf71d4ed0ec5e87795d1eaeb328fbd522917af4e1f262e4e9c9128bf403430e87ac754317de6840d539e72e9cb16a4b35e6b96e53d5258ad00a53afe1e1f75503c63ebebebe902150af67d62ebc55f142570ad7fafafafafafafaaf1440ae0c4e8c35c2a15957,0x9a6d5edededecd4f5cf3d34113038413037f7f2da61a2a3675a1ba5de68477a4dec463c43c3c3c1b41b6b7674336f0cbafb6bede1ae810aedaf070707070707075d97c2c35c2a15957db83838383dbc6d3d9ec2a32bc82465e024aefd7948647f25a4abc1c1c1c1c5c6d3d9ed02158a30a32ee1a578a28a265b0d7a24930931da592406d06dc73e39f1f0d6bcf5e7db9eb977d7d7d7d7d7d7d57e4fc2c35eaa2fadfab3a9f6f13f97e5bfdfeff9ebc9ab7b3b7b3d5fafafafadbc6df2fcb7fbfdff3d76b5fd5e33a4fe9edc25794c14c7492e1f0f87c3e1f0f87c3e1c5145145101228a6262626262623e3e3e3e3e3e3e3e53c8e2470870145145145101228a2,0xfd57e79e161af2f38ebe3f32ae5adf088a0e245144107b3dc7c7c7f973e5cd77c23810f844823ebebebebcf1e4f67b8f8f8ff34f52bedca49b6bfabc6648ca9eca096e5198e7cf51818389b67b3d9ecf67b7e3e3e3e3e3e3e3d99812d6afcc979a698b164c5ae877bc6600d34c98b162c5b83e3518f35b2d96c3bcdec2020202020202020224ba6a7892d0ca2940ef329de73024977325df06b81b6fefefeff6f0cbaa6bede1afd95f6f67d7d7d7d7d7d7d5765f0b0d70a85655f47d7d7d7d6de36dfdf857b2bb2ebbf5e52151fc9c92aef5f03db6fefc2bd9c76f1af95c6b75fd30d3d64d1179a77f7f7f7f7fe408542ab4f02ecd766ed92f34e4f45e1eea0,0x1db8b1b15262a4c5498a933b5bb85959241ea07eb0fee3fd920f46c77750fcefcf3130ff7fbfe4df774a417e41feeea373130ff7fbfe4fcee95775cf4e4ee67907286c1ff12efbfa8107530cc3927ffb2c40107bfd89e27c86f89797e5dbadd6e02bba4ee95c21be06fcbf2edd6eb70c3baec23ba5355262a63d4b3a9200d806c5498a9315c49f7dfd07eb0fee3fd96201d52b2bfd89e27ce37c4e7b3dcacacac9beee95c2c08970b6f0367b3dcacacacaf9dc31dd739393cc44c78938398010118b6670cb1bebf9e166040457fafafafafafa])) (by decide +kernel)) (f9 n34d9_1 (G 1657 n34g (Y n34j 991 2048 [0x40615d3cef3855551f88c236370946a7df7df7df7df7df0180c2b6bba81268f555831352ec36b51eaaaaaaaaaaa97dad7bdf9a8aa2889a2689a268968c9932bec5ed99ebec87d76b59aafbefbf6b69993264ca8aa2abcdf56a3517dbedf6cb6b57ad6af168c99e6f88d46a2fb7dbed529dad23afb5ae826bd32939012af35154511344d1344d12d193266d0836859f6875d9abb5ad6b5a46e592c964b351a8928944a566caca76ed884dd1a1a1a1aa8d44944a25272990868a21e1abc4d64c59e4a7e5c8b510d25ae7a7c9f7d7ebaf1933cd5cb49577edfae7b9ee755e519567b257d7b9bee4e594f3dfb7eb9ee7b9c7eaa093377134f936b8895664a71fa55,0x18b4694e30c30c30cfabeafab3dadb3b3e6f8c371cc57f873efbefbefbefbed6b5ad6b5a5eb596c61b8beafa9532a654e1aa49e6fbf7893cdf7ed66b6d0a62472391c8e472391c310f0f840160b0582c160bc0f03c0f030c50745e3d0cfbf9853c5fea75dbce26df2fa673efbefbefa1f5befd9aafbefbefbefe524e514befbf0827844c26131111111113df7c160b9fb03fbf9c5cdf7f06a79aa0fb3b21e1f79a9cf575ee4d70d0d02c173f6070f31f9f7df4f8fd4d74cf5a04c323bce15478889a3f379e8e14fbef3af0a32679c1d4e614f30180e4779c2a80a6ac1699ee9b6034d1c46b47e60301c8ef38551eaab9f57153d4cb4f56513cdf7df7dfe80603,0x916c9cdf7dfb19ccf0b33c2f5908fbe090864c9fc4b33cbd210bd33af85d28f36f3617e7213284e6f82bf2fd73dcf73c2f9d82c5c5f44e7d3e0939be0afcbf5cf73dcf0b7df0b33139052178aef137e6398e627f728ad8c366a4addef14920def66cfbdd0faef7b36edad6b5ad661b5ad6b5ad6b5b3d7bdef7bdef7bdef7e3feb7feb7ffc7ffcf94f0030180c060301e0781e0781c1d90ed6759d6759d6759d67e6fb6efbefe674e664f34acff9df225b37ffe1716f799f9a733c4150be6fbefbefbe768686bc1aaf0b330c2c4162a0a96c8cf6124e114aa1669806039fb034fcc7e7df7e605d7f888888888d02229cec06039fb030f3f3c96f2252f5fb89b09,0x1ca546a24a251293964b23435bf93a34cf4f70f0d546a24a251283c1e89b498b4a94f4a45c5c5c5c5c582d3399e1667875908d5d29171717167f68b87de82483c3e8a1f7fdff793ef6ae16fde27d46a2dfb7edfc2011717bf9097952090951a8b7edfb7f0d40485c84c23434a45c5c5c5c5c582d3399e166785eb211954a45c5c5c59fc42649482483c3830b3399e1630df391b94f9c840582f7bbddec2e20b1058b8bdfc987de82483c3820b05ef77bbd0b4fd31893989371d215a148b64e6fbeffdfba7a642737df7df7df7df7df7dfd3af528f36f36afce4265084cdfb7eb9ee7b9d5e6bebd1717d136bcdf7dfdfb7eb9ee7b9d57df566ca666a72126d2255,0x18b3f89878702483c3830b3399e17c3e1fce426520c1213a30ecec2e7da5f0b1717bf930f0e049078707a30ecec2ea1a5f87059a09c8a90b4a45c5c582426bfbcb921c1d60909660e535d29171717167f10993520c1824269f2a51e6de6d5f9c84ca109942a13edf6fb567ca55cd29562e2f7f261e1c0920f0e0d0a84fb7dbed5a8298c69cc69b9695667a722255a522e2e2e2e2e2c1b99cce14670ad64232a948b8b8b8b3f89878702483c3830b3399e174a5417e7213284202c16dfb7edfc2e7c25f0b555bf92ecf077f210160b6fdbf6fe17d73a3dc94d1e67268e16948b8b8b0484fbf74f4c126be54a45c5c5c59fc4264a49084efd8ff9948aca7ca109d,0x8c321e2d6d6f3b36e7df7df7df7df7df186186186186186186e3bf9097d920909ddfdbf8a99532a74fb59adb4c988a651a3d5566d4d1c1210841b846e143f4e55ef6734fbefbefbefbfb5b5475d867af7ca13455fcbf82b6b13b7eef7bdef7bdef7bad56c61862109b55fd7f43f4e55ef67346f5fd7fe2bbc4fe2132aa41213315fe26b5ad6b5ad6b6f7bdef7bdef7bdeeb74a45c5c5c5c5c583afef2e487075824259b2a948b8b8b8b3f898791c1241e1e4fecea51e6de6e744ca659d94249ab3b7edfae7b9ee79d3f12fce8b8be8817a0b7b133a0c12059dbf6fd73dcf73ab5112fdcc4ab34539192ad2917171717171642747a287075824259b2a948b8b8b,0x51c8e4723a1d9dcee74291c8e4723a0e20a73aa60e1d9d0a18688eb3141f461d9d0a8a42262ce49aaae9f827a83e8c3b3bbdea3227aba49ea7acc2461861861a1c45b])) (by decide +kernel)))
  have e9:278 = n34d9.length:=by decide +kernel
  have f10:=S n34cfg (nx:=n34x9) q9 e9 rfl
  have q10:L n34T 10 n34d10:=(f10 n34d10 (G 1657 n34g (Y n34j 991 2048 [0xf8d417dbedf6fb7df3b3b3b3b3e73193ce6a60ccd4f3aff032b93cc86a0cb54f3de783f0b87c3a535c5e982cae1f0e0f46b0787b3d3e5f0a2d5c3d9b7f81b35727e4f7dbedf6abfe4ab0212af0f87664b3c9f93df6fb7daaffd263571ac014aaf9bb1ac044c004abf0b87c3e18323b7f817dbedf6fb7dab660cd64c054eaf419ba980c9aff036766acaf4c024ad4c1968980699e7831716518bb3b3b3b3b3e1f0ecc96723bcf67c3e1d992cf7edfa4779eccea6c3551abf04f0f8787b32f7836767bf6fd23bcf67c35a1a97f846b753da9c8d5f727e170f87c306472f782f3bcef3d98335d29fe7be9066e273fdbcf0663a5f8a46a60ccc4bf24cf3c1b3b3b3,0x10a0539b0d61ca79efdbf4fd81aba9d7e19a5585a9858986e915eab37d2f2a1c2428140a0539d9f3d5ef39d29e766acfd81e06ad9af8743b4f39fa1b2559569868983495f2d930d5306d2bde519e70ecee773bccc997dfceaf2885029ccc6b0a93cd7e5fa1d9d28c1d49984a90a0539d0d653bcd7e5fa1d9d28c214c204c1f4aa7798a74eb3079307130a130892f2828140a73b3e6f7d3ce74279d9afcee773b66be1ca9d5f30d309930652be672613a60da57c3853a75907983cca31767cc9cf87c3c3f3f1a836766fb7df3b3e1f0e0f46b0787e793f27bedf6fbb381a97e092787c3e64e793f27bedf6fbb381e97e08a60726062609a60827e170f87c30647,0x179ca30c130bd30b931913145f4c5e4f0f87067538c49830180e4779c7e8b2983a98c098b898b091a2d27e170f87c38b0f3538a75a630a6ce291de70180c06030180e47b38a7e8be98bc9874644c5275316d3109314b84c5d4c444c5c3e1c3b3b9dce94787c38381898a498387674a230d13e6ec6b155314182c170ececfcb70b530b131512b71313c3e1c1ed4e28a60c160b87674a31213071313d312d311d31193115314d2b712931253f0b87c3e1c5871a9c53a93141367143b3a0b0582c160b05c3ace299e97a9c194c5379313931113143a29a629fa252624a5e519e7cb972e464cbefe9d79e519579ab0e92aefdbf4fd81ab0c130bd30b930ed2be1b255,0x10ae1f0e0dffa640260c160b91de70a8b29d4ec7e4c7c4d1eaab86b47830582e4779c2a10a610260fa641a68f1ed239ba3c484d1e3ba7e170f87c3eb0e435ea76a63fa6cfa91de70582c160b0582c2acfa8747b48e6e4fa64f263ca63c262127a9e899a0990498fa98d69ea1d20d3d05029cb972e4140a47a072639a63da7c9e554ac7958e4954160b7dbedf6ac584ab1c12ad5575753ea3c0b05bedf6fb568f0793478da988e988c988a955ed1e57aabca0a05029d47a3cb53d73b131c5366abedf6fb0582c160b0582c0767d4b74c6e4c1a4f538131bd31ad3d4fd2bd561cabdeb87c391de779de728f0f8707035318d30723bce5118689ff262830180e47,0x32a13070ece94787c383802994e9837d5f587674a317130cd35ef9409e1f0e0c46b299306fabeb0ece9463da473629d3accaa4ca94ca34c6d4c4b4ca24c904f0f87c3e1e1f79ebcf9de994a9c3e773b9d28946478f691cdc764c754c444c434cd44ca14ce6e47261c29d3acf0f87cb972e5c3e1c1c104c984c1e9f2f845128ab070012ac9b4c974aa0301cfd81ab16922bd564d264a255e1f0e0df7264b260c06039fb03563ba6112649a6482657aac4a4c494c9c4c994c914c8d4fc29189e1f0f87c3570f3cfd73b93255366a80c06030180f03c0f035645a645260da559c2992499cdaafb95eab0e89498929e1f0e4779de779c2b87c38381e990298391de7,0x1ea41a7a54ef3954995299469ea27a7a92690a0521d9dcee742828148382699aa9838767429e505028145bb3ea05a7bfd3c53d61c06030180c079dcee75f71092b70f530f1339d2b73493345230d14044c5060301c3b3a1514374c52e9314d30e8aaaba91af5060301c3b3a15d4284f52892abd7df4abdea29a62938993299229e1f0f972e5cb87c3838249980983d3e5f08a251560d597e9577edfa7ec0d58be98bc986c956612660a65e27e170f87c3570f5fed73c132f9366acfd81e06ad9ab23c5f4c5e4cfd0d92af0f8706fc132f5307bf6fd3f606ac7c4c254cbb4ca04ab13132e92ac6b4ab15d3f539a6997299cdabc3e1c3b3b9dce94787c3838229,0x6cc9660301bcef3c624c394ce64cbd4d5541e1f0e5efc3e1c060391de70aea53bd4a64f51453d4964dc21b9c3b3b9dcef3b8481a0681add9f3830982e982c9e73cd3141d9ce54f3a8d46a351a8e773b9d289932fbf9d5e5187699f97ad8c34084adf3a8d461d9d28c644c8eb71912b70ed2be612660a65e250340f9a8d673279d46a30ece94642a642260ca57ce74af95a995898fc9b57be38262a25b26932512f2aae70ecee773a14140a0502938d2f2a71268f67ce0aa79cf24f567cc06030180c079dcee7428c997dfceaf0a54ec39785029cdc6b3913cc0603876742a332632a60d279ce74f398a998898c097e5da6aaba2ff75cc0603876742a41a647,0x7999330787c3f8d60f0fcde75f67c3e1c6a4c694eaf79cf34f399699949e64e60301c8ef3d9c634999809e1f0e44a64425efa419e490659a65926cc9660301c8ef3d9c814da542639a629266aa64c25e50502814a522e2dbfcfb0406030180c060379de779de7b3b3b3b3b3b30a05220a620266a60cf348336d33693664b391de7b318683c3e1dbfd0787b30180e4779ece287498a5fa4281490e990c91a9833c520cb14cb04d992cc060391de7b3900985499c8994e98e498aa96c9b4c974bca0a050294a45c597be470406030180c060379de779de7b3b3b3205050290fd30f9243506792419b299b09b3259c8ef385050291a1319d2b53ea78a7a99299909,0x3f0b87c3e1f0e0f0f87f1ae1c06030180c060379de779de7b3b3e64])) (by decide +kernel))
  have e10:18 = n34d10.length:=by decide +kernel
  have f11:=S n34cfg (nx:=n34x10) q10 e10 rfl
  have q11:L n34T 11 n34d11:=(f11 n34d11 (U 1024 204 [0xb1ac6b1ac62d8b62d8b62d8b62db9bb1ac6b1ac694fe1fc2532d8b62db9bb1ac6b1ac694fe0fbe537a9ea2d8b62db9bf97e3fb7eab1ac6b1ac694fdffba537a9ea2d8b62db9bf9fe2fb3e9f9be4fafe8]) (by decide +kernel))
  exact AF n34B q11 (by decide +kernel)
def U0:=0x5f4e5c4c5b4ab8a8
theorem B0:baseOK U0 n34R [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,1,17),(5,2,34)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0:LowN true n34R U0 12 :=
  CF (show Au true n34R U0 (0xffffffffffffffff,12,[0,1,2,3,4,5],true) from mkMap (m:=0xda9653) n34B n34L (by decide +kernel))

def raw:Nat:=6867527964805478568
def wit:Circuit:=⟨[⟨.and,[4,2]⟩,⟨.or,[6,5]⟩,⟨.and,[7,0]⟩,⟨.not,[1]⟩,⟨.or,[4,1]⟩,⟨.and,[8,2]⟩,⟨.or,[10,2]⟩,⟨.and,[9,3]⟩,⟨.and,[7,1]⟩,⟨.or,[14,0]⟩,⟨.or,[15,13]⟩,⟨.not,[11]⟩,⟨.and,[17,12]⟩,⟨.and,[18,16]⟩],19⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 14 :=
  ⟨wit,legal,by decide,CY legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):14 ≤ t:=by
  by_contra! hlt
  exact BT (T:=raw) (Tp:=U0) (V:=14) (p0:=12) (p1:=14) (p2:=15) (p3:=31)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_127851__k14

theorem PEqualNP.Outside.V_meta_127851__k14 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867527964805478568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867527964805478568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127851__k14.upper, PEqualNP.Outside.V_meta_127851__k14.lower⟩
