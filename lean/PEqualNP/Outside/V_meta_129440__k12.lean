import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129440__k12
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
theorem hh8 {u d} (h:allowed u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h:allowed u d) (a b:Sig):bin d a b = bin (flipOp d) b a:=by
  rcases hh8 h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bin,flipOp,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem hh7d {u d} (h:allowed u d):allowed u (flipOp d) ∧ flipOp (flipOp d) = d:=by
  rcases hh8 h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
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
private lemma hh3e {u target k S} (h:Live u target k S):∀ a ∈ S,proper a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma hh5f {u target k S} (h:Live u target k S):S.card ≤ k + 1:=by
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
theorem hh83 (a:Sig):nrm false a = a:=rfl
theorem nrm_bit (a:Sig):bit 0 (nrm true a) = false:=by
  cases h:bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a:Sig} (h:bit 0 a = false):nrm u a = a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a:Sig):neg (neg a) = a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a:Sig):nrm true (neg a) = nrm true a:=by
  cases h:bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem hh75 {a:Sig} (h:proper (neg a)):proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem hh76 {u} {a:Sig} (h:proper (nrm u a)):proper a:=by
  unfold nrm at h
  split at h
  · exact hh75 h
  · exact h
def prime (d:Bool) (a b:Sig):=if d then a ||| b else a &&& b
theorem hh21 (i) (d:Bool) (a b:Sig):bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem hh84 (d:Bool) (a b:Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [nrm,hh21,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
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
def hha (w:List Sig) (v:Sig):Prop:=v ∈ w ∨ ¬proper v
def Repr (u:Bool) (w:List Sig) (v:Sig):Prop:=hha w (nrm u v)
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
private lemma hh2c {w:List Sig} {a:Sig} (h:hha w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def witness (u:Bool) (w:List Sig) (z:Sig):Prop :=
  ∃ d a b,allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d:Nat) (hd:allowed u d) (ha:hha w a) (hb:hha w b)
    (no:u = true → a ≠ one ∧ b ≠ one) :
    hha w (bin d a b) ∨ witness u w (bin d a b):=by
  have rz:hha w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:hha w one:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=bin_laws b
  by_cases he:a = b
  · subst b
    left
    rcases hh8 hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases hh2c ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases hh8 hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases hh2c hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases hh8 hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem hh40 (a:Sig):nrm true a ≠ one:=by
  intro h
  have:=nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem hh64 {u w a b} (d:Bool) (ha:Repr u w a) (hb:Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)):=by
  cases u
  · have e:prime d a b = bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold Repr
    simp only [hh83] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=hh84 d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨hh40 a,hh40 b⟩)
theorem hh1f {u w} {v:Sig} (h:v = zero ∨ v = one):Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=hh76 hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w:List Sig) (i:Nat):Repr u (w.map (nrm u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact hh1f (Or.inl rfl)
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
      cases d <;> [simp only [ite_false,Bool.false_eq_true,hh21,bit_one,Bool.and_true]; simp only [ite_true,hh21,bit_zero,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (hh1f (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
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
          exact hh64 d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact hh1f (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l=>exact repr_neg (get_rep w i)
private lemma hh65 {u target} {w:List Sig} {z:Sig} {k S c} (h:Live u target k S)
    (hz:hha w z ∨ (c = 1 ∧ witness u w z)) (sub:∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=hh3e h z hm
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
    have rep':hha (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=hh65 ht rep' hs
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
      rw [hh21]; exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [hh21]; exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l=>exact bit_neg _ _
private lemma hh5b (gs:List Gate) (i) (w:List Sig)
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
def hh2 {R} (u:Bool) (pool:List (Wire R)) (v:Wire R):Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u:Bool) (pool xs:List (Wire R)) := ∀ a ∈ xs,hh2 u pool a
def Reach {R} (u:Bool) (roots:List (Wire R)):Nat → List (Wire R) → Prop
  | 0,b=>b = roots
  | p + 1,c => ∃ (op:Bool) (bank:List (Wire R)) (a b:Wire R),Reach u roots p bank ∧ hh2 u bank a ∧
      hh2 u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots:List (Wire R)}:Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots:List (Wire R)} {p bank a b} (op:Bool) (h:Reach u roots p bank)
    (ha:hh2 u bank a) (hb:hh2 u bank b):Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots:List (Wire R)} {motive:∀ p bank,Reach u roots p bank → Prop}
    (start:motive 0 roots Reach.start)
    (two:∀ {p bank a b} (op:Bool) (h:Reach u roots p bank) (ha:hh2 u bank a)
      (hb:hh2 u bank b),motive p bank h →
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
theorem hh27 {R} (a:Wire R) (xs):mass (a :: xs) = cost a + mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem hh61 {R} (a:Wire R) (xs) (k:Bool):mass xs ≤ mass (kept k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem hh1a {R} {a:Wire R} (h:Constant a):Constant (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a:Wire R):inv (inv a) = a:=by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a:Wire R):cost (inv a) = cost a:=by
  have:Constant (inv a) ↔ Constant a:=⟨fun h=>inv_inv' a ▸ hh1a h,hh1a⟩
  by_cases h:Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x=>h (this.mp x),ite_false]
theorem hh18 {R u} {bank:List (Wire R)} {a} (hu:u = true) (h:hh2 u bank a):hh2 u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (hh1a h))
  · exact Or.inl h
theorem hh4d {R} {a b:Wire R} (op) (h:Constant a) (g:Constant b):Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem hh4f {R u} (op) {a b:Wire R} {bank}
    (h:Constant a ∨ Constant b) (ha:hh2 u bank a) (hb:hh2 u bank b):hh2 u bank (combine op a b):=by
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
theorem hhf {R u} {bank v} (w:Wire R) (h:hh2 u bank v):hh2 u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem hh70 {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
    (ha:hh2 u bank a) (hb:hh2 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh2 u next (combine op a b) ∧
      (∀ v,hh2 u bank v → hh2 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
  classical
  by_cases c:Constant a ∨ Constant b
  · refine ⟨p,bank,hp,hh4f op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:Constant a <;> by_cases cb:Constant b
    · simp only [cost,ca,cb,hh4d op ca cb,ite_true]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca:¬Constant a:=fun h=>c (Or.inl h)
    have cb:¬Constant b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>hhf _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem hh4e {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:hh2 u bank a) (hb:hh2 u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ hh2 u bank x ∧ hh2 u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,hh18 hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,hh18 hu ha,hb,cost_inv a,rfl⟩
theorem hh69 {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:hh2 u bank a) (hb:hh2 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh2 u next (comb d a b) ∧
      (∀ v,hh2 u bank v → hh2 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=hh4e hd ha hb
  rw [e,← cx,← cy]
  exact hh70 roots op hp hx hy
theorem mem_kept {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ kept k a xs):x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem hh3d {R u} {goal:Wire R} (nc:¬Constant goal) {s ws}
    (h:Run u goal s ws) (roots:List (Wire R)) {p bank}
    (hp:Reach u roots p bank) (hs:supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ hh2 u next goal ∧ q + mass ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p bank with
  | stop=>exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,nc,ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub:supply u bank _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=hh69 roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=hh61 a (kept kb b rest) ka
    have hlen' := hh61 b rest kb
    rw [hh27] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [hh27,hh27]
    omega
def observe (a:Sig):Wire Row:=fun r=>bit r a
def table (f:Wire Row):Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem hh13 (f:Wire Row) (r:Row):bit r (table f) = f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem hh20 (v:Sig):table (observe v) = v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact hh13 (observe v) ⟨j,hj⟩
theorem hh54 (f:Wire Row):observe (table f) = f:=by funext r; exact hh13 f r
theorem obs_neg (a:Sig):observe (neg a) = inv (observe a):=by funext r; exact bit_neg _ _
theorem obs_bin (d:Nat) (a b:Sig):observe (bin d a b) = comb d (observe a) (observe b):=by
  funext r; simp only [observe,bit_bin,comb]; split_ifs <;> rfl
theorem map_kept {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (kept d a l).map f = kept d (f a) (l.map f):=by cases d <;> rfl
theorem kept_nd {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l) : (kept k a l).Nodup:=by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem kept_fin (k:Bool) (a:Sig) (l:List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k; rfl; exact List.toFinset_cons ..
private lemma hh1c (a b:Sig) (U:Finset Sig) :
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
      exact hh1c a b U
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
theorem hh86 (f:Wire Row):table (inv f) = neg (table f):=by
  rw [← hh20 (neg (table f)),obs_neg,hh54]
theorem hh6d (d:Bool) (f g:Wire Row):table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [hh13,hh21,hh13,hh13]; cases d <;> rfl
theorem hh1d {u} {bank:List (Wire Row)} {a} (h:hh2 u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply hh1f
    cases b
    · exact Or.inl (bit_ext fun i=>(hh13 _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(hh13 _ i).trans (bit_one i).symm)
  · have:=hh86 a
    refine Or.inl ?_
    rw [← nrm_neg,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem hh49 {u} {roots:List (Wire Row)} {p bank}
    (h:Reach u roots p bank) {T k S} (run:Live u T k S)
    (sub:∀ a ∈ S,a ∈ (bank.map table).map (nrm u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (roots.map table).map (nrm u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,hh6d] at sub
    have rep:=hh64 d (hh1d ha) (hh1d hb)
    obtain ⟨k',S',hk,run',sub'⟩:=hh65 (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def hhc (a:Sig):Bool := !(bit 0 a)
theorem nrm_map {u} {w:List Sig} (h:w.all hhc = true):w.map (nrm u) = w:=by
  have e:w.map (nrm u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw:=List.all_eq_true.mp h a ha; simp only [hhc,Bool.not_eq_true'] at hw; exact hw)
  rw [e,List.map_id]
theorem hh77 {u} {roots:List Sig} {p bank T} (hp:proper T) (nT:hhc T = true) (nR:roots.all hhc = true)
    (h:Reach u (roots.map observe) p bank) (hit:hh2 u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots:=by
  have hm:=hh1d hit
  rw [hh20] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [hhc,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=hh49 h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots:=by simp only [List.map_map,Function.comp_def,hh20,List.map_id']
  rw [e,nrm_map nR] at hs
  exact hs
theorem hh14 {u T k S} (h:Live u T k S) {r s:Row}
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
theorem hh36 {u T k S} (h:Live u T k S) (roots:List Sig) (a:Sig)
    (sub:∀ v ∈ S,v ∈ roots) (r s:Row) (diff:bit r T ≠ bit s T)
    (isolated:∀ v ∈ roots,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=hh14 h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem hh28 {u T k S} (h:Live u T k S) (none:u = false) {r s:Row}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases hh8 hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
  ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (observe T) → L ≤ p
def hh6 (u:Bool) (T:Sig) (cap:Nat) (S:Finset Sig):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def hh44 (T:Sig) (roots:List Sig) (a:Sig):Prop :=
  ∃ r s:Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem hh33 {u roots T L} (hp:proper T) (nT:hhc T = true) (nR:roots.all hhc = true)
    (essential:∀ a ∈ roots,hh44 T roots a)
    (noRun:hh6 u T L roots.toFinset):Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=hh77 hp nT nR h ha
  have he:roots.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact hh36 run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem hh1b {v:Sig} (hv:proper v):¬Constant (observe v):=by
  rintro ⟨b,h⟩
  have hr:Repr false [] v:=by
    apply hh1f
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
theorem hh23 (w p:Nat):tbMask w (Nat.pow 2 p) = w.testBit p:=by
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
  T < 2 ^ 64 ∧ hhc (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all hhc = true ∧
  (∀ a ∈ rootsW R,hh44 (W T) (rootsW R) a) ∧ proper (W T)
theorem hh19 {T R E} (h:baseOK T R E = true):BaseP T R:=by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess:∀ a ∈ rootsW R,hh44 (W T) (rootsW R) a:=by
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
  · have:bit 0 (W T) = false:=(bit_W 0 T).trans h0; simp only [hhc,this,Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(bit_W 0 _).trans (by have hp:=pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [hhc,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh,bit_zero,bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh,bit_one,bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB:baseOK T R E = true) (h:hh6 u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1):=by
  have b:=hh19 hB
  exact hh33 b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB:baseOK T R E = true) (h:K + 2 ≤ R.length):LowN u R T (K + 1):=by
  apply lowOf hB
  intro k hk run
  have b:=hh19 hB
  have:=hh5f run
  rw [List.toFinset_card_of_nodup b.2.2.1,rootsW,List.length_map] at this
  omega
theorem xN_tb:∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws:List Sig) (a b:Sig) (d:Nat) (ka kb:Bool):List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem hh5e {l:List Sig} (h:l.Nodup) (a:Sig) : (l.erase a).toFinset = l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem hh7c {u} {T:Sig} {cap:Nat} {ws:List Sig} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep:∀ a ∈ ws,∀ b ∈ ws,∀ d,allowed u d → ∀ ka kb,a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      hh6 u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    hh6 u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bin d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=hh3e tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let rest:=(ws.erase a).erase b
    have er:rest.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show rest = (ws.erase a).erase b by rfl,hh5e (hn.erase _) b,hh5e hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j; simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U:=by
      rw [kept_fin,kept_fin,er,he,her]
      exact hh1c a b U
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
    have sc:=hh5f tail
    have len : (childTwo ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def kidW (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Sig:=W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def kidRaw (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem hh50 (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset:=by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem hh72 (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem hh73 {rest:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem hh80 {rest:List Nat} {a b z:Nat} {ka kb:Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length:=by
    rw [hh50,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,hh72]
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
theorem hh7a {l:List Nat} (h:asc l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,hh6 u (W T) k (s.map W).toFinset
theorem hh6f (u T k):LevelN u T k []:=fun _ h=>by cases h
theorem hh4c {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1 ++ D2):=by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma hh10 {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ one) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem hh4 {u R T E K W'} (hB:baseOK T R E = true) (hI:LevelN u T K W')
    (h:W'.contains (R.map xN) = true):LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def hh5 {R S:Type} (rows:S → R) (a:Wire R):Wire S:=fun r=>a (rows r)
theorem hh55 {R S:Type} (rows:S → R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (hh5 rows) = kept k (hh5 rows a) (ws.map (hh5 rows)):=by cases k <;> rfl
theorem hh2d {R S:Type} (rows:S → R) (d) (a b:Wire R) :
    hh5 rows (comb d a b) = comb d (hh5 rows a) (hh5 rows b):=by unfold comb; split_ifs <;> rfl
theorem hh5c {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
    Run u (hh5 rows goal) s (ws.map (hh5 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,hh55,hh2d] at ih ⊢; exact Run.two op hd ka kb ih
theorem hh3c {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
    (nc:¬Constant (hh5 rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (hh5 rows)))
    (hl:∀ q bs,Reach u roots q bs → hh2 u bs (hh5 rows goal) → L ≤ q) :
    L + mass (ws.map (hh5 rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=hh3d nc (hh5c rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def hh2e (u:Bool) (R:List Nat) (T:Nat) (s:SliceD):Prop :=
  (∃ (f:Row → Row) (roots:List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,hh2 u (roots.map observe) (hh5 f (observe a))) ∧
    ¬Constant (hh5 f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (hh5 f (observe (W T))) → s.2.1 ≤ p) ∧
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
abbrev RF (f:Row → Row) (v:Nat):Wire Row:=hh5 f (observe (W v))
def PS (u:Bool) (f:Row → Row) (bank:List (Wire Row)) (P:List Nat):Prop := ∀ v ∈ P,hh2 u bank (RF f v)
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
    (h:av u d P v = true):hh2 u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := hh18 hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f:Row → Row} {roots bank p P} (o a b:Nat) (ho:opOK u o = true) (hr:Reach u roots p bank) (hP:PS u f bank P)
    (ha:hh2 u bank (RF f a)) (hb:hh2 u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ hh2 u next (RF f (nb o a b)) ∧ ∀ v,hh2 u bank v → hh2 u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn:RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,hh2d]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=hh4e (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>hhf _ (hP v hv),?_,fun v hv=>hhf _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f:Row → Row} {bank P} (hP:PS u f bank P) (i:Nat):hh2 u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem hh82 {u} {f:Row → Row} {roots} (cs:List (Nat × Nat × Nat)) {bank p P} (hr:Reach u roots p bank)
    (hP:PS u f bank P) : ∃ next,Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs):=by
  induction cs generalizing bank p P with
  | nil=>exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>hhf _ (hP v hv)⟩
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
    hh2 u bank (RF f v):=by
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
      have out:=hh18 hn.1 got
      rwa [inv_inv'] at out
theorem hh31 {u} {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) {bank P} (hP:PS u f bank P) :
    ∀ (l:List Nat) (acc s0:Nat),cutRest u d P l acc = some s0 →
      (∀ v ∈ l,hh2 u bank (RF f v)) ∧ acc + sumc d l = s0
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
        obtain ⟨ih1,ih2⟩:=hh31 dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add]; exact ih2
    · simp only [hc,Bool.cond_true] at h
      obtain ⟨ih1,ih2⟩:=hh31 dom hP vs (Nat.add acc 1) s0 h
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
  | cons v l ih=>rw [List.map_cons,hh27]; exact Nat.add_le_add (cn_ok dom v) ih
theorem hh60 {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l):=by
  cases ka
  · simp only [keepC,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f:Row → Row) (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidW rest a b z ka kb).map observe).map (hh5 f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u:Bool) (_R:List Nat) (T:Nat) (c:CutV):Prop :=
  ∃ (f:Row → Row) (roots:List Sig) (bank:List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (hh5 f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (hh5 f (observe (W T))) → c.2.1 ≤ p
theorem hh7b {u R T c k rest a b o ka kb} (hc:CutP u R T c) (ho:opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h:cutEval u k rest a b (nb o a b) ka kb c = true) :
    hh6 u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold cutEval at h
  cases hr0:cutRest u c.1 c.2.2.2 rest 0 with
  | none=>rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1,hs0⟩:=hh31 dom hP rest 0 s0 hr0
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
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ hh2 u bank' (RF f (nb o a b)) ∧
        (∀ v,hh2 u bank v → hh2 u bank' v) ∧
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
    have supp:supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (hh5 f)):=by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb':∀ v ∈ kept kb (RF f b) (rest.map (RF f)),hh2 u bank' v:=by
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
    have bound:=hh3c f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map,hh27] at bound
    have m1:=hh60 dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=hh60 dom kb b (rest.map (RF f))
    have m3:=sumc_ok dom rest
    have m4:=cn_ok dom (nb o a b)
    omega
def mkCut (u:Bool) (Z:List SliceD) (c:Nat × List (Nat × Nat × Nat)):CutV :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(mkPool u (initPool s.1 s.2.2.1) c.2).map (cutNorm u s.1))
theorem hh5a {u d} {f:Row → Row} {bank P} (dom:∀ r,bit (f r) (W d) = true)
    (hP:PS u f bank P):PS u f bank (P.map (cutNorm u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cutNorm
  dsimp only
  cases hn:u && Nat.blt (Nat.xor d x) x
  · exact hP x hx
  · rw [Bool.cond_true,rf_xor dom]
    simp only [Bool.and_eq_true] at hn
    exact hh18 hn.1 (hP x hx)
theorem cutsGood {u R T} {Z:List SliceD} {C:List (Nat × List (Nat × Nat × Nat))} (hZ:∀ s ∈ Z,hh2e u R T s)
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
  obtain ⟨bank,b1,b2⟩:=hh82 q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using hh5a dom b2,lo⟩
def rename (f:Row → Row) (a:Sig):=table fun r=>bit (f r) a
theorem hhe (f:Row → Row) (a:Sig) (r:Row):bit r (rename f a) = bit (f r) a:=hh13 _ _
theorem hh78 (f:Row → Row) (d:Nat) (a b:Sig):rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [hhe,bit_bin]
theorem hh79 (f:Row → Row) (onto:Function.Surjective f):Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [hhe,hhe,hr] at he
  exact he
theorem hh37 (f:Row → Row):rename f zero = zero ∧ rename f one = one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (hhe f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (hhe f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem hh6a {u T k S} (h:Live u T k S) (f:Row → Row) (onto:Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=hh79 f onto
  obtain ⟨fz,fo⟩:=hh37 f
  have pp (v) (p:proper v):proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,hh78] at fresh ih ⊢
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
def hh68 (i:Nat) (r:Row):Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem hh38:∀ (i:Fin 5) (r:Row),hh68 i.val r ∧ sig i.val (sig i.val r) = r:=by
  unfold hh68; decide +kernel
theorem swap_ok (i:Nat) (hi:i < 5) (v:Nat):W (swapN i v) = rename (sig i) (W v):=by
  apply bit_ext; intro r; rw [bit_W,hhe,bit_W]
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
  rcases (hh38 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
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
theorem hh63:∀ (l:List Nat) (_hl:∀ i ∈ l,i < 5) {a b:Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (swapN i a) = W (swapN i b):=hh63 l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [hhe,hhe,(hh38 ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem hh74 {u T k} (l:List Nat) (hT:symOK T l = true) (s:List Nat)
    (h:hh6 u (W T) k ((s.map (permN l)).map W).toFinset):hh6 u (W T) k (s.map W).toFinset:=by
  simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp:∀ (l:List Nat) (hl:∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:hh6 u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      hh6 u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs':hh6 u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset:=by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)):=by rw [List.map_map]; rfl
        have e2:permN l (swapN i T) = permN (i :: l) T:=rfl
        rw [e1,e2]; exact h
      intro k' hk run
      have onto:Function.Surjective (sig i):=fun r=>⟨sig i r,(hh38 ⟨i,hi⟩ r).2⟩
      have r2:=hh6a run (sig i) onto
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
theorem hh24 (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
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
theorem hh45 (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=hh24 (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem hh22 {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem hh16 (a b i:Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=hh45 b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem hh42 {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem hh57 {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem hh43 {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← hh57 hv]
  rw [hh16,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem hh11 {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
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
theorem hh34 (N:Nat):∀ (m x:Nat),x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [mkRep,Nat.zero_mul,Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=hh34 N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * mkRep N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (mkRep N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem hh35 (N:Nat):∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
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
      exact hh35 N m x hx i' j (by omega) hj
def packU (blkM pow2N:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w:Nat):∀ P:List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,packU,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=packU_lt N w ps
    simp only [List.map_cons,packU,List.length_cons,Nat.succ_mul,hh23]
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
    simp only [List.map_cons,packU,tb_lor,hh23]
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
theorem hh2a (w:Nat):∀ Q:List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=hh2a w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,hh23]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem hh41 (w:Nat):∀ (Q:List Nat) j (hj:j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,packVraw,tb_lor,hh23]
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
      exact hh41 w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj)
theorem hh47 {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov:∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    hh6 uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=hh11 hlt hne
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
  · obtain ⟨v,hv,hvp,hvq⟩:=hh28 run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=hh14 run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W,bit_W,hpi.2,hqj.2]; decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W,bit_W]; exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def hh26:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (hh26 fuel mid (xs.take mid)) (hh26 fuel (Nat.sub n mid) (xs.drop mid))
def toC16 (l:List α):Index α:=hh26 16 l.length l
def get16:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>nth xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then get16 l i else get16 r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem hh2b {tree:Index α} {i:Nat} {x:α} (h:get16 tree i = some x) :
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
theorem hh48 (xs:List α) (fuel n:Nat):Index.flatten (hh26 fuel n xs) = xs:=by
  induction fuel generalizing xs n with
  | zero=>rfl
  | succ fuel ih =>
    simp only [hh26]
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
def hhb (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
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
      else hhb true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (bif Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else hhb true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (bif Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else hhb true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    bif Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else hhb true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0:=Nat.land a b
    match (bif Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else hhb false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    bif Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else hhb false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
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
def hh25 (u:Bool) (T k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:Index CutV) (kwms:Index KwM) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs' => hh25 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def hh56 (T:Nat) (t:Tabs):Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p=>Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc:∀ c ∈ t.cuts,CutP u R T c) (h:hh56 T t = true):TabsP u R T t:=by
  simp only [hh56,tbF_eq,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem hh71 {u R T t k next o rest a b ja jb i} {ct:Index CutV} {nx:Index (List Nat)} (ht:TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn:∀ s ∈ next,hh6 u (W T) k (s.map W).toFinset)
    (ho4:opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (_sub:∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx rest a b (nb o a b) ja jb i = true) :
    hh6 u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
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
        rw [← hh50]
        apply hh74 l hsym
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
              exact hd.1 ⟨y,hy,hh63 l hlt5 he⟩
          exact hgen _ (hh80 nk)
        have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le hsub hcard]
        exact hn s (hnx ▸ hh2b hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:get16 ct i with
    | none=>rw [hg] at hi; exact Bool.noConfusion hi
    | some q=>rw [hg] at hi; exact hh7b (ht.1 q (hct ▸ hh2b hg)) ho4 nk hi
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
theorem hh51 (u:Bool) (P Q:List Nat):KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem hh9 {u P Q m1 m2 l1 l2} (h1:KMaskCov u P Q m1 l1) (h2:KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem hh12 {u P Q x} (hx:WInv u P Q x):KMaskCov u P Q x.2.2.2 [x.1]:=by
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
  have hvw:vw < 2 ^ (M * N):=hh34 N M (packVraw w (Q.map (Nat.pow 2))) (hh2a w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw':vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall]; exact hh42
    · simp only [vw',hu,Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=packU_tb N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [hh35 N M (packVraw w (Q.map (Nat.pow 2))) (hh2a w Q) i j hi hj,hh41 w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv':vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,hh43 hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte]; exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,tb_land,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,tb_xor,etu,etv']
    simp only [↓reduceIte]
theorem hh67 (u:Bool) (P Q:List Nat):∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_=>hh51 u P Q
  | x :: xs,hxs=>by
    have ih:=hh67 u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=hh12 (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs:suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [tb_lor,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact hh9 hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using hh9 hx ih
theorem hh52 {u:Bool} {P Q:List Nat} {z kz:Nat}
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
    · exact Nat.and_lt_two_pow _ hh42
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [tb_land,hh43 hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
  · rw [tb_xor,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
theorem kidW_append_fin (rest:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset:=by
  ext v; cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem chkBr_ok {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {prefWs bsWs hs hs':List Nat} {extra:List Nat}
    (ht:TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,hh6 u (W T0) k (sx.map W).toFinset)
    (ho4:opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub:∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc:KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr:chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    hh6 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  unfold chkBr at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.cond_false] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hh71 ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact hh47 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem hh58 {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {kaM kbM kRest kz:Nat} {prefWs bsWs hs hs':List Nat}
    (ht:TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,hh6 u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka:KMaskCov u t.mts t.xts kaM [a]) (hkb:KMaskCov u t.mts t.xts kbM [b])
    (hkz:KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk:hhb u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    hh6 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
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
    rcases hh73 hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold hhb at hchk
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
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (hh9 hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) (hh9 hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem hh6b {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a ua va kaM b ub vb kbM kRest o:Nat} {ja jb:Bool}
    {prefWs bsWs hs hs_out:List Nat}
    (ht:TabsP u R T t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha:WInv u t.mts t.xts (a,ua,va,kaM)) (hb:WInv u t.mts t.xts (b,ub,vb,kbM))
    (hkR:KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ one)
    (hpk:pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    hh6 u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    hh58 ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (hh12 ha) (hh12 hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
        else hhb false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=hh10 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.cond_false] at hr0
          have hkz:=hh52 (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_land,tb_lor,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land,tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=hh10 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.cond_false] at hpk
          have hkz:=hh52 (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_lor,tb_land,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor,tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (bif Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else hhb true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (bif Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else hhb true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none=>rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (bif Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else hhb true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none=>rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.cond_false] at hr0
            have hkz:=kz_cov (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only; rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land,tb_land]; exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.cond_false] at hr1
            have hkz:=kz_cov (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only; rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor,tb_lor]; exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.cond_false] at hr2
            have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@hh22 ua ub _ ha.1) (@hh22 va vb _ ha.2.1) (fun i j hi hj=>by
              rw [hh16,hh16,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.cond_false] at hpk
            have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@hh22 ub ua _ hb.1) (@hh22 vb va _ hb.2.1) (fun i j hi hj=>by
              rw [hh16,hh16,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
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
      have hsuf:=hh67 u P Q tl htl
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
        have hkR:=hh9 hkP hsf_cov
        cases hpk_eq:pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none=>rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs,tlWs,Nat.lor prefK sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP':KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=hh9 (hh12 hhd) hkP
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
              have hc:=hh9 (hh12 hhd) hkP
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
    (hn:∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset)
    (h:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs = some hs_out) :
    hh6 u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=hh19 hB
  unfold stOK at h
  dsimp only at h
  cases hpre:asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,Bool.cond_true] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.cond_false] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=hh7a ha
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
    apply hh7c ndW hTm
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
    have hpairs:=goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (hh51 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair:∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1,u1,v1,k1) → WInv u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        hh6 u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact hh6b ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
      have hfl:=hh7d hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem hh32 {u R T E t k next} {ct:Index CutV} {nx:Index (List Nat)} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn:∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    hh25 u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold hh25 at hl
    cases h1:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs with
    | none=>rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hct hnx hn h1
      · exact hh32 hB ht hct hnx hn ss hs' hl st hst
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
theorem hh3 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts (toC16 (t.kws.map mkKwM)):=by
  simp only [cfgChk,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem hh3b {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms} {nx:Index (List Nat)}
    (hs:List Nat) (hC:DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI:LevelN u T k next) (hnl:nl = next.length) (hnx : (Index.flatten nx) = next)
    (h:hh25 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact hh32 hB ht ecuts hnx hI Wpart hs h
def fOf (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T:Nat):Nat:=if T.testBit 0 then T ^^^ full else T
def hh7:List Sig:=rootsW [0,1,2,3,4,5]
def sample (r:Row) (i:Fin 6):Bool:=bit r (hh7.getD i.val zero)
theorem theList:List.ofFn (fun i:Fin 6=>hh7.getD i.val zero) = hh7:=rfl
theorem sampled (r:Row):List.ofFn (sample r) = hh7.map (bit r):=by rw [← theList,List.map_ofFn]; rfl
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
theorem hh66 (r:Row) (i:Fin 6):sample r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩=>exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩=>exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩=>exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩=>exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩=>exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem hh85 (r:Row):PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he:sample r = fun i:Fin 6=>r.val.testBit i.val:=funext (hh66 r)
  rw [he]; exact ti_row r
theorem theTable (T:Nat):∀ r:Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,hh85]
theorem theEval (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:Row) :
    bit r ((execute C.gates hh7).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false:=by
  rw [← b_read,hh5b _ _ _ (fun g hg=>(h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5:Bool):Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem hh5d (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [hh66]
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
theorem hh6c (x:Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i; rw [hh5d]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem hh6e {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates hh7).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x:=by
  have heq' : (execute C.gates hh7).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← hh6c x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw:Nat} {E} (hB:baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,isNot g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes:∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k hh7.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b:=hh19 hB
  have goalEq : (execute C.gates hh7).getD C.output zero = W T_raw:=by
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
  have out:=get_rep (u:=u) (execute C.gates hh7) C.output
  unfold Repr at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=extract (u:=u) C.gates hh7 legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold hh7 at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq:S = hh7.toFinset:=by
    ext a; constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact hh36 run hh7 a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u:Bool} {T L:Nat} {E} (hB:baseOK T [0,1,2,3,4,5] E = true) (low:LowN u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k hh7.toFinset:=by
  intro k small run
  have nd:hh7.Nodup:=(hh19 hB).2.2.1
  have steps:=list_run run hh7 nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=hh3d (hh1b (hh19 hB).2.2.2.2.2) steps (hh7.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem hh7e (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle:∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem hh17 (gs:List Gate) (hgs:∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact hh7e g (hgs g (List.mem_cons_self ..)) a b hle hj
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
private lemma hh3a (gs:List Gate) (h:gs.countP isNot = 1) :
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
private lemma hh30 (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
private lemma hh2f (p q:Nat) (hle:p &&& q = p) :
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
private lemma hh53 {wa wb:List Bool} {va vb:Bool} (hlen:wa.length = wb.length)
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
private lemma hh1e (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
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
private lemma hh59 (gs:List Gate) :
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
theorem hh39 {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (plainOf T) Tp = true)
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
        hh17 C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (hh2f p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1:C.gates.countP isNot = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=hh3a C.gates h1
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
        hh17 pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (hh2f p0 p1 h01)
      have hpre12:∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        hh17 pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (hh2f p1 p2 h12)
      have hpre23:∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        hh17 pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (hh2f p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW]; rw [hh30,hh30]; simp only [x,List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW]; rw [hh30,hh30]; simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have:=hh1e g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have:=hh1e g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23:=hh53 l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply hh17 post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=hh1e g hgop hpre01 hv1
        have hstep01:=hh53 l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply hh17 post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum:=hh59 C.gates
  have lt:C.gates.countP (fun q => !isNot q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=physical hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: hintWord base n (Nat.div w base)
def hh7f (base width:Nat) (words:List Nat):List Nat :=
  words.flatMap (hintWord base width)
theorem hh81 {T:Nat} {l:List (List Nat)}
    (h:l.all (fun s=>decide (W T ∉ (s.map W).toFinset)) = true):LevelN true T 0 l:=by
  intro s hs k hk run
  have eq:k = 0:=by omega
  subst k
  have hmem:W T ∈ (s.map W).toFinset:=run.1.symm ▸ Finset.mem_singleton_self _
  have hnot:W T ∉ (s.map W).toFinset:=of_decide_eq_true (List.all_eq_true.mp h s hs)
  exact hnot hmem

def mapCode (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def mapValue (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else tbF (xN (Nat.sub (Nat.div c 2) 1)) r ^^ tbF c 0
def mapRow (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if mapValue (mapCode m i) r then Nat.pow 2 i else 0)) 0) 64

def hh3f (R:List Nat) (T:Nat) (R':List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=mapCode m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>tbF (xN i) (mapRow m r) == mapValue c r)) &&
  (List.range 64).all (fun r=>let q:=mapRow m r; tbF d q && ((tbF T q ^^ fl) == tbF G r))
theorem mkMap {R T R' E' G d k vs m fl} (b:baseOK G R' E' = true) (lo:LowN true R' G k)
    (h:hh3f R T R' G d vs m fl = true):hh2e true R T (d,k,vs,fl):=by
  have bp:=hh19 b
  simp only [hh3f,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,tbF_eq] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:Row → Row:=fun r=>⟨mapRow m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:Row):bit (f r) (W d) = true:=(bit_W _ _).trans (ht r.val r.isLt).1
  have hs:∀ a ∈ rootsW R,hh2 true ((rootsW R').map observe) (hh5 f (observe a)):=by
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
      have av:hh2 true ((rootsW R').map observe) (observe (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:hh5 f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ tbF c 0)
        rw [bit_W,bit_W]
        exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_false,j,tbF_eq])
      rw [e]
      cases hp:tbF c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact hh18 rfl av
  have e:hh5 f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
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
    · exact hh1b bp.2.2.2.2.2
    · intro hc
      apply hh1b bp.2.2.2.2.2
      rw [← inv_inv' (observe (W G))]
      exact hh1a hc
  · rw [e]
    cases fl
    · exact lo
    · intro p bank hp ha
      change hh2 true bank (inv (observe (W G))) at ha
      have hh:=hh18 rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=hh7f b n ws
abbrev PackedIx:=Nat × Nat × Nat × Index Nat
def WX (len b n:Nat) (ws:List Nat):PackedIx :=
  (len,Nat.log2 b,n,toC16 ws)
def hh62 (dict:PackedIx) (i:Nat):Option Nat :=
  let (len,bits,width,words):=dict
  bif Nat.blt i len then
    (get16 words (Nat.div i width)).map fun word =>
      Nat.land (Nat.shiftRight word (Nat.mul bits (Nat.mod i width))) (Nat.sub (Nat.shiftLeft 1 bits) 1)
  else none
def PX (radix len b n:Nat) (ws:List Nat):Nat × PackedIx :=
  (radix,WX len b n ws)
def hh15 (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def C (stride len b n:Nat) (ws:List Nat):List (Nat × List (Nat × Nat × Nat)) :=
  ((U b n ws).take len).map fun w =>
    let s:=Nat.div w stride
    let a:=hh15 w
    let d:=hh15 (Nat.div w 256)
    (Nat.div s 8,match Nat.mod s 8 with
      | 0=>[]
      | 1=>[a]
      | 2=>[a,d]
      | 3=>[a,d,hh15 (Nat.div w 65536)]
      | _=>[a,d,hh15 (Nat.div w 65536),hh15 (Nat.div w 16777216)])
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let rest:=Nat.div w base
    let gates:=(hintWord 256 count rest).map hh15
    (Nat.div head 8,gates) :: JC base fuel (Nat.div rest (Nat.pow 256 count))
def wireRows (dict:PackedIx) (bound:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    bif Nat.blt x bound then wireRows dict bound xs ((hh62 dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: wireRows dict bound xs ((row.take (Nat.sub x bound)).reverse)
def F (dict:PackedIx) (bound:Nat) (ws:List Nat):List (List Nat) :=
  wireRows dict bound ws []
abbrev L:=LevelN true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=hh6f true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=hh4c hd he
def hh29:Index α → Index α
  | .nil => .nil
  | .node (.inl xs) _ _=>toC16 xs
  | .node (.inr n) l r=>Index.branch n (hh29 l) (hh29 r)
theorem hh4b (xs:Index α) : (hh29 xs).flatten = xs.flatten:=by
  induction xs with
  | nil=>rfl
  | node t l r hl hr =>
    cases t with
    | inl xs=>exact hh48 xs 16 xs.length
    | inr n=>simp only [hh29,Index.branch,Index.flatten,hl,hr]
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx:Index (List Nat)}
    (hc:DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp:L T k prev) (hn:nl = prev.length) (hx:Index.flatten nx = prev)
    (d:List (List Nat)) (hs:List Nat)
    (h:hh25 true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms (hh29 nx) d hs = true) :
    L T (k + 1) d :=
  hh3b hs hc hp hn ((hh4b nx).trans hx) h
abbrev Code:=BinaryTree (Option Nat)
abbrev V (value:Nat):Code := .node (some value) .nil .nil
abbrev J (left right:Code):Code := .node none left right
def hh46:Nat → Nat → List Nat → List Code → Code
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let rest:=Nat.shiftRight w 1
    bif Nat.beq (Nat.land w 1) 0 then
      match xs with
      | x :: more=>hh46 fuel rest more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>hh46 fuel rest xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):Code :=
  hh46 len shape (U b n ws) []
def readCode:Code → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    bif Nat.beq (Nat.land w 1) 0 then readCode l (Nat.shiftRight w 1) else readCode r (Nat.shiftRight w 1)
def hh4a (tree:Code) (escape bits mask:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    bif Nat.ble w 1 then [] else
      let (v,rest):=readCode tree w
      bif Nat.beq v escape then Nat.land rest mask :: hh4a tree escape bits mask fuel (Nat.shiftRight rest bits)
      else v :: hh4a tree escape bits mask fuel rest
def Y (tree:Code) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (hh4a tree escape (Nat.log2 b) (Nat.sub b 1) 512)
def G (base:Nat) (pairs:Nat × PackedIx) (tokens:List Nat):List Nat :=
  tokens.flatMap fun h =>
    bif Nat.blt h base then [h]
    else match hh62 pairs.2 (Nat.sub h base) with
      | some v=>[Nat.div v pairs.1,Nat.mod v pairs.1]
      | none=>[]
abbrev hh0 R T (ss:List SliceD) := ∀ s ∈ ss,hh2e true R T s
theorem zNil {R T}:hh0 R T []:=fun _ h=>by cases h
theorem zCons {R T s ss} (h:hh2e true R T s) (hs:hh0 R T ss) :
    hh0 R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem zAppend {R T a b} (ha:hh0 R T a) (hb:hh0 R T b) :
    hh0 R T (a ++ b):=by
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
theorem hh1 (z b):Index.flatten (cutIndex z b) = (Index.flatten b).map (mkCut true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [cutIndex,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:PackedIx:=WX 794 18446744073709551616 32 [0xaaaa3333aaaa0000aaaa0000aaaa000033333333000000000f0000000f00000000ff000000cc000000cccccccccc00000000ffffffaa00000000ffffff0000000000ffffcccc00000000ffffaaaa00000000ffff000000000000fff0000000000000ffccffcc00000000ffafffaa00000000ffaaffaa00000000ff33ff0000000000ff0fff0000000000f0f0f0f000000000eeeeeeee00000000cccccccc00000000cccccc0000000000cccc000000000000ccc0000000000000bbbbaaaa00000000aaffaaaa00000000aaaaaaaa000000003333aaaa00000000333333000000000033332222000000003333000000000000333000000000000000ff0000,0xf0000003f0000000f0000000f0000000f0000000c0000000ccccccccccccc000ccccc000ccccc000affaa000affaa000aaaaa000aaaaa000a000a222a222a0000ffffffff00000000ffff0000ff000000ffff0000cccc0000ffff0000aaaa0000ffff000000000000fff03330fff00000fff00000fff00000fff00000ccc00000ffccffccffcc0000ffcc0000ffcc0000ffaaffaaffaa0000ffaaccccffee0000ffaa0000ffaa0000ff003333ff000000ff003300ff000000ff000000ff000000fafa0000fafa0000f0f00000f0f00000f0000000f0000000eeeeeeeeeeee0000eeee0000eeee0000cccccccccccc0000cccccccc00000000cccc0000cccc,0xf00000f0f0f0f000f0000000f3000000f0000000f000f000f0000000f0005000f0000000f0000000ee00ee00ee00ee00ee000000ee000000cc000000ff000000bb00aa00bb00aa00aa00aa00aa00aa00aa000000ff0000005500000055000000330000003300000030000000f000f0000fffff000f0000000fffff000ccccc000fffff0000ff00000fffff00000000000fffaa000fffaa000fff00ffffff00000fff00cccfff00000fff00333fff00000fff00000fff00000f000f000f0000000f000f000c000c000f000c000f000c000f000a333f222a000f000a000f000a000f0000cccf0000000f0000333fff00000f0000333f3300000f0000333f0000,0xd0d05050c0c00000d0d00000c0c00000c0f000f0c0c00000c0f00000c0c00000c0c0c0c0c0c0c0c0a0f0a0a0a0f0a0a0a0aaaaa0a0aaaaa0a0aaaaa0808aaaa0a0a0a0a0a0a0a0a00ff00ffffff000000ff00ff00ff000000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0055000000ff00ff0033000000ff00ff0000000000ff00cc00ff00cc00ff00aa00ff00aa00ff005500ff000000ff003300ff000000ff000000ff000000ff000000cc000000ff000000aa000000ff00000033000000ff00000000000000f000ff00c000cc00f000ff0000000000f000f000f000f000f000f000f0000000f000f000c000f000f000a000f000a000f00000ffff0000,0x222222220000000022220000aaaaaaaa2222000033330000222200002222aaaa2222000022220000222000aa222000aa2200aaaa2222aaaa2200aa002222aaaa20aa20aa20aa20aa111100001111000011105500333fffaa11100000333fffaa0ff00ff00ff00ff00f0fff003f3fff000f0faaaa3f3faaaa0f0f0f0f0f0f00000f0f0f0f0c0c0c0c0f0f0f0f000f00000f0f0f0f000000000f0f0f003f3f3f000f0f0f000f0f0f000f0f0f000c0c0c000f0f0a0a3f3f2a2a0f0f0a0a0f0f0a0a0f0f0a0a0c0c08080f0f00000f0f00000f0f00000c0c00000f0a0f0a0f0a0f0a0f00ff000f00ff000f00ff000c00ff000f003f000f003f000f000f000f000f00,0x33300000333000003311ff003311ff0033033300330333003300ff00333fff003300333333003300330033003333332233003300333333003300330033003300330000003333000032fa32fa32fa32fa30f030f030f030f0303030303030303030300000f0f0000030003000300030002a0a2a0a2a0a2a0a2233aaaa2233aaaa223322332233aaaa223322222233aaaa2233222222332222222f0000333f0000222aaaaa333fffaa222aaaaa333faaaa222aaaaa222aaaaa2222aaaa3333ffaa2222aaaa3333aaaa2222aaaa2222aaaa2222aaaa0000aaaa222222aa333333aa222222aa222222aa22222222aaaaaaaa22222222333322222222222222222222,0x333fffff333fff00333fffff333f0000333fffff00000000333fffaa333fffaa333fff00333fff00333faaaa333faaaa333f3300333fff0033377700333777003333ffff333300003333ffff000000003333ff003333ff00333333ff00000000333333333333000033333333333000003333333333003300333333330000000033333300ffffff0033333300333fff0033333300333333003333303033333030333322223333222233330000ffff0000333300003333000033322222333222223330fff03330fff03330ff003330ff0033303330333033303330333033300000333022203330222033300000fff0fff033300000fff000003330000033303330,0x55550000ffff00005555000055550000555500004444000055550000111100005550ff00fff0ff0055505550fff0fff055505550ccc0ccc05550555055505550555055504440444055505500ffffffaa55505500fff0ff00555055005550550055500000ffffffaa55500000fff000005550000055500000550555005505550055005555550055005500550055005500505050505050505044444444cccccccc44444444444444443f3f3f0f333333003f3f3f003f3f3f003f3f0f0f333300003f303f303f303f303f2a3f2a3f2a3f2a3f0f00003f0f00003f003f003f003f0033ff333300ff000033ff30f033ff30f033ff22ff3333222233ff00ff33330000,0xaa00aa00aaaaaaaaaa00aa00aa00aaaaaa00aa00aa00aa00aa00aa000000aaaaa0f0a0f0a0f0a0f0a0f0a0a0a0f0a0a0a0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a08c8c8c8c8c8c8c8c88cc888888cc88888888aaaaccccaaaa88888888cccccccc88888888cccc8888888888888888888888880000cccc000077777755333333007777770077777700777755553333000077773333555500007777000033330000773300007733000055ff555500ff000055ff00ff55550000555fff00555fff00555f555f000000005555ffff00000000555555555555000055555555550055005555555544444444555555550000000055555500ffffff005555550055555500,0xaaaaaaaa000aaaaaaaaaaaaa0000aaaaaaaaaaaa000000aaaaaaaaaa00000000aaaaaa00ffffff00aaaaaa00aaaaaa00aaaa8888ffffccccaaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa0000ffffaaaaaaaa0000ffff0000aaaa0000bbbb0000aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa00000000aaaaaaaa000000000000aaa0aaaa8880aaaaaaa0aaa0aaa0aaa0aaa0aaa088808880aaa0aa00aaa0aa00aaa000aaaaa000aaaaa00000aaaaaaaaaaa00000aaa00000aa88ffccaa88ffccaa88aa88ffccffccaa88aa88aa88aa88aa0faaaaaa0faaaaaa0faa0faa0faaaaaa00aaaaffffaaaaaa00aaaaaaffaaaaaa00aaaaaa00aaaaaa00aa00ffffaaaa,0xaaffaaaaaaaaaaaaaaffaaaaaa00aaaaaaffaaaa00000000aafaaaffaaaaaaaaaafaaafaaafaaafaaaf0aaf0aaf0aaaaaaf0aaaaaaf0aaaaaabbaaaaaabbaaaaaaafffffaaaaffaaaaafffffaaaaaaaaaaafffff00000000aaafffaabbbfffaaaaafffaaaaafffaaaaafff00aaafff00aaafaaaabbbfaaaaaaaaffffffffaaaaaaaaffffaaaaffaaaaaaffffaaaaaaaaaaaaffffaaaa0000aaaaffffaa00ff00aaaaffff8888ccccaaaaffaabbbbffaaaaaaffaabbaaffaaaaaaffaaaaaaffaaaaaafafaaaaafafaaaaaaaaaffffffaaaaaaaaaaffffaaaaaaaaaaaafffaaaaaaaaaaaaaffafffaaaaaaaaaaaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaa88888888,0xccc00000ccc0ccc0ccc00000ccc00000cc88ffaacc88ffaacc88cc88ffaaffaacc00ff00cccfff00cc00ff00cc00ff00cc00cc00cccccccccc00cc00cccccc88cc00cc00cccccc00cc00cc00cc00cc00cc000000cccc0000c8fac8fac8fac8fac0f0c0f0c0f0c0f0c0f000f0c0c00000c0f00000c0c00000c0ccc0ccc0ccc0ccc0c0f0f0c0c0f0f0c0c0c0c0c0c0c0c0c000c000c000c000bbbbbbbb00000000bbbbbbaa33333300bbbbaaaabbbbaaaabbbbaaaa33330000bbbbaaaa00000000afafaaaa0f0f0000afaaafaaafaaafaaaf00af00af00af00aaffaaffaaffaaaaaaffaaffaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaeeaaaaaaffaaaaaabbaaaa,0xccccffffcccc0000ccccffffcc00ff00ccccffff8888aaaaccccffff00000000ccccff00ccccff00ccccccccffffeeeeccccccccffffccccccccccccffff0000cccccccccccccccccccccccccccc0000ccccccccccc00000cccccccc00000000cccccc00ffffff00cccccc00cccfff00cccccc00cccccc00ccccc0c0ccccc0c0ccccaaaaccccaaaacccc8888ffffaaaacccc8888cccc8888cccc5555cccc0000cccc00ffcccc0000cccc0000ffffaaaacccc0000ffff0000cccc0000cccc0000ccc88888ccc88888ccc44444ccc44444ccc0ff00ccc0ff00ccc0ccc0ccc0ccc0ccc0ccc0ccc00000ccc08880ccc08880ccc000ccccc000ccccc00000cccccccc,0xcfcf0f0fcccc0000cfcccfcccfcccfcccfc0cfc0cfc0cfc0cf8acf8acf8acf8acf00cf00cf00cf00ccffccffccccccccccffccccccffccccccffccccccccccccccffc0f0ccffc0f0ccff88aacccc8888ccff00ffcccc0000ccff0000cccc0000ccfcccffccccccccccf0ff00ccc0ff00ccf0ccf0ccc0ccf0ccf00000ccc00000cccfffffcccfff00cccfffffcccf0000cccfffffcccccccccccfffffccc0ff00cccfffffccc00000cccfffcccccfffcccccfffaacccfffaacccfff00cccfff00cccfdd00cccfdd00cccfaaaacccfaaaacccf0000cccf0000ccceeeeeccceeeeecccddd00cccddd00ccccffffffff0000ccccffffccccffccccccffffcccccccc,0xececececececececeafaeafaeafaeafaeaeaeaeaeaeaeaeaddddddddddccddccddddddddccccccccdddddd00dddddd00dddddd00cccccc00dddd5555cccc0000dddd0000cccc0000ddd0ff00ddd0ff00ddd0ff00ccc0ff00ddd0ddd0ddd0ddd0ddd0ddd0ddc0ddc0ddd0ddd0ccc0ccc0ddd0dd00fff0ff00ddd0dd00ddd0dd00ddd0dd00ccc0dd00ddd05550ccc00000ddd05500ddd05500ddd05500ccc05500ddd00000ddd00000ddd00000ccc00000ddcdddccddcdddccddccddddddccddccddcc0000ddcc0000dd005500cc005500d0d0d0d0d0d0d0d0d0d05050c0c05050d0d05050c0c00000d0d00000c0c00000cfcfffff0f0f0000cfcfcf00cfcfcf00,0xf000f0f0f000f0f0f000f000f000f000f000c000f000c000efaaefaaefaaefaaeeffaaffeeeeaaaaeeffaaaaeeffaaaaeeffaaaaeeeeaaaaeeefffffccc00000eeefffaaeeefffaaeeefaaaaeeefaaaaeeeeffffeeeeaaaaeeeeffffaaaaaaaaeeeeffaaeeeeffaaeeeeeeeeeeeeeeeeeeeeeeeeeeee0000eeeeeeeeee00ee00eeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee0000eeeeeeeeeeaaeeeeeeaaeeeeee00eeeeee00eeeeaaaaffffaaaaeeeeaaaaeeeeaaaaeeeeaaaaccccaaaaeeeeaaaacccc00aaeeeeaaaacccc0000eeee0000eeeeeeeeeeee0000eeee0000eeeaaaaaeeeaaaaaeeaaffaaeeaaffaaee00eeeeee00eeeeee00ee00eeeeeeee,0xf3f0f3f0f3f0f3f0f3f00000f3f30000f2f2fafaf3f3fafaf2f20000f3f30000f2f20000f2f20000f0fff0f0f0fff0f0f0f0fffff0f0fcfcf0f0ffffc0c0ccccf0f0fff0f0f0fff0f0f0ff00f3f3ff00f0f0ff00f0f0ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0c0c0c0c0f0f0f0f000f00000f0f0f0f00000f0f0f0f0f0f000000000f0f0f000f3f3f300f0f0f000f0f0f000f0f0f000c0c0c000f0f0c0c0f0f0c0c0f0f0aaaaf3f3aaaaf0f0a0a0f3f3a2a2f0f0a0a0f0f0a0a0f0f0a0a0c0c08080f0f000f0f0f000f0f0f00000f3f30000f0f00000f0f0f0f0f0f00000f0f00000f0f00000c0c00000f0a0f0a0f0a0f0a0f000f500f000f500,0xff00ff00ff00ff00ff00ff00cc00ff00ff00ff00cc00cc00ff00ff000000ff00ff00ff0000005500ff00f000ff00f000ff00cc00ffffccccff00cc00ff00cc00ff00aa00ffffaaaaff00aa00ff00aa00ff003300ff003300ff000f00ff000f00ff000000ffff0000ff000000ff550000ff000000ff330000ff000000ff000000ff000000cc000000fcfcfffff0f00000fcfcfcfcfcfcfcfcfcfcf0f0cccc0000fc00fc00fc00fc00fafafafafafafafafafaaaaafbfbaaaafafaaaaafafaaaaafafaaaaaf0f0aaaafafaaaaaf0f00000faf0faf0faf0faf0faf0aaaafaf0aaaafaf0aa00faf0aa00fa00fa00fa00fa00f5f0f5f0f5f0f5f0f500f500f500f500,0xff0fffffcc0c0000ff0fffff00000000ff0fff0fff0fff00ff0fff0fff0f0000ff0fff0fff0cff0cff0fff0fff00ff00ff0fff0aff0fff0aff0fff00ff3fff00ff0fff00ff0fff00ff0fff00ff0cff00ff0fff00cc0ccc00ff0fff0000000000ff0f0000ff0f0000ff0f0000ff0c0000ff0aff0aff2aff2aff0aff0aff0aff0aff00ffffff00ffccff00ffffff00ffaaff00ffffff00ff00ff00ffffff000000ff00ffffcc00ccccff00ffffaa00aaaaff00ffff00ff0000ff00ffff00000000ff00ffeeff00ffeeff00ffaaff33ffaaff00ffaaff00ffaaff00ff00ffffffccff00ff00ffffffaaff00ff00ffffff00ff00ff00ffeeffeeff00ff00ffaaffaa,0xffccffcc0000ffccffccff00ffffff00ffccaa88ffccaa88ffcc0000ffccffccffcc0000ffcc0000ffafffaaffafffaaffafffaa00000000ffaaffffffaaffaaffaaffaaffaaffaaffaaffaaffaa0000ffaaffaaff88ff88ffaaffaaff00ff00ffaaffaacc88cc88ffaaffaa0000ffaaffaaff00ffffff00ffaaff00ffaaff00ffaacc88ffaacc88ffaa0000ffaaffaaffaa0000ffaa0000ff55ff55ff44ff44ff55ff55ff00ff00ff55ff00ff55ff00ff550000ff000000ff33ff33ff00ff00ff33ff00ff33ff00ff330000ff000000ff30ff00fff0ff00ff30ff00ff30ff00ff22ffaaff33ffaaff110000ff110000ff0fffffff0fff00ff0fffffcc0ccc0c,0xfff0aaaafff0aaaafff0aaa0fff0aaa0fff0aaa0ccc08880fff05550fff00000fff05550ccc04440fff05500ddc05500fff03330fff03330fff03330fff00000fff03330ccc00000fff01110fff01110fff00000ffffff00fff00000fff0fff0fff00000fff05550fff00000fff03330fff00000fff00000fff00000ccc00000fff0000033300000fff0000000000000ffeeff00ffeeff00ffddff00ffddff00ffd0ff50ffc0ff00ffd0ff00ffc0ff00ffcfffccffcfffccffcfffccccccccccffcfff00ffcfff00ffccffffffccffccffccffffff00ff00ffccffffccccccccffccffffcccc0000ffccffccffccffccffccffccffcc0000ffccffccaa88aa88,0xfff0fffffff0fffafff0fffffff0fff0fff0fffffff0ff00fff0fffffff00000fff0ffffffc0ffccfff0ffffccc0ccccfff0ffffccc00000fff0ffff00f00000fff0fffaccc0eeeafff0fff0fff0fff0fff0fff0fff0ff00fff0fff0fff00000fff0fff0ffc0ffc0fff0fff0ffc0ff00fff0fff0ccc0fff0fff0fff0ccc0ccf0fff0fff0ccc0ccc0fff0fff0ccc0cc00fff0fff0ccc00000fff0ffc0ccc0ccc0fff0ffaafff3ffaafff0ffa0fff3ffa2fff0ffa0fff0ffa0fff0ffa0ffc0ff80fff0ff00fff3ff00fff0ff00fff0ff00fff0ff00ffc0ff00fff0ff00ccc0ff00fff0ff00ccc0cc00fff0ff00ccc00000fff0ccc0fff0ccc0fff0ccc0ccc0ccc0,0xffff5555ffff0000ffff5500ffff5500ffff5050ffff5050ffff3333ffff0000ffff0f0f00000000ffff0f00ffff0f00ffff00ffffff00ccffff00ffffff0000ffff00f0ffff00f0ffff0055cccc0044ffff000affff222affff0000ffff0000ffff0000ff000000ffff0000cccc0000ffff0000aaaa0000ffff000033330000ffff000011110000ffff000000550000ffff000000330000ffff000000000000fffcfffffff0fff0fffcfffffff0ff00fffcccccfffcccccfffcccccfff00000fffcccccccccccccfffafffaeeeaeeeafffaffaafffaffaafffaaaaafffaaaaafffaaaaafff00000fff50000ddd50000fff2ff00fff3ff00fff22222fff22222,0xffffffaaffffffaaffffff00ffffff00ffffff00ffccff00ffffff00ffaaff00ffffff00ff33ff00ffffff00ff00ff00ffffff00cccfff00ffffff00cccccc00ffffff00aaaaaa00ffffff0055555500ffffff00333fff00ffffff0033333300ffffff00000fff00ffffff000000ff00ffffff0000000000fffff0f0fffff0f0fffff000fffff000ffffccccffffccccffffccccff00cc00ffffccccccccccccffffccccaaaa8888ffffcccc0000ccccffffc0f0ffffc0f0ffffaaaaffffaaaaffffaaaaff00aa00ffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaabbbbaaaaffffaaaa33332222ffffaaaa0000aaaaffffaaaa00000000ffff5555ffff4444,0xffffffffffffff00ffffffffffff0000fffffffffff0ff00fffffffffff00000ffffffffff33ff00ffffffffff0fff00ffffffffff00ff00fffffffff0f0f0f0ffffffffccccff00ffffffffccccccccffffffffcccccc00ffffffffcccc0000ffffffffccc00000ffffffffaaaaaaaaffffffff55550000ffffffff55500000ffffffff44444444ffffffff33333300ffffffff33330000ffffffff33300000ffffffff00ff0000ffffffff00f00000ffffffff0000f0f0ffffffff00000000fffffff0ffffccc0ffffffcccccccccc]
def n0T:=0x2626262626262626
def n0R:List Nat:=[0,1,2]
def n0E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n0B:Bp n0T n0R n0E:=by decide +kernel
def n0Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok:hh0 n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t:Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[]],[1,2,5],[0,3,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp:TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg:Cf n0R n0T n0E n0t 0 3 5 n0X:=hh3 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0w:Code:=K 23 0x7c9868 1024 409 [0x851dd5b9173b47bca997c6b1b8a941]
def n0d1:=F Wd 794 (Y n0w 810 1024 [0x2f707])
def n0x1:=(B n0d1)
def n0d2:=F Wd 794 (Y n0w 810 1024 [0x934dcc9bc8b])
def n0x2:=(B n0d2)
def n0d3:=F Wd 794 (Y n0w 810 1024 [0x3f4])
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
  exact hh4 n0B q3 (by decide +kernel)
def n1T:=0x1c1c1c1c1c1c1c1c
def n1R:List Nat:=[0,1,2]
def n1E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4)]
theorem n1B:Bp n1T n1R n1E:=by decide +kernel
def n1Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok:hh0 n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[]],[2,3,4],[0,1,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp:TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg:Cf n1R n1T n1E n1t 0 3 5 n1X:=hh3 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1w:Code:=K 21 0x1f2164 1024 409 [0x141460ed2831a85197ca9f277dc5]
def n1d1:=F Wd 794 (Y n1w 810 1024 [0xb0c2])
def n1x1:=(B n1d1)
def n1d2:=F Wd 794 (Y n1w 810 1024 [0x1526cf6d76c7])
def n1x2:=(B n1d2)
def n1d3:=F Wd 794 (Y n1w 810 1024 [0x2df])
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
  have q3:L n1T 3 n1d3:=(f3 n1d3 (U 4 256 [0x63]) (by decide +kernel))
  exact hh4 n1B q3 (by decide +kernel)
def n2T:=0xc1c0c1c0c1c0c1c
def n2R:List Nat:=[0,1,2,3]
def n2E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,4,12)]
theorem n2B:Bp n2T n2R n2E:=by decide +kernel
def n2z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n2Z:List SliceD:=n2z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok:hh0 n2R n2T n2Z :=
  (show hh0 n2R n2T n2z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n2C:=(BC (JC 16 5 0x4614414314110))
def n2X:=cutIndex n2Z n2C
def n2t:Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[2,3,4,10,11],[0,1,5,6,7,8,9,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp:TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg:Cf n2R n2T n2E n2t 5 5 11 n2X:=hh3 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n2d4:=F Wd 794 (Y n2w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L:Lo n2R n2T 5:=by
  have f4:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 3) rfl rfl
  have q4:L n2T 4 n2d4:=(f4 n2d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact hh4 n2B q4 (by decide +kernel)
def n3T:=0xb8b8b8b8b8b8b8b8
def n3R:List Nat:=[0,1,2]
def n3E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n3B:Bp n3T n3R n3E:=by decide +kernel
def n3Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok:hh0 n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t:Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[],[3,4,5,7],[0,1,2,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp:TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg:Cf n3R n3T n3E n3t 0 4 4 n3X:=hh3 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3w:Code:=K 7 0x64 1024 409 [0xcaa1465d41]
def n3d2:=F Wd 794 (Y n3w 810 1024 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L:Lo n3R n3T 3:=by
  have f2:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 1) rfl rfl
  have q2:L n3T 2 n3d2:=(f2 n3d2 (U 2 512 []) (by decide +kernel))
  exact hh4 n3B q2 (by decide +kernel)
def n4T:=0x7c7c7c7c7c7c7c7c
def n4R:List Nat:=[0,1,2]
def n4E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem n4B:Bp n4T n4R n4E:=by decide +kernel
def n4Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok:hh0 n4R n4T n4Z :=
  zNil
def n4C:=(BC [])
def n4X:=cutIndex n4Z n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[],[1]],[2,3,4,5,6],[0,1,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp:TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg:Cf n4R n4T n4E n4t 0 5 3 n4X:=hh3 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4w:Code:=K 15 0x7914 1024 409 [0x50517448eb85197cab1a]
def n4d1:=F Wd 794 ((U 1024 51 [0x85117]).take 2)
def n4x1:=(B n4d1)
def n4d2:=F Wd 794 (Y n4w 810 1024 [0xb5863])
def n4x2:=(B n4d2)
def n4d3:=F Wd 794 (Y n4w 810 1024 [0x16f])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L:Lo n4R n4T 4:=by
  have f1:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 0) rfl rfl
  have q1:L n4T 1 n4d1:=(f1 n4d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n4d1.length:=by decide +kernel
  have f2:=S n4cfg (nx:=n4x1) q1 e1 rfl
  have q2:L n4T 2 n4d2:=(f2 n4d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = n4d2.length:=by decide +kernel
  have f3:=S n4cfg (nx:=n4x2) q2 e2 rfl
  have q3:L n4T 3 n4d3:=(f3 n4d3 (U 4 256 [0xb1]) (by decide +kernel))
  exact hh4 n4B q3 (by decide +kernel)
def n5T:=0x4c7c4c7c4c7c4c7c
def n5R:List Nat:=[0,1,2,3]
def n5E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,4,12)]
theorem n5B:Bp n5T n5R n5E:=by decide +kernel
def n5z0:List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n5Z:List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok:hh0 n5R n5T n5Z :=
  (show hh0 n5R n5T n5z0 from zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zNil))
def n5C:=(BC (JC 16 5 0x4614414314110))
def n5X:=cutIndex n5Z n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[2,3,4,5,6,10,11,14],[0,1,7,8,9,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg:Cf n5R n5T n5E n5t 5 8 8 n5X:=hh3 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n5d4:=F Wd 794 (Y n5w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 5:=by
  have f4:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 3) rfl rfl
  have q4:L n5T 4 n5d4:=(f4 n5d4 (U 8 170 [0x8d1000]) (by decide +kernel))
  exact hh4 n5B q4 (by decide +kernel)
def n6T:=0x5c5c5c5c5c5c5c5c
def n6R:List Nat:=[0,1,2]
def n6E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4)]
theorem n6B:Bp n6T n6R n6E:=by decide +kernel
def n6Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok:hh0 n6R n6T n6Z :=
  zNil
def n6C:=(BC [])
def n6X:=cutIndex n6Z n6C
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[2,3,4,6],[0,1,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg:Cf n6R n6T n6E n6t 0 4 4 n6X:=hh3 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6w:Code:=K 7 0x64 1024 409 [0xcaa1465d41]
def n6d2:=F Wd 794 (Y n6w 810 1024 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 3:=by
  have f2:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 1) rfl rfl
  have q2:L n6T 2 n6d2:=(f2 n6d2 (U 2 512 []) (by decide +kernel))
  exact hh4 n6B q2 (by decide +kernel)
def n7T:=0x4070407040704070
def n7R:List Nat:=[0,1,2,3]
def n7E:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,4,12)]
theorem n7B:Bp n7T n7R n7E:=by decide +kernel
def n7Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok:hh0 n7R n7T n7Z :=
  zNil
def n7C:=(BC [])
def n7X:=cutIndex n7Z n7C
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[4,5,6,14],[0,1,2,3,7,8,9,10,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp:TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg:Cf n7R n7T n7E n7t 0 4 12 n7X:=hh3 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n7d3:=F Wd 794 (Y n7w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L:Lo n7R n7T 4:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3:L n7T 3 n7d3:=(f3 n7d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n7B q3 (by decide +kernel)
def n8T:=0xaba8aba8aba8aba8
def n8R:List Nat:=[0,1,2,3]
def n8E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem n8B:Bp n8T n8R n8E:=by decide +kernel
def n8z0:List SliceD:=[(0x3333,3,[0,2,3],false)]
def n8Z:List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok:hh0 n8R n8T n8Z :=
  (show hh0 n8R n8T n8z0 from zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zNil))
def n8C:=(BC (JC 16 1 0x0))
def n8X:=cutIndex n8Z n8C
def n8t:Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[3,5,7,8,9,11,13,15],[0,1,2,4,6,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp:TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg:Cf n8R n8T n8E n8t 1 8 8 n8X:=hh3 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n8d3:=F Wd 794 (Y n8w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 4:=by
  have f3:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 2) rfl rfl
  have q3:L n8T 3 n8d3:=(f3 n8d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n8B q3 (by decide +kernel)
def n9T:=0x57f057f057f057f0
def n9R:List Nat:=[0,1,2,3]
def n9E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n9B:Bp n9T n9R n9E:=by decide +kernel
def n9z0:List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n9Z:List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:hh0 n9R n9T n9Z :=
  (show hh0 n9R n9T n9z0 from zCons (mkMap (m:=0x6421) n1B n1L (by decide +kernel)) (zNil))
def n9C:=(BC (JC 16 5 0x4314012212110))
def n9X:=cutIndex n9Z n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[4,5,6,7,8,9,10,12,14],[0,1,2,3,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg:Cf n9R n9T n9E n9t 5 9 7 n9X:=hh3 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n9d4:=F Wd 794 (Y n9w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 5:=by
  have f4:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 3) rfl rfl
  have q4:L n9T 4 n9d4:=(f4 n9d4 (U 8 170 [0x8d1000]) (by decide +kernel))
  exact hh4 n9B q4 (by decide +kernel)
def n10T:=0x54f054f054f054f0
def n10R:List Nat:=[0,1,2,3]
def n10E:List (Nat × Nat × Nat):=[(0,10,11),(1,8,10),(2,0,4),(3,2,10)]
theorem n10B:Bp n10T n10R n10E:=by decide +kernel
def n10Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok:hh0 n10R n10T n10Z :=
  zNil
def n10C:=(BC [])
def n10X:=cutIndex n10Z n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[4,5,6,7,10,12,14],[0,1,2,3,8,9,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp:TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg:Cf n10R n10T n10E n10t 0 7 9 n10X:=hh3 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n10d3:=F Wd 794 (Y n10w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L:Lo n10R n10T 4:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3:L n10T 3 n10d3:=(f3 n10d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n10B q3 (by decide +kernel)
def n11T:=0x54f057f054f057f0
def n11R:List Nat:=[0,1,2,3,4]
def n11E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8),(4,8,24)]
theorem n11B:Bp n11T n11R n11E:=by decide +kernel
def n11z0:List SliceD:=[(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccc,3,[0,2,3],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff00,4,[0,1,2,4],true),(0xffff,5,[0,1,2,3],false),(0xffff0000,4,[0,1,2,3],false)]
def n11Z:List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:hh0 n11R n11T n11Z :=
  (show hh0 n11R n11T n11z0 from zCons (mkMap (m:=0x86421) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n10B n10L (by decide +kernel)) (zNil))))))))
def n11C:=(IC 16 (BC (JC 64 16 0x61021829810094585a8168059c165050c1400488121040)) (BC (JC 64 7 0x1a8965270a19e9854009169)))
def n11X:=cutIndex n11Z n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[]],[4,5,6,7,8,9,10,12,14,20,21,22,23,26,28,30],[0,1,2,3,11,13,15,16,17,18,19,24,25,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 23 16 16 n11X:=hh3 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11w:Code:=K 39 0x7f02e27944 1024 409 [0x8ea1f2e22d65e3f85080cab1bbc22b85d1d0a31dc7141c6ad4]
def n11h:Code:=K 47 0x7e342f2631e0 32 819 [0xa49d08a1ed01cc520c4c486d552e77]
def n11d2:=F Wd 794 ((U 1024 51 [0x22b85d41]).take 3)
def n11x2:=(B n11d2)
def n11d3:=F Wd 794 (Y n11w 810 1024 [0xb7f940d56])
def n11x3:=(B n11d3)
def n11d4:=F Wd 794 (Y n11w 810 1024 [0x8611837f52ffccfd5d40df53175dd22ea7e0aeee637d56])
def n11x4:=(B n11d4)
def n11d5:=F Wd 794 (Y n11w 810 1024 [0x21bea62eba81d7740ea7e075d731d756])
def n11x5:=(B n11d5)
def n11d6:=F Wd 794 (Y n11w 810 1024 [0x10eba])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 7:=by
  have f2:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 1) rfl rfl
  have q2:L n11T 2 n11d2:=(f2 n11d2 (U 2 512 []) (by decide +kernel))
  have e2:1 = n11d2.length:=by decide +kernel
  have f3:=S n11cfg (nx:=n11x2) q2 e2 rfl
  have q3:L n11T 3 n11d3:=(f3 n11d3 (U 32 102 [0x2f7]) (by decide +kernel))
  have e3:2 = n11d3.length:=by decide +kernel
  have f4:=S n11cfg (nx:=n11x3) q3 e3 rfl
  have q4:L n11T 4 n11d4:=(f4 n11d4 (U 32 102 [0x2f1c26f8]) (by decide +kernel))
  have e4:9 = n11d4.length:=by decide +kernel
  have f5:=S n11cfg (nx:=n11x4) q4 e4 rfl
  have q5:L n11T 5 n11d5:=(f5 n11d5 (U 32 102 [0x5e1073bf07bd2d10761753b3356b9ad5e5d2d8cd616a52d4ad800b94b245ba436bbd8a4dcd5dad742cf3a72d6]) (by decide +kernel))
  have e5:6 = n11d5.length:=by decide +kernel
  have f6:=S n11cfg (nx:=n11x5) q5 e5 rfl
  have q6:L n11T 6 n11d6:=(f6 n11d6 (Y n11h 23 32 [0x2ae24924b62580ec76db6f236db6df06edb6db745b6db6d]) (by decide +kernel))
  exact hh4 n11B q6 (by decide +kernel)
def n12T:=0xf3e0f3e0f3e0f3e0
def n12R:List Nat:=[0,1,2,3]
def n12E:List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
theorem n12B:Bp n12T n12R n12E:=by decide +kernel
def n12Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok:hh0 n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIndex n12Z n12C
def n12t:Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[5,6,7,8,9,12,13,14,15],[0,1,2,3,4,10,11])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp:TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg:Cf n12R n12T n12E n12t 0 9 7 n12X:=hh3 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n12d3:=F Wd 794 (Y n12w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L:Lo n12R n12T 4:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3:L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n12B q3 (by decide +kernel)
def n13T:=0xf380f380f380f380
def n13R:List Nat:=[0,1,2,3]
def n13E:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem n13B:Bp n13T n13R n13E:=by decide +kernel
def n13Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok:hh0 n13R n13T n13Z :=
  zNil
def n13C:=(BC [])
def n13X:=cutIndex n13Z n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[7,8,9,12,13,14,15],[0,1,2,3,4,5,6,10,11])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 0 7 9 n13X:=hh3 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n13d3:=F Wd 794 (Y n13w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 4:=by
  have f3:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 2) rfl rfl
  have q3:L n13T 3 n13d3:=(f3 n13d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n13B q3 (by decide +kernel)
def n14T:=0xf3a0f3a0f3a0f3a0
def n14R:List Nat:=[0,1,2,3]
def n14E:List (Nat × Nat × Nat):=[(0,4,5),(1,8,10),(2,1,5),(3,0,8)]
theorem n14B:Bp n14T n14R n14E:=by decide +kernel
def n14Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok:hh0 n14R n14T n14Z :=
  zNil
def n14C:=(BC [])
def n14X:=cutIndex n14Z n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[5,7,8,9,12,13,14,15],[0,1,2,3,4,6,10,11])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp:TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg:Cf n14R n14T n14E n14t 0 8 8 n14X:=hh3 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n14d3:=F Wd 794 (Y n14w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L:Lo n14R n14T 4:=by
  have f3:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 2) rfl rfl
  have q3:L n14T 3 n14d3:=(f3 n14d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n14B q3 (by decide +kernel)
def n15T:=0xff0fa800ff0fa800
def n15R:List Nat:=[0,1,2,3,4]
def n15E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,0,16)]
theorem n15B:Bp n15T n15R n15E:=by decide +kernel
def n15z0:List SliceD:=[(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false)]
def n15Z:List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok:hh0 n15R n15T n15Z :=
  (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x86421) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n14B n14L (by decide +kernel)) (zNil))))
def n15C:=(BC (JC 32 3 0x2200))
def n15X:=cutIndex n15Z n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[]],[11,13,15,16,17,18,19,24,25,26,27,28,29,30,31],[0,1,2,3,4,5,7,8,9,10,12,14,20,21,22,23])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp:TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg:Cf n15R n15T n15E n15t 3 15 16 n15X:=hh3 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15w:Code:=K 17 0x1ca70 1024 409 [0x23f85197c69414741ecaad4]
def n15d4:=F Wd 794 (Y n15w 810 1024 [0x4eef49dd6])
def n15x4:=(B n15d4)
def n15d5:=F Wd 794 (Y n15w 810 1024 [0x9dd1])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L:Lo n15R n15T 6:=by
  have f4:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 3) rfl rfl
  have q4:L n15T 4 n15d4:=(f4 n15d4 (U 2 512 []) (by decide +kernel))
  have e4:2 = n15d4.length:=by decide +kernel
  have f5:=S n15cfg (nx:=n15x4) q4 e4 rfl
  have q5:L n15T 5 n15d5:=(f5 n15d5 (U 8 170 [0x44a458100]) (by decide +kernel))
  exact hh4 n15B q5 (by decide +kernel)
def n16T:=0x4cfe4cfe4cfe4cfe
def n16R:List Nat:=[0,1,2,3]
def n16E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n16B:Bp n16T n16R n16E:=by decide +kernel
def n16Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok:hh0 n16R n16T n16Z :=
  zNil
def n16C:=(BC [])
def n16X:=cutIndex n16Z n16C
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[1,2,3,4,5,6,7,10,11,14],[0,8,9,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp:TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg:Cf n16R n16T n16E n16t 0 10 6 n16X:=hh3 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n16d4:=F Wd 794 (Y n16w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L:Lo n16R n16T 5:=by
  have f4:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 3) rfl rfl
  have q4:L n16T 4 n16d4:=(f4 n16d4 (U 2 512 []) (by decide +kernel))
  exact hh4 n16B q4 (by decide +kernel)
def n17T:=0x4e4e4e4e4e4e4e4e
def n17R:List Nat:=[0,1,2]
def n17E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n17B:Bp n17T n17R n17E:=by decide +kernel
def n17Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:hh0 n17R n17T n17Z :=
  zNil
def n17C:=(BC [])
def n17X:=cutIndex n17Z n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[1,2,3,6],[0,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 0 4 4 n17X:=hh3 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17w:Code:=K 7 0x64 1024 409 [0xcaa1465d41]
def n17d2:=F Wd 794 (Y n17w 810 1024 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 3:=by
  have f2:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 1) rfl rfl
  have q2:L n17T 2 n17d2:=(f2 n17d2 (U 2 512 []) (by decide +kernel))
  exact hh4 n17B q2 (by decide +kernel)
def n18T:=0x5cfe5cfe5cfe5cfe
def n18R:List Nat:=[0,1,2,3]
def n18E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n18B:Bp n18T n18R n18E:=by decide +kernel
def n18z0:List SliceD:=[(0x3333,3,[0,2,3],false),(0xff00,3,[0,1,2],false)]
def n18Z:List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok:hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x6402) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n6B n6L (by decide +kernel)) (zNil)))
def n18C:=(BC (JC 16 2 0x8))
def n18X:=cutIndex n18Z n18C
def n18t:Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[[]],[1,2,3,4,5,6,7,10,11,12,14],[0,8,9,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp:TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg:Cf n18R n18T n18E n18t 2 11 5 n18X:=hh3 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18w:Code:=K 15 0x7924 1024 409 [0xcab1a8b51d8fd9785141]
def n18d3:=F Wd 794 (Y n18w 810 1024 [0x6dc3c43])
def n18x3:=(B n18d3)
def n18d4:=F Wd 794 (Y n18w 810 1024 [0x6c4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L:Lo n18R n18T 5:=by
  have f3:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 2) rfl rfl
  have q3:L n18T 3 n18d3:=(f3 n18d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n18d3.length:=by decide +kernel
  have f4:=S n18cfg (nx:=n18x3) q3 e3 rfl
  have q4:L n18T 4 n18d4:=(f4 n18d4 (U 4 256 [0x72]) (by decide +kernel))
  exact hh4 n18B q4 (by decide +kernel)
def n19T:=0x40fa40fa40fa40fa
def n19R:List Nat:=[0,1,2,3]
def n19E:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,1,9)]
theorem n19B:Bp n19T n19R n19E:=by decide +kernel
def n19Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok:hh0 n19R n19T n19Z :=
  zNil
def n19C:=(BC [])
def n19X:=cutIndex n19Z n19C
def n19t:Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,3,4,5,6,7,14],[0,2,8,9,10,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp:TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg:Cf n19R n19T n19E n19t 0 7 9 n19X:=hh3 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n19d3:=F Wd 794 (Y n19w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L:Lo n19R n19T 4:=by
  have f3:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 2) rfl rfl
  have q3:L n19T 3 n19d3:=(f3 n19d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n19B q3 (by decide +kernel)
def n20T:=0x54f0fffa54f0fffa
def n20R:List Nat:=[0,1,2,3,4]
def n20E:List (Nat × Nat × Nat):=[(0,0,1),(1,24,26),(2,0,4),(3,0,8),(4,1,17)]
theorem n20B:Bp n20T n20R n20E:=by decide +kernel
def n20z0:List SliceD:=[(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xffff0000,4,[0,1,2,3],false)]
def n20Z:List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok:hh0 n20R n20T n20Z :=
  (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x86402) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n10B n10L (by decide +kernel)) (zNil)))))
def n20C:=(BC (JC 32 8 0x454b0270449214c100))
def n20X:=cutIndex n20Z n20C
def n20t:Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[[]],[1,3,4,6,8,9,10,11,13,15,20,21,22,23,26,28],[0,2,16,17,18,19,24,25,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp:TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg:Cf n20R n20T n20E n20t 8 16 11 n20X:=hh3 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20w:Code:=K 57 0x1cf932726465a64 1024 409 [0x2d48fe508c22a89620589324851d3f8ee218801dc6b15a1465d41c6b1dcab1ec72b69de6d]
def n20h:Code:=K 17 0x19d90 16 1024 [0x85764321]
def n20d4:=F Wd 794 (Y n20w 810 1024 [0xf672d9d9dc3fdc00f1f69ca7670d])
def n20x4:=(B n20d4)
def n20d5:=F Wd 794 (Y n20w 810 1024 [0x3d023c0f1dbdc7774e53b394d9d9cbacece4d67672ab3b39159d9cb2cece49676728b3b3905])
def n20x5:=(B n20d5)
def n20d6:=F Wd 794 (Y n20w 810 1024 [0xf672])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L:Lo n20R n20T 7:=by
  have f4:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 3) rfl rfl
  have q4:L n20T 4 n20d4:=(f4 n20d4 (U 2 512 []) (by decide +kernel))
  have e4:6 = n20d4.length:=by decide +kernel
  have f5:=S n20cfg (nx:=n20x4) q4 e4 rfl
  have q5:L n20T 5 n20d5:=(f5 n20d5 (Y n20h 8 16 [0x9edd499e0cb62c70ccce696dcc875c]) (by decide +kernel))
  have e5:13 = n20d5.length:=by decide +kernel
  have f6:=S n20cfg (nx:=n20x5) q5 e5 rfl
  have q6:L n20T 6 n20d6:=(f6 n20d6 (Y n20h 8 32 [0x297ba4b15c96aa28ffcffff3dcf7416a866bd4a62afcf]) (by decide +kernel))
  exact hh4 n20B q6 (by decide +kernel)
def n21T:=0xc3e0c3e0c3e0c3e
def n21R:List Nat:=[0,1,2,3]
def n21E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n21B:Bp n21T n21R n21E:=by decide +kernel
def n21z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n21Z:List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok:hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n21C:=(BC (JC 16 3 0x4314110))
def n21X:=cutIndex n21Z n21C
def n21t:Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[1,2,3,4,5,10,11],[0,6,7,8,9,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp:TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg:Cf n21R n21T n21E n21t 3 7 9 n21X:=hh3 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n21d4:=F Wd 794 (Y n21w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L:Lo n21R n21T 5:=by
  have f4:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 3) rfl rfl
  have q4:L n21T 4 n21d4:=(f4 n21d4 (U 4 256 [0x9000]) (by decide +kernel))
  exact hh4 n21B q4 (by decide +kernel)
def n22T:=0x3a3a3a3a3a3a3a3a
def n22R:List Nat:=[0,1,2]
def n22E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n22B:Bp n22T n22R n22E:=by decide +kernel
def n22Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok:hh0 n22R n22T n22Z :=
  zNil
def n22C:=(BC [])
def n22X:=cutIndex n22Z n22C
def n22t:Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[1,3,4,5],[0,2,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp:TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg:Cf n22R n22T n22E n22t 0 4 4 n22X:=hh3 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22w:Code:=K 7 0x64 1024 409 [0xcaa1465d41]
def n22d2:=F Wd 794 (Y n22w 810 1024 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L:Lo n22R n22T 3:=by
  have f2:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 1) rfl rfl
  have q2:L n22T 2 n22d2:=(f2 n22d2 (U 2 512 []) (by decide +kernel))
  exact hh4 n22B q2 (by decide +kernel)
def n23T:=0x3a003a003a003a
def n23R:List Nat:=[0,1,2,3]
def n23E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n23B:Bp n23T n23R n23E:=by decide +kernel
def n23Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok:hh0 n23R n23T n23Z :=
  zNil
def n23C:=(BC [])
def n23X:=cutIndex n23Z n23C
def n23t:Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[1,3,4,5],[0,2,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp:TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg:Cf n23R n23T n23E n23t 0 4 12 n23X:=hh3 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n23d3:=F Wd 794 (Y n23w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L:Lo n23R n23T 4:=by
  have f3:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 2) rfl rfl
  have q3:L n23T 3 n23d3:=(f3 n23d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n23B q3 (by decide +kernel)
def n24T:=0xf003fa00f003fa
def n24R:List Nat:=[0,1,2,3,4]
def n24E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,1,17)]
theorem n24B:Bp n24T n24R n24E:=by decide +kernel
def n24z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false)]
def n24Z:List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok:hh0 n24R n24T n24Z :=
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x86420) n2B n2L (by decide +kernel)) (zNil))
def n24C:=(BC (JC 16 9 0x6716516216114314012212110))
def n24X:=cutIndex n24Z n24C
def n24t:Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[1,3,4,5,6,7,8,9,20,21,22,23],[0,2,10,11,12,13,14,15,16,17,18,19,24,25,28,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp:TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg:Cf n24R n24T n24E n24t 9 12 16 n24X:=hh3 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24w:Code:=K 11 0x724 1024 409 [0x8fe1465d41caad4]
def n24d5:=F Wd 794 (Y n24w 810 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L:Lo n24R n24T 6:=by
  have f5:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 4) rfl rfl
  have q5:L n24T 5 n24d5:=(f5 n24d5 (U 16 128 [0x87654321000000]) (by decide +kernel))
  exact hh4 n24B q5 (by decide +kernel)
def n25T:=0xefc0efc0efc0efc0
def n25R:List Nat:=[0,1,2,3]
def n25E:List (Nat × Nat × Nat):=[(0,12,13),(1,4,6),(2,2,6),(3,0,8)]
theorem n25B:Bp n25T n25R n25E:=by decide +kernel
def n25Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok:hh0 n25R n25T n25Z :=
  zNil
def n25C:=(BC [])
def n25X:=cutIndex n25Z n25C
def n25t:Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[6,7,8,9,10,11,13,14,15],[0,1,2,3,4,5,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp:TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg:Cf n25R n25T n25E n25t 0 9 7 n25X:=hh3 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n25d3:=F Wd 794 (Y n25w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L:Lo n25R n25T 4:=by
  have f3:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 2) rfl rfl
  have q3:L n25T 3 n25d3:=(f3 n25d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n25B q3 (by decide +kernel)
def n26T:=0x3ffa3ffa3ffa3ffa
def n26R:List Nat:=[0,1,2,3]
def n26E:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
theorem n26B:Bp n26T n26R n26E:=by decide +kernel
def n26z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n26Z:List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok:hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x6420) n4B n4L (by decide +kernel)) (zNil))
def n26C:=(BC (JC 16 5 0x4314012312010))
def n26X:=cutIndex n26Z n26C
def n26t:Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,3,4,5,6,7,8,9,10,11,12,13],[0,2,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp:TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg:Cf n26R n26T n26E n26t 5 12 4 n26X:=hh3 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n26d4:=F Wd 794 (Y n26w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L:Lo n26R n26T 5:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4:L n26T 4 n26d4:=(f4 n26d4 (U 8 170 [0x8d1000]) (by decide +kernel))
  exact hh4 n26B q4 (by decide +kernel)
def n27T:=0x10f03ffa10f03ffa
def n27R:List Nat:=[0,1,2,3,4]
def n27E:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,0,8),(4,1,17)]
theorem n27B:Bp n27T n27R n27E:=by decide +kernel
def n27z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],true),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xff00ff00,4,[0,1,2,4],true),(0xffff,5,[0,1,2,3],false)]
def n27Z:List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok:hh0 n27R n27T n27Z :=
  (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x86420) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n26B n26L (by decide +kernel)) (zNil)))))))
def n27C:=(IC 16 (BC (JC 64 16 0x8a67a992947a512941a4859a0881840043050012304801)) (BC (JC 64 10 0x65659418e47aa288c261663d05a6a0586941659e9)))
def n27X:=cutIndex n27Z n27C
def n27t:Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[[]],[1,3,4,6,7,8,9,10,11,12,13,20,21,22,23,28],[0,2,14,15,16,17,18,19,24,25,26,27,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp:TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg:Cf n27R n27T n27E n27t 26 16 15 n27X:=hh3 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27w:Code:=K 129 0x1cafc93271392738e8b27c874c5b27264 1024 409 [0x2d48fe14504b62c49724ee98d206779654642b0a2feb5eb69dcb5200645ccb4c6f1ac756ec716685dbec7f1e5c15b39026b762a520b8ca9975dae86ed473baf07f8ed801fc701bd6f1b75d0e939ce6394e2]
def n27h:Code:=K 53 0x1b7589a1db1a84 32 819 [0x6902c45596b272b84a9059f072eb419887]
def n27d3:=F Wd 794 (Y n27w 810 1024 [0x1b8bab16ee0f2])
def n27x3:=(B n27d3)
def n27d4_0:=F Wd 794 (Y n27w 810 1024 [0x67f1623b57709616eef2eeea17776e7777477c8a45d902ddd82f8b774c5e2dea49e2ddc19eee58685bd4e5dea5cef4c4f7b30442d608a75a9e7640f45bb96102,0x7bb78ab8baaee107bbb257c8a45d577b16bbde2632ddd32eeee10c5bb83381bbb2406eece01bbb2806760cc01bd84c13776400ddde5dddb9dddd1df1d938ddd,0xf74cbbd8277778eeee17775ae4ddd6909bd8277778eeeb571bbbc7775ad0ddd90777441ddde077b031ddd6077ba057b28277c7d738de3bbb40])
def n27d4_1:=F Wd 794 (Y n27w 810 1024 [0x7baa030ddd58c1])
def n27d4:=(n27d4_0 ++ n27d4_1)
def n27x4:=(I 64 (B n27d4_0) (B n27d4_1))
def n27d5_0:=F Wd 794 (Y n27w 810 1024 [0x16eea5ce21debd822bbbc2bbad4f775137677764e777640f7a9242d16eea484ec6eea68e21d4577785775a9eeea270ceeec9ceeec81026eea484ac6eea4838c,0x7ba9245b1bba924431bba924231bba9cbbba64aeef5ec115dde15ddc25775a9eeea0c7bbb273bbb20685bbad4f7a92a3bbb207bd49a1216eea4862c6e93a93d1,0xf75a950ddde15dd6a70377660988eec998c6212b1df5dbcaaeec27bbb2a3bbb380e37765859452212b1e2e2317e17d76f2abbb09eeeca8eeece002ddd84964c6,0x1eea4a36c6f608aeef0a])
def n27d5_1:=F Wd 794 (Y n27w 810 1024 [0x1b2aaeec1ac57760862bbbb157760162947c5c462fc3177609c4775906710958efaede557761c77760f28a442563c5c462fc2faede557760d77760b6b3bba9319,0xf75393775109bba971bba9a1bba63be452315dec4ade625f12b698948f7d771d33aee36675d9c7aee22675dc42cebb])
def n27d5:=(n27d5_0 ++ n27d5_1)
def n27x5:=(I 64 (B n27d5_0) (B n27d5_1))
def n27d6:=F Wd 794 (Y n27w 810 1024 [0x2a2910958f17118bf0bebb7955dd8277778eeeb52ddd4950ddd49c0ddd938ddd902ddd49a16eea490b77525a2ddd4902])
def n27x6:=(B n27d6)
def n27d7:=F Wd 794 (Y n27w 810 1024 [0x3dd49])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L:Lo n27R n27T 8:=by
  have f3:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 2) rfl rfl
  have q3:L n27T 3 n27d3:=(f3 n27d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n27d3.length:=by decide +kernel
  have f4:=S n27cfg (nx:=n27x3) q3 e3 rfl
  have q4:L n27T 4 n27d4:=(A (f4 n27d4_0 (U 32 102 [0x36fd6af6]) (by decide +kernel)) (f4 n27d4_1 (U 32 102 [0x1b]) (by decide +kernel)))
  have e4:66 = n27d4.length:=by decide +kernel
  have f5:=S n27cfg (nx:=n27x4) q4 e4 rfl
  have q5:L n27T 5 n27d5:=(A (f5 n27d5_0 (U 128 73 [0xa810f8d4e055860a8520410489920e743873670413104c994262020731204d30549f4101449036405509402c204306a307054004f302c1b102a42080a18208,0x50b3830c9a6c6cc0c025850c3544b84144850c104490e143090814308b15ac840af2c850c10404b088286055c33bad3405576f042306cc30502b1c1e18fc286,0x10107477a1c6403cd42850c182ca0d14344841431060e8d2e44b4306]) (by decide +kernel)) (f5 n27d5_1 (U 128 73 [0x308ea20070e9df860a182c60c142060a264060b043050ef830548743050cd02ae5e156860a3c7a384da1850a1833a889ad390a35c1c18dc2816a182b55a19e88,0x43619d759544080e1d5d4414d952554441363414cf2e5cfcb0c182852c592db]) (by decide +kernel)))
  have e5:105 = n27d5.length:=by decide +kernel
  have f6:=S n27cfg (nx:=n27x5) q5 e5 rfl
  have q6:L n27T 6 n27d6:=(f6 n27d6 (Y n27h 26 256 [0x47700f9bbe38069c121240c83607d13b87715e499564d94e4b947972f0ee6ec6b71c6f291909fd80f4b39dc43f0ee418e63ff10ee98037f7148c83debffa45c,0xd5aa39a4f54d331d1f44ea8a918a878a8d8a858a8b8a924fda492248a90a0c30759ae739a66ff0d6f1f34e758049c6923ccc86dec17a7bc24c030c000c733ccb,0x764ded7afa459f5cbd2919a99aae85aa7366c9b3bb75f779f796bd1b2148cd2c4d82c587751cb1ae027658650c64dc603266327e32491258f492432435525d2b,0x92512979249cdd59beaaff51d557eacbf527a93d4a946c5952a3fb0e54df33d7f5cc924953c924a24aecc1ecadecbdeca9ecbbec4ec4ec65ac69babe87ab7364,0xcd9b24d9335e23f7b46b9f227ecbad451d28baef4d366cd9244d4ab6cceb01afe1bdefe3bceb013b64d135cd20e8a2b7958dabd9b3314e336620d9fcc7380c99,0x46aa3b3e93b0fb365adac8375d73ff75bf45150d9b48d83e9d24d9b249b8bf1c003bc00d7a08a20808faffb36716e5deef76c87deeb6e1ab5a8a3a4046d7ba5,0x11dddc3b90301c30d9a08a208095b17b3610fc06b0ed95fdddc43f7252d145a3235]) (by decide +kernel))
  have e6:17 = n27d6.length:=by decide +kernel
  have f7:=S n27cfg (nx:=n27x6) q6 e6 rfl
  have q7:L n27T 7 n27d7:=(f7 n27d7 (U 64 85 [0x25ba8925aa4975c9e41851857c61468c5786146885244a04844984804944144184]) (by decide +kernel))
  exact hh4 n27B q7 (by decide +kernel)
def n28T:=0x103a103a103a103a
def n28R:List Nat:=[0,1,2,3]
def n28E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n28B:Bp n28T n28R n28E:=by decide +kernel
def n28z0:List SliceD:=[(0x3333,3,[0,2,3],false),(0xff,3,[0,1,2],false)]
def n28Z:List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok:hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x6402) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x642) n22B n22L (by decide +kernel)) (zNil)))
def n28C:=(BC (JC 16 2 0x8))
def n28X:=cutIndex n28Z n28C
def n28t:Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[[],[1,0,2,1]],[1,3,4,5,12],[0,2,6,7,8,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp:TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg:Cf n28R n28T n28E n28t 2 5 11 n28X:=hh3 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28w:Code:=K 11 0x724 1024 409 [0x5072a8fc5685197]
def n28d3:=F Wd 794 (Y n28w 810 1024 [0x639])
def n28x3:=(B n28d3)
def n28d4:=F Wd 794 (Y n28w 810 1024 [0x6c7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L:Lo n28R n28T 5:=by
  have f3:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 2) rfl rfl
  have q3:L n28T 3 n28d3:=(f3 n28d3 (U 2 512 []) (by decide +kernel))
  have e3:1 = n28d3.length:=by decide +kernel
  have f4:=S n28cfg (nx:=n28x3) q3 e3 rfl
  have q4:L n28T 4 n28d4:=(f4 n28d4 (U 4 256 [0xd8]) (by decide +kernel))
  exact hh4 n28B q4 (by decide +kernel)
def n29T:=0x33fa33fa33fa33fa
def n29R:List Nat:=[0,1,2,3]
def n29E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem n29B:Bp n29T n29R n29E:=by decide +kernel
def n29z0:List SliceD:=[(0x5555,3,[1,2,3],false)]
def n29Z:List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok:hh0 n29R n29T n29Z :=
  (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x6420) n6B n6L (by decide +kernel)) (zNil))
def n29C:=(BC (JC 16 1 0x0))
def n29X:=cutIndex n29Z n29C
def n29t:Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[1,3,4,5,6,7,8,9,12,13],[0,2,10,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp:TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg:Cf n29R n29T n29E n29t 1 10 6 n29X:=hh3 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n29d3:=F Wd 794 (Y n29w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L:Lo n29R n29T 4:=by
  have f3:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 2) rfl rfl
  have q3:L n29T 3 n29d3:=(f3 n29d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n29B q3 (by decide +kernel)
def n30T:=0x11f011f011f011f0
def n30R:List Nat:=[0,1,2,3]
def n30E:List (Nat × Nat × Nat):=[(0,8,9),(1,8,10),(2,0,4),(3,0,8)]
theorem n30B:Bp n30T n30R n30E:=by decide +kernel
def n30z0:List SliceD:=[(0x5555,3,[1,2,3],false)]
def n30Z:List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok:hh0 n30R n30T n30Z :=
  (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x6420) n6B n6L (by decide +kernel)) (zNil))
def n30C:=(BC (JC 16 1 0x0))
def n30X:=cutIndex n30Z n30C
def n30t:Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[],[4,5,6,7,8,12],[0,1,2,3,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp:TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg:Cf n30R n30T n30E n30t 1 6 10 n30X:=hh3 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n30d3:=F Wd 794 (Y n30w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L:Lo n30R n30T 4:=by
  have f3:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 2) rfl rfl
  have q3:L n30T 3 n30d3:=(f3 n30d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n30B q3 (by decide +kernel)
def n31T:=0x11f033fa11f033fa
def n31R:List Nat:=[0,1,2,3,4]
def n31E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,1,17)]
theorem n31B:Bp n31T n31R n31E:=by decide +kernel
def n31z0:List SliceD:=[(0x5555,3,[1,2,3],false),(0xaaaaaaaa,4,[1,2,3,4],true),(0x33333333,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xffff,4,[0,1,2,3],false),(0xffff0000,4,[0,1,2,3],false)]
def n31Z:List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok:hh0 n31R n31T n31Z :=
  (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0x6420) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n30B n30L (by decide +kernel)) (zNil)))))))
def n31C:=(BC (JC 64 13 0x11d9626686066020061191454506245811))
def n31X:=cutIndex n31Z n31C
def n31t:Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[[]],[1,3,4,5,6,7,8,9,12,13,20,21,22,23,24,28],[0,2,10,11,14,15,16,17,18,19,25,26,27,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp:TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg:Cf n31R n31T n31E n31t 13 16 16 n31X:=hh3 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31w:Code:=K 29 0x1d2e49c4 1024 409 [0x23f65eb65072ac721f3171b079322e31ab5214]
def n31h:Code:=K 27 0x738a5c4 16 1024 [0xd59087cb243a61]
def n31d4:=F Wd 794 (Y n31w 810 1024 [0x13f77943f4950fb33d363c5e647eec78ac1])
def n31x4:=(B n31d4)
def n31d5:=F Wd 794 (Y n31w 810 1024 [0x30fdd5c5de538acb8ba1])
def n31x5:=(B n31d5)
def n31d6:=F Wd 794 (Y n31w 810 1024 [0x19c5d])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L:Lo n31R n31T 7:=by
  have f4:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 3) rfl rfl
  have q4:L n31T 4 n31d4:=(f4 n31d4 (U 8 170 [0x4]) (by decide +kernel))
  have e4:7 = n31d4.length:=by decide +kernel
  have f5:=S n31cfg (nx:=n31x4) q4 e4 rfl
  have q5:L n31T 5 n31d5:=(f5 n31d5 (U 32 102 [0x2924388dd34cde031d2902028645af109905b9a1398215a808]) (by decide +kernel))
  have e5:4 = n31d5.length:=by decide +kernel
  have f6:=S n31cfg (nx:=n31x5) q5 e5 rfl
  have q6:L n31T 6 n31d6:=(f6 n31d6 (Y n31h 13 32 [0x2a88adb6db876ea9deaaaa96f497f598986dbaa]) (by decide +kernel))
  exact hh4 n31B q6 (by decide +kernel)
def n32T:=0x3faa3faa3faa3faa
def n32R:List Nat:=[0,1,2,3]
def n32E:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,10,14),(3,0,8)]
theorem n32B:Bp n32T n32R n32E:=by decide +kernel
def n32z0:List SliceD:=[(0xcccc,3,[0,2,3],false)]
def n32Z:List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok:hh0 n32R n32T n32Z :=
  (show hh0 n32R n32T n32z0 from zCons (mkMap (m:=0x6412) n22B n22L (by decide +kernel)) (zNil))
def n32C:=(BC (JC 16 1 0x0))
def n32X:=cutIndex n32Z n32C
def n32t:Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[1,3,5,7,8,9,10,11,12,13],[0,2,4,6,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp:TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg:Cf n32R n32T n32E n32t 1 10 6 n32X:=hh3 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32w:Code:=K 9 0x1c4 1024 409 [0x1975072a8fe14]
def n32d3:=F Wd 794 (Y n32w 810 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L:Lo n32R n32T 4:=by
  have f3:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 2) rfl rfl
  have q3:L n32T 3 n32d3:=(f3 n32d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n32B q3 (by decide +kernel)
def n33T:=0x1000100010001000
def n33R:List Nat:=[0,1,2,3]
def n33E:List (Nat × Nat × Nat):=[(0,12,13),(1,12,14),(2,8,12),(3,4,12)]
theorem n33B:Bp n33T n33R n33E:=by decide +kernel
theorem n33L:Lo n33R n33T 3:=lowCount n33B (by decide)
def n34T:=0x10003faa10003faa
def n34R:List Nat:=[0,1,2,3,4]
def n34E:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,10,14),(3,0,8),(4,1,17)]
theorem n34B:Bp n34T n34R n34E:=by decide +kernel
def n34z0:List SliceD:=[(0x55555555,4,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,4,[0,1,2,4],true),(0xffff,4,[0,1,2,3],false),(0xffff0000,3,[0,1,2,3],false)]
def n34Z:List SliceD:=n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok:hh0 n34R n34T n34Z :=
  (show hh0 n34R n34T n34z0 from zCons (mkMap (m:=0x86420) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n33B n33L (by decide +kernel)) (zNil))))))))
def n34C:=(BC (JC 64 11 0x30a202100199965651d944658))
def n34X:=cutIndex n34Z n34C
def n34t:Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,28],[0,2,4,6,14,15,17,19,20,21,23,24,25,26,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp:TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg:Cf n34R n34T n34E n34t 11 11 16 n34X:=hh3 n34B n34tp (hh1 _ _) (by decide +kernel)
def n34w:Code:=K 49 0x1e3b2724e4760 1024 409 [0x214c6a3fc6ee88e23582dfd5b4b2206ee5d9483b8b80a1fe65c20cab1c506d4]
def n34h:Code:=K 23 0x758694 16 1024 [0x6a94b753821]
def n34d3:=F Wd 794 (Y n34w 810 1024 [0x41ee5c7d538d15])
def n34x3:=(B n34d3)
def n34d4:=F Wd 794 (Y n34w 810 1024 [0x23fee5c6b4c39bfd18deca31e8c5aa7078c78a99718aaae0f2e9ea925c62b6])
def n34x4:=(B n34d4)
def n34d5:=F Wd 794 (Y n34w 810 1024 [0x328ffbb47e618f747e2a71ff265c7ea971ff225c7eb6])
def n34x5:=(B n34d5)
def n34d6:=F Wd 794 (Y n34w 810 1024 [0x11ff2])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L:Lo n34R n34T 7:=by
  have f3:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 2) rfl rfl
  have q3:L n34T 3 n34d3:=(f3 n34d3 (U 2 512 []) (by decide +kernel))
  have e3:3 = n34d3.length:=by decide +kernel
  have f4:=S n34cfg (nx:=n34x3) q3 e3 rfl
  have q4:L n34T 4 n34d4:=(f4 n34d4 (U 16 128 [0xdcbcc21d]) (by decide +kernel))
  have e4:12 = n34d4.length:=by decide +kernel
  have f5:=S n34cfg (nx:=n34x4) q4 e4 rfl
  have q5:L n34T 5 n34d5:=(f5 n34d5 (U 32 102 [0x721aa31ccc31c9a800172421d1820283a847085e839e0f6204832827109ac31cb622c67a1c84]) (by decide +kernel))
  have e5:8 = n34d5.length:=by decide +kernel
  have f6:=S n34cfg (nx:=n34x5) q5 e5 rfl
  have q6:L n34T 6 n34d6:=(f6 n34d6 (Y n34h 11 32 [0x318c4ffffffe0fb5ba4de6b7adeeffffd3a8b4e6a57ffeaba]) (by decide +kernel))
  exact hh4 n34B q6 (by decide +kernel)
def n35T:=0xeeefccc0eeefccc0
def n35R:List Nat:=[0,1,2,3,4]
def n35E:List (Nat × Nat × Nat):=[(0,20,21),(1,4,6),(2,2,6),(3,2,10),(4,0,16)]
theorem n35B:Bp n35T n35R n35E:=by decide +kernel
def n35z0:List SliceD:=[(0x55555555,4,[1,2,3,4],false)]
def n35Z:List SliceD:=n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok:hh0 n35R n35T n35Z :=
  (show hh0 n35R n35T n35z0 from zCons (mkMap (m:=0x86420) n8B n8L (by decide +kernel)) (zNil))
def n35C:=(BC (JC 16 1 0x451))
def n35X:=cutIndex n35Z n35C
def n35t:Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[],[6,7,10,11,14,15,16,17,18,19,21,22,25,26,29,30],[0,1,2,3,4,5,8,9,12,13,20,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp:TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg:Cf n35R n35T n35E n35t 1 16 13 n35X:=hh3 n35B n35tp (hh1 _ _) (by decide +kernel)
def n35w:Code:=K 11 0x724 1024 409 [0x8fe1465d41caad4]
def n35d4:=F Wd 794 (Y n35w 810 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L:Lo n35R n35T 5:=by
  have f4:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 3) rfl rfl
  have q4:L n35T 4 n35d4:=(f4 n35d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n35B q4 (by decide +kernel)
def n36T:=0x333fffaa333fffaa
def n36R:List Nat:=[0,1,2,3,4]
def n36E:List (Nat × Nat × Nat):=[(0,0,1),(1,20,22),(2,18,22),(3,0,8),(4,0,16)]
theorem n36B:Bp n36T n36R n36E:=by decide +kernel
def n36z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false)]
def n36Z:List SliceD:=n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok:hh0 n36R n36T n36Z :=
  (show hh0 n36R n36T n36z0 from zCons (mkMap (m:=0x86420) n9B n9L (by decide +kernel)) (zNil))
def n36C:=(BC (JC 16 9 0x6716414614516316012212010))
def n36X:=cutIndex n36Z n36C
def n36t:Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[],[1,3,5,7,8,10,11,12,14,15,16,18,19,20,21,24],[0,2,4,6,22,23,26,27,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp:TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg:Cf n36R n36T n36E n36t 9 16 10 n36X:=hh3 n36B n36tp (hh1 _ _) (by decide +kernel)
def n36w:Code:=K 11 0x724 1024 409 [0x8fe1465d41caad4]
def n36d5:=F Wd 794 (Y n36w 810 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L:Lo n36R n36T 6:=by
  have f5:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 4) rfl rfl
  have q5:L n36T 5 n36d5:=(f5 n36d5 (U 16 128 [0x876543210000]) (by decide +kernel))
  exact hh4 n36B q5 (by decide +kernel)
def n37T:=0x1110ff001110ff00
def n37R:List Nat:=[0,1,2,3,4]
def n37E:List (Nat × Nat × Nat):=[(0,20,21),(1,20,22),(2,16,20),(3,0,8),(4,4,20)]
theorem n37B:Bp n37T n37R n37E:=by decide +kernel
def n37z0:List SliceD:=[(0x55555555,4,[1,2,3,4],false)]
def n37Z:List SliceD:=n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok:hh0 n37R n37T n37Z :=
  (show hh0 n37R n37T n37z0 from zCons (mkMap (m:=0x86420) n10B n10L (by decide +kernel)) (zNil))
def n37C:=(BC (JC 16 1 0x0))
def n37X:=cutIndex n37Z n37C
def n37t:Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[],[8,9,10,11,12,13,14,15,20,24,28],[0,1,2,3,4,5,6,7,16,21,22,25,26,27,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp:TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg:Cf n37R n37T n37E n37t 1 11 16 n37X:=hh3 n37B n37tp (hh1 _ _) (by decide +kernel)
def n37w:Code:=K 11 0x724 1024 409 [0x8fe1465d41caad4]
def n37d4:=F Wd 794 (Y n37w 810 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L:Lo n37R n37T 5:=by
  have f4:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 3) rfl rfl
  have q4:L n37T 4 n37d4:=(f4 n37d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n37B q4 (by decide +kernel)
def n38T:=0x1110ff00333fffaa
def n38R:List Nat:=[0,1,2,3,4,5]
def n38E:List (Nat × Nat × Nat):=[(0,0,1),(1,20,22),(2,18,22),(3,0,8),(4,0,16),(5,1,33)]
theorem n38B:Bp n38T n38R n38E:=by decide +kernel
def n38z0:List SliceD:=[(0x5555555555555555,7,[1,2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4,5],true),(0x3333333333333333,7,[0,2,3,4,5],false),(0xcccccccccccccccc,6,[0,2,3,4,5],false),(0xf0f0f0f0f0f0f0f,8,[0,1,3,4,5],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],false),(0xff00ff00ff00ff,7,[0,1,2,4,5],false),(0xffff0000ffff0000,5,[0,1,2,3,5],true)]
def n38z1:List SliceD:=[(0xffffffff,6,[0,1,2,3,4],false),(0xffffffff00000000,5,[0,1,2,3,4],false)]
def n38Z:List SliceD:=(n38z0 ++ n38z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok:hh0 n38R n38T n38Z :=
  (zAppend (show hh0 n38R n38T n38z0 from zCons (mkMap (m:=0xa86420) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0xa86421) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0xa86402) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0xa86412) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0xa86042) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0xa86142) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0xa80642) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0xa18642) n35B n35L (by decide +kernel)) (zNil))))))))) (show hh0 n38R n38T n38z1 from zCons (mkMap (m:=0xa8642) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x1a8642) n37B n37L (by decide +kernel)) (zNil))))
def n38C:=(IC 544 (IC 272 (IC 128 (IC 64 (IC 32 (IC 16 (BC (JC 64 16 0x63858a1618582143850a1418502123848a12186086861616785921)) (BC (JC 64 16 0x6b85aa16985a218786121668596147851a1458512183860a18186021))) (IC 16 (BC (JC 64 16 0xa6418a851a2c08716084008f863a18d863218b862a18986221)) (BC (JC 128 16 0xa5604548c689808d0b22260028445080d72112710245135a2a5414556428a9d09152a122)))) (IC 32 (IC 16 (BC (JC 64 16 0x6206bc8e2a1668991ae26b46b90c269459d9646989a51524565149a7638a91a62ac218a9d822)) (BC (JC 64 16 0xa68c8a9a2e2a28b8acc862a2858a960a282068e1a2a18689a79a5618a8af2189891a7628a958a2))) (IC 16 (BC (JC 128 16 0x69131705ad8b3896722ce062514d56228a694514d304854a2914503044686151574112)) (BC (JC 64 16 0xb3648a389a28e8a34862ad800a923628d663498c062c18b66a600289662418925ac9))))) (IC 64 (IC 32 (IC 16 (BC (JC 64 16 0x45414ac580a674189809436489931416489051a98f6a3d9a68f8a8a3e2218e8a3998e06ba002)) (BC (JC 128 16 0x848312c00a25805303582416b24d6c009ad80530358a426444c0ce299105520a29245601482c8a915801302282))) (IC 16 (BC (JC 64 16 0x6345298d142436789059e26441899f1456309158ca63058c9a16a0a85a9241694aa58c241a686292)) (BC (JC 128 16 0xab81056280091504d34c9814505028a2a040c08987930f058e38144b182426744d30f29059d533a0aa)))) (IC 32 (IC 16 (BC (JC 128 16 0x41864559022a154b0c9428544830a8a1905121c2aab06995510aca1505522c0824385450ac61505150c402)) (BC (JC 64 16 0xaf438a85aa262c5160c28306a60c286a50a1a2458229061aa45820a1906a82450a08943868a1b1))) (IC 16 (BC (JC 64 16 0x684189a3143688ab1142a18aaacd06a458a0ac50628a450acd0e2a18a8a0b1af41a915a82a16989a9142)) (IC 16 (BC (JC 64 16 0x416b8acdac2ab670aad9ca6b06a602289670aa58a241674916382458e2a3514a8c4509ad062a169aa85aaa)) (BC (JC 128 16 0xa1684514828ab224144c70a648e055d00c90625121c4a2894144d71c09ada8147c96a6b04c2c5a04a1b5a2))))))) (IC 128 (IC 64 (IC 32 (IC 16 (BC (JC 64 16 0x8d418aa6302b3428aa60a2b3418a281a2698abd0626a06ad8e2ab608aa5822ac41898316806b10e2)) (BC (JC 64 16 0x63648985932616489909418e0a9186264618ab104245a5851624105851aa8f89063a2ae880ab6202))) (IC 16 (BC (JC 128 16 0x636704c0ce09859c9323002626444c8a58591559b182ac81050326c591558b22288935b112ac580133b0a2)) (BC (JC 64 16 0xb3614a39802a08e0982382a18e498e302608c0ac1852648e8acd8028c60099180a6461c9ad922a16b4991aea)))) (IC 32 (IC 16 (BC (JC 64 16 0x6445919e26463299e9616789822c26960098114a4660298118aab61499186a4561498515260642a8e382)) (BC (JC 64 16 0x63642a398c28e678a318c2678ea99e3a26267899d872636789859f2b367aacd9e2ae820ac59eab1678aa5912))) (IC 16 (BC (JC 128 16 0x62854548d30a35a6531c2a285616560c28a8630130a985614552c8298e34146b1828b934ec2aa9d85953b0a2)) (BC (JC 128 16 0x628644c70c898619930c322b163055d0caaba1914330a28c8104d526b21555642a26185651b251a0b0c2a2))))) (IC 64 (IC 32 (IC 16 (BC (JC 128 16 0xa18e64d2c28915a4530b4aa636944d2c2a915a4134a282816415031c0a1d4b0c3a288818566c28aba0c15743a2)) (BC (JC 64 16 0xb061cac186aad808aa1872a8618a8d14aa0452a863aa62a5a18726861898da226168cab115289a625152))) (IC 16 (BC (JC 64 16 0x6906399c28c67099e382628e89ad872a16b899dad2616bc9901ad408aa59d2b361aa39142b361ca863a2)) (BC (JC 64 16 0xab61ca85aea4626ad862ab642a39ac2896b4a25ac2636b8a9dad26ba585ae28e6909a63826b618985a62)))) (IC 32 (IC 16 (BC (JC 128 16 0x8b52c3168a2c8c0c442ae8b055d168a962d552c5a2898e4512c28a248b0c7328d6164c31acaa63c156a122)) (BC (JC 64 16 0x638e8a323828ea5863a28e4586362638d8a358628d06398628ca5863228c469632aa58c8a2e3a2))) (IC 16 (BC (JC 64 16 0xa963aaa58e26463c981a426364c9a5922a9634a8da6263c58d1b1618acd8a2ad828acda42a98e0acd8e2)) (IC 16 (BC (JC 64 16 0x60648a81922a36489918e245638acd822ae828a86372b1638a359e2a38d8ab90a26aa5a69a369a9a5a22)) (BC (JC 128 16 0xa18f04c0ce8a819d151b3a2ae2044ccc6898d4b2b1a2456324c68a498d9c933b00264635507260e2e533b1a2)))))))) (IC 272 (IC 128 (IC 64 (IC 32 (IC 16 (BC (JC 128 16 0x636864c2d089a18d950c7b2698394d2c6898da5534b1aa638744c10c8a198d154b21a64334902098215142b1a2)) (BC (JC 64 16 0x638eaa358e28f06398e28c638ac1822b063898e2e2896389ad8e2a0690a3d8e2ae4089a98e2ae8089a18e2))) (IC 16 (BC (JC 64 16 0x81678992062a18f4a06982648a862d267818a0d9228164ca059228146071638f8a398eaa08d0a8234a)) (BC (JC 64 16 0xaf818abe0e2b1608ab2062a18c8ac50a2ab818aae0e2af81ca86332a18b8a05af2a18f8a099e283678a059f2)))) (IC 32 (IC 16 (BC (JC 64 16 0xb2428aa60eaa9838a8e26283c681a4a8167099e042a583aa9d80aa4602a89922a583ca960e28346c58a2)) (BC (JC 64 16 0xa38d0a0e96106cd84264838a01167838a01922a6838986382b2608aba0e2af808ac98a2ad838aae022))) (IC 16 (BC (JC 64 16 0xac458ab11e2a56889a118a458a2639aae84ca251624589891e26289410aa612241670a8da42a9670a019e2)) (BC (JC 64 16 0xa9868acd162b3478a962a28a4695a62a6698aa59a2af4589a91af478a95aa266c6ad9e2ab648aa5922))))) (IC 64 (IC 32 (IC 16 (BC (JC 128 16 0x8e6425431f2aa236534c6cab36765590acac9a6558b232458e455d104ab620946a2a2b34105530a8aba28955c322)) (BC (JC 64 16 0x8a648a2592a6789899226a4589499e3b26a6489ad9326a64a99da326769a9a592a67698991a6a45694a3d1))) (IC 16 (BC (JC 64 16 0xab6309ad92aa7694ab6292696b49ad9d2676bc9a59d2646bc99e3628d6489a192267688a9da22a46889a1932)) (BC (JC 64 16 0x678b8a219226481c99e0728b600ac5a928b648a259226b894a29ad2a26b4aa63d2676b8aa19226462c98992a)))) (IC 32 (IC 16 (BC (JC 128 16 0xab6724caa5958b247a2678f454f1c8a9239155b00a8481851a463d9114732228c6444cf188ac19113245a2)) (BC (JC 64 16 0xb3658a963a2658e89963628d658a39962a18baab51a24666ad962a56b8999ae2668e8ab5122ad848aa1972))) (IC 16 (BC (JC 64 16 0xae448a359daae8489a9152a78d8ac59f2678dcab91a2698b4aa6392a967aaa59e2a7698ab6162af868ab61a2)) (IC 16 (BC (JC 64 16 0x6a6789a59e2aa678a019b0630a859f2a1678a899e2a28e4a399eaa78d4a359f2b0678ac9a92a78dca963f2)) (BC (JC 64 16 0x686789a19f264688a299e28967a9922626789a9ad9f26a67a991a328166ba1b2b364ca3d9e2b26789a59ea))))))) (IC 128 (IC 64 (IC 32 (IC 16 (BC (JC 64 16 0x6267a9859ea648d8a319e2648c898e2c288678a2d8c28b678a259e2a867899d8c28e67c99e36a8d67a9ad9e2)) (BC (JC 64 16 0x89858a96332ab85aa361628f858ac5122856bcabe162b2674a963e2a8858ac115245896a1626a87898a2616a))) (IC 16 (BC (JC 64 16 0xa3858ac59a2af878ac19d2858f8a1e3e2858d8a1e362b1468aae162ab878a1e2e2858b8a2118b858a16262)) (BC (JC 64 16 0x866889ae1626885c9a21628568ca19a626a8589a616a69858a19a6a6b85c9aa16a8569aa8216280858a0e162)))) (IC 32 (IC 16 (BC (JC 64 16 0x6b86c9aa1aa6986aa3216288858a19ae2856b8a15a62ae858a1d1ae874aa61d2ab85ca9e0428c85aa0e16a)) (BC (JC 64 16 0xad878aae122b2468aa61eaa9878a9e26287c59e082826709ae1a2688689a21b285688acd92a6a8689a61a2))) (IC 16 (BC (JC 64 16 0x8b878a261e28f878a0d9c28987aa1318a454a1e26aae87aac99226266c9802646169859af848ac99a2)) (BC (JC 64 16 0xaf89aacda6ab36aaac5a6aad43aabd0eaad8aaa39a326a6889ada62a769aa91a6a47698911a62a78d6a361e2))))) (IC 64 (IC 32 (IC 16 (BC (JC 64 16 0xaf898ac5a62b3698ac1a62698e8a3a0a2808e8a35a628e69a9a63aa8cc5a636a698d8a35a6a8ec639a62)) (BC (JC 64 16 0xb1688ac1a22ae478a9da32a468cab112260a505a22b16a8a29a22688989ae26245890a25142b36a8ab62a2))) (IC 16 (BC (JC 128 16 0x8d53531e89a239147c722688e64d11ac9a235146c7228f531ad0ca39a1156c442b2684566d08a35a1144b422)) (BC (JC 64 16 0xaa8fcaa63ea8fc6963eaa18faaa63aaaa8e8a8a3b2a88d8aae362a88dca9e36aa48daa923728dc6a632a)))) (IC 32 (IC 16 (BC (JC 64 16 0xa7690a81a62678b0a2d9c26b81caba222ae8a89aa3a2b2698ab62228aa5a1a62696b891a943a50a9)) (BC (JC 128 16 0xb26b44d0a699ad13135b2a26b550506ad8014730b2b06b0566d68aa639135c7226b8d44d4d689a189956c42a))) (IC 16 (BC (JC 128 16 0x898c4549128a822514044a2b14105030639ad54735a2896b4559128a35ad135c72ab06b455d10aac5ad14535a2)) (IC 16 (BC (JC 64 16 0x8c8d8a9e342ab8dca823628f8c8a3a3628d8c8a322e2b06a8ac9aa2ad8b8a862c2a98c8a322628e898a2e322)) (BC (JC 128 5 0x35418c8f454d1c888a4c4114a)))))))))
def n38X:=cutIndex n38Z n38C
def n38t:Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[[]],[1,3,5,7,8,10,14,16,18,19,20,21,25,29,52,56],[0,2,4,6,22,23,26,27,30,31,33,35,36,48,57,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp:TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg:Cf n38R n38T n38E n38t 1077 16 16 n38X:=hh3 n38B n38tp (hh1 _ _) (by decide +kernel)
def n38w:Code:=K 129 0x1f7a34a543ae8e4c54ceb2352c9b87d20 1024 409 [0x14193535a0962abd96a42428cd9fc430ec1c868ff02852915fb0cbb145c2ed040aff336489a997adb1880f1ac771395cd0b96b4a7b1fb48fe486eeba2676453ec172aa9988bfb1bc82cc1acc99df1ec72d4]
def n38h:Code:=K 2155 0x7ff264e270f44b4772493dde4c9c99130fbe4c9c993c9939323f9327264f264e4c9f264e4c9e4c9c993f264e4c9e4c9c993e4c9c993c9939327f9327264f24c9e4c9c993e4c9c993c9939327e4c9c993c9939327c99393279327264ff264e4c9e4c9c993e264e4c9f264e4c9e4c9c993f264e4c9e4c9c993e49939327fc9939272638d19c93ac9711f8b687073b23c9939327e4c9c993c99389e4c9c1fe388e79327264f926b23279cb9324789be4c9c993c9939327e4c9c993c9939327c99393278993fe4c9c993c9939327c99389c993e4c64e1d31b27263e4c58e1fb93279327264f154c5724f959165c9937c99393279327264fc99393278993c99327f127256b21ec391da1ce4c9e4c9c98 2048 372 [0x6a0ce99bb32652ca193b1260ebf97daf05d8bad74ae05b2b5967ab956eab154aa65349ed3ba684ae92123a33438851051ca38e700df1bd374674ce1933225f0ba96c2b0558a712a23c440869001fe3706d0d31602003105001601c0341f808f81eb3d4796ee1d7ba473ce2dbb368662c8590319604bfd612b855aa794526d4b280cff1f03be668bd96624e4847f0fc1e83cc748e21642b85109d0bc1742e032822f99a7310596b153f22c42e7ecf01a82983d832820018e24fb9ed3405b4a208f2e6590371347bc830261840d4c5166a3d3a26fcbb16e1b62180f2ab1dc3183c0730b2754130b62741c85a8660062a8169b07b8f61ebbbb6f0dc9a4b1e62a87d0a9da35e6a4bc93d26a4b0949061aa3045d09b4c2508c117d0e221e14c103c64cc3c828118ef9268a812c2704401b0220243ac0a7d8fade5002002f84c487f78ef15e23b2742e81cb379088dadb3b5f6a6cf595b17612c197baea5ceb9560abe52ea4542a6e4a294120a3e46a8b5042053e47bcf41cb3906b8d61812e45bc8b11120e3c8740e51c22784c8530a40f40a40576ce3d82ac75669c4fc9e23a86ccd192f23645d852c62ca4d86e8a957452c96aaa01e04d5819f30a490470690110ce1943185eb541b9923ca6549c0bc06808c0c0050d61c0a7c258347841d8ec14304de13b0710e19c034f68aad55929651899d319ec3846f0a89392303a862b56,0x4808f11d23645c8a5082093e87a8f49e63a470ce09b53646b4cb98f30c60cbf9692be550a99492764808e90f212420829031f43dc780ef1d63986f8d1194324618bd15e2b4558a41462804a88b10a2103a06109410c2003e81f021f9be27b4f49e8bc1778ea1d339b718dd5b3351684d05a032363ec5986b0c5c8b856fadd5b4b4d68abd544a854ca9351e9f13b2644b88e518a2f402800fc1f53e276cec99b332634c01682c0578ad14d25048c8c9152264307c8f81c63806f0d61982d0588941242342f84f0820f01d4247d4f91beb73678c8989aef5c6b015da9245088d099ff3a6678b10d719e3105f8ac112ef5d634455ca0510212318d19312532c24c4acc062b8204342d43685e86c8b803a309d8b11432660c81412ce56cec1b12d60d82381c6164c8a003902f0d211aa84aa890820b905212c2417082d05605bf7048f95edbcc74ae11bfb6e698d2da3b36660cb9872fd5ecbb96c29b51c97d27a464547f0e61c434c628a81452344487a8f11c82400d016024040053ae690ccd923044fa81cfe98b2c6554a382c3ce7ea1a96a26e3342112e3d61f81382a0da18df73df77ed8d64ac85049fd3a24c3ae738e49b831c5f8bc1712a4064a309812203a1742d845035818d01262083b8c70d8ac43e87a806ffdfebfa7f2fbdf43e33443ec1a8ce0421181289f08af39e1bc0772ed1d9ba9704e05b53696c8d71adb58,0x135a69494914e31c52ee5209f0bb7daed5221a10ec7d85386f134bb573206204150ee9742ba0344513f24a42c7eab4404298320040ac1241142c8570aa144278430820f41d83906e0bc0e81300a001431a419c5b81f0000ac0abfe7f8fedfc3f27e2fc1eebc9790f19d5baa74ee7dccb9772ae51c9b91720e39c6b8a6f6de9b8b706ded89b09b96c0d79ad3576a8d499fb3e676ce59c33565ac9992b1c630c3d843005f0bcd792e85bcb6d692ce598abd53aa453ea754e29852aa4145a89510a013d2784ea9cd392704de9812ea5b4b49592924e49690d2123f4768e11ba344648c115a2744c8951122143c8750da1a43085908a0f41c83505a043e67b8f21de3b8758e81cf39a6ecdb9b63566a8d39a5348658ca18830e55ca513c2604ac9312223e4708a10e214404768e71b0350658c81802f8598a512e20c3e07b0c016c2d0580ae1542884e09a0fc1c0330620c01782e86109a0cc1882904a06407802fd9fabf47d2f9decbd57a6f41e7bcd774eddd6ba3744e75ce39a730e49c3b85706df9be3776e8db5b63656bad65aab4d694d0d9a32f658ca98eb1b634c057e2fa5f2bd57a2f15c4b716bad0594b1161abf578ad952aa3540a5146a8750ca1141a794d89a9332654bc9612a249]
def n38j:Code:=K 2241 0x1fff9327264f264e4c9f264e4c9e4c9c993f264e4c9e4c9c993e4c9c993c99389f9327264f264e4c9f264e4c9e4c9c993f9327264e4c9e4c9c993e264e278e8a78a8ec9b923e4c996d07f232e4c9bc9939327c993932793193f264c993ca32c9ee4c9e4c64e4db21d9391c91f99f9327264f264e4c9f264e4c9e4c9c993fc9939327932713c9939327c99393279327263e4c9c9939327e14e4d1f264e27263e37264f264e4c9f2467513cb27898e939e4c9c991ff9327264f264e4c9f264e4c7264f93193273559271a63e4c653c5c993e4c9c9939327f24c993c1f9323932727f9327264f264e4c9f264e4c9e4c9c993f264e4c9e4c9c993e4c9c993c9939327f264e4c9e4c9c993e4c9c993c9939327e499393279327264 4096 341 [0x1360dd8df2ba14b12d8d92aa0130a906900843343243142f2b01b019f18512408e2d51e519514f8e313803402301800f0058da0648d70708ea1e10ec0a104900242541a4133c23b038838638034f3452b52b229628c2672631ec1c21bc1511391180ea0c535626b26924a2451c61c517714813e0bb09a3ed3b52441a107606f1f62e62060688ee1dd1020540362ed17415d13f12510b0fd0220a62b42028f48e11430d20670158d60b701f1b942c42b42a42842742142041e41d41c41b41740e4094024003fe3fc3fb3f83f23f13f03dd3c93c83c63ab3aa3a739f39939739539439339139038e38d38a37b37a37137036f36236136035e35a35735435233f33e33b33933833532d32632531c31830f3083002f82f32f22e82de2db2d22ce2cc2af2a72a429f29d29c29829529028b28928828027a27827527327227026f26025d25b25a25625224e24b24324223f23b23823723423223022b22722622522222121e21d21b21a21821621120f20e20d20b2041f31ee1e41de1dc1d61d01cf1cd1bb1b71b61ab1aa1a71a51a419619418818715714a13c13012b12612211f11c11410e10a1010ed0e70d80d40cb0c80c00be0b30a509708307c07b06005b05a05805705505104e04d03f03803303103002f02e43042641941841441240c4074013f63f53f43e93e73d93d53d33d03cf3cd3ba3b73ad3a33a239d39c39a398392,0x3ef3e83e33ce3c33c03b93b43b33a938238136a36936435c35b35835033a3373323293283273123072fe2fb2f02ec2eb2e92e02d92d62cf2b92b72ac2a92a629a27b27726825724824723321c21420a1ca1c71c01be1bd1ba19d19c19319117c17516c15815614e12a11e11010d1000ff0dc0da0d30b008006205000b00700641f4043e03d63d43cb3b83af3a439e38b3763683313213203193022ff2c22b82ad29e28a26d2592031fe1f01df19a17b1661271210fe0fc0f40f30e90e20b20ae0a209d05e05d05c0324113e634e3102cb2c527e22c2171fb1e01a814c0f606502000c8fc8f38f23891f71ed1a016d14408f17316406e1348de8dd3de20c18404c8f98f606a3142cd23d1d11bf17616e0db08601e2ab0ee0c60780730591d513a0720b50660030298d43dc3d83d73bb37837234931e31521f2151da1af1a917913d13512c1291060d50c10ba09b8f88f726114218217d02a08a0010710874294101e31330260798d50488fd3be24d0a809607509c08802501b0118d80000093e10bc03b18907f40a3ec3eb3ca3c73c53c43b23a13a039637936b36735f35304433d32b3173093062f72ea2e72e52c12be29729128526e25125024123e23522d2082051f21ef1e81cb1c81ae1ac18117216f1161111070f20e80e50e109e09905305203d0144053b638f3052c72b32711f91e21d41b31a312f11b11730a2c6165,0xeb0e60df0d10ca0c90c30bd0af0ad0ab0a40a30a009508b08508407406104a04304003e40f4083f33e23da3d23d13c13bc3a83a639b38c37536635134234134032331f31630d30c2e42e12df2dd2da2d32d12bd2a22a129929328f27c27626425c23923122f2012001f81f51f11db1d919b19918d18016816015e15a14d12812311911511310c0f90f80e30e00de0d60cc0b40b109409208d05f04f04103c03a4243ea3e437d37333c3223132ef2e32c02bb2922282232131ff1d319e1620d70cf0c40bf0ac0893bd3ac34430b2ae28122021218c3462622531610b90aa13115940615c0818e52d41b417a0b801d0d931121903502d3b11410cd06b0c219819016715b8fb8eb02b8e68e48e21d81b116b04701c8dc13204b1400390174344238ef0372a82552241700b610406302441641540b3f73e53db3cc3a508c38437f36e34c34b34733633032e30e2fd2f62ee2d829b28e25f24f24622a1fc1cc1c41a618a15014511a1120f50f10e409001a01601201000a3ae34833332430427d2071fd18b16315514702c8e88e71e70428db1fa16a1378f519212e3ee3df0281eb07e0273bf3632c92c806d28227f27424c1d71ce1c91b818e17e1781711520198fa8f11460980913030d009308207700e42e42d42240d8f00c706c8ed8ec8e98e02b107d07a00d8d31a20fb0ce0210a704643500405609f0454033ff3fd3fa3f9,0x38738538337e37c37737436d36c36535d35935534d34a34333432f32c32a31d31b31a3012fc2fa2f92f52f42f12e22dc2d72d02ca2c42c32bf2bc2b62a52a32a029428d28728628428327926c26a26626525e25825424924023c23a23622e2292102091f41ea1e91e61d21c31c11b51b21ad19718f18618317f16915f15415314913b12011d10f1091081051030fa0f70f00ef]
def n38g:Nat × PackedIx:=PX 1024 43 1048576 102 [0x3c0f000001ac482e4b929ca70340dc2f0b611841a0682d8b618c63098262a8aa6c1b02308c2f0bc649922288a1244915856334cd12c4b0942550541204811ac6b01004190640ec3b0ac2900401008020a8280a02a0b42d0d4350a42b0dc370a82a0a0280ac2b0a4290d836]
def n38d0:=F Wd 794 ((U 1024 51 [0x95c6894]).take 3)
def n38x0:=(B n38d0)
def n38d1:=F Wd 794 ((U 1024 51 [0x2ff7e31aa9136c6aa44831a5f8f6c697e3cf1a554dcc69ca0671a7571b73f1b73016]).take 27)
def n38x1:=(B n38d1)
def n38d2:=F Wd 794 (Y n38w 810 1024 [0x20cecf4f3623bdd0c4eb6474723a1aa4e6e68aa7de2aa347ae26172734f4c4eb6474321ebae17453e2e89dc0b6cb9f816c0aecb9f815c036cf49b62e920c016,0x736c878ba8df3dfb2ea4cf56cb235ced9646b95b246f3555d9657aa9b2dd5c4dcfc4dccc9b953f1bf9e9a3db659e38dcd976957b36bdf89cbd52a9e58b9a78e,0x41c282efc6])
def n38x2:=(B n38d2)
def n38d3_0:=F Wd 794 (Y n38w 810 1024 [0x298e2eaa9062e9a47f175547b1755473175f3831748feb84fa29f175709ec5d143816c0aecf4d7cbaa1b8046cf4d7c07d9e8a1c0ae01b67a6be02ecbe9eac016,0xa747a6b85d7cc6c5d7cc5c5d7cbfc5d7cbac5d345362e8ef4eae1418baa93f8baaa75709bc5d5c25b175f08b02db2fa7a31373f269373f274daef97554db1755,0x4baaa5d8ba692cc5d5529c5d5526c5d56425d551fc5d348ee296a80e2554fac4a6131f18ba68f4c4f1364788f23c3793a7cb2749a9d27993a4b32748ee4ea8d,0x1e9a4d2337a4e9bac9d30b93a613275cd4e979c9d2f1be5d349e62eaa986])
def n38d3_1:=F Wd 794 (Y n38w 810 1024 [0xa308f0a3b5195ff12b65f5f10f65abe216cb0a4610366de6fcadf97f819d9b0f57e56d52ac58b6f97f818d9b5defc4e15e6c52bb5914ea6a93c4793a7a7340b6,0x838566cbb5caad9769b78a9d96a94a8d963a27d344fa4d29f65f49a4eecbb5a8c4d6cb152e267658acb131b2fa63f12db31f62f4e3ccbf97f84dd976fc4bd96a,0xa8d89f49b86e5d6b91f4fae276be789daa3627d23997269749a9e6b997d2698db2fa4d31765dafbe27d3ed89daa3627d26961b95f2ff65dbf2f365f49a5cecb,0xbb5e3c586e4bb7e56fcddc6decb8c7e6cecbb7e6c6cf4f56a974d269adb2ed7a71abb2edf99db2ed7b313b553c4ed])
def n38d3_2:=F Wd 794 (Y n38w 810 1024 [0xe46bce20db2ec4dcd2756e4657fd00d97af387fecbab7232bce13b177349d49bf439646b47d6cb070f9d97079a7a6cb236a796cb2379a78ecbb7e6fecbb7e6e6,0x25d3159a274aee693b57bc4ae6aabbf9b643c9d46faa5d558ec5d349a9e6cc7f48dd5dfbbf2fa6925d97d5523d97d26a2bb2fa4d44765ba4b90bd91af3883e,0xb2bc1a4caf9631077e313b073b189a9cec4d4e562753e6d7138bdb2c4e5ed86276b5f89f4d76261acc4d4d5e276b5389dad462618b4f89f4d36276b4789dac96,0xb4c6a7c4e0d4989aaa2c4d54ee2629ac4d54be277ce477aeb4991a8d48edec57961b954762756e4])
def n38d3_3:=F Wd 794 (Y n38w 810 1024 [0x498a8313057a91b2ed4093e91dad13b79aa36cf486d49f48128f4be9a27d30b89f4c2627d7349f4bbe4dcbe9a50b65aab9c4c8d476f6ab713c355e2786aadf,0x2d2ecb235cbd5cbe9eacd65d5b9195ee5d4bd925fced37e58e6aafb2d5cd55b641c482fcd55765da8126ae6aa7b2caf754765e1954ad960af527658ac713156e,0x556bd3b2d52bd1b2d52bcfb2c8d95e6d9c372ad78f65c1e89c1a2f3b1b2e0f44e0d159d7d96a824c48b9d2d960e1382ee76cb0709c1772b65dafbe6a365daf16,0x591b6909643cf7ece1f956bd9b2d5af28f])
def n38d3:=((n38d3_0 ++ n38d3_1) ++ (n38d3_2 ++ n38d3_3))
def n38x3:=(I 128 (I 64 (B n38d3_0) (B n38d3_1)) (I 64 (B n38d3_2) (B n38d3_3)))
def n38d4_0:=F Wd 794 (Y n38w 810 1024 [0x1aa3856aef270b77a2389fb77e1a52ba5c2ddf709c2dde4ee27bbee03c9eefb832601b65c2b5f01765aadf809b2e0f48d56fc9f5fa100b65aadf803b2fa6be006,0x321276fd00c4ed3942066cb55bf02f65b856f26ab51ca0df93b1f9e1376f16f015b2d56fc09d91d7ee011b21eaace20f549713b4de8ed7c5bc03ecdb2fafcad7,0x11c3150b99effa5d33d711ee13d864c5d57e1be2789f553aaa6a75580867815d96af97f8955f89d814d976bb7930eace26a0c5191a99eab51da0df930e92e263a,0xbebe50e295d2e16e13d89eade48627ab791d89d69df49d37d2e8feb88f709ec0f2eabf1db1755f8eb8baaa6a74d7d3aac053afdc])
def n38d4_1:=F Wd 794 (Y n38w 810 1024 [0x29a9c590fe932ce9932c81932e674bc5d92ee0e4f4ce64bacfbe8fa80a4a713cc92ba6791c2a3fae13e938b67f97f89f5f2e7137e96189b8529f13e934a1c0ae,0xf56bc92bad3be4fa6a02569caa798ad7aa678ad7aa5589f55909385691fc4fa4d44f13f7e75627ea6a3f602746270bf38313e933a6eff0d27d7ccbc4de27c8fa,0x1e99635f9e13b5f47ac851ff705bc4e17e11605b65b857a317be28dda94b5bb56f27d349a50f97028e15b5c96ce993d7bd36c819361e7aa3e9029c7a691f5cd47,0x5c2dc26f1056be817f7083c4e15a470b7079c4e15a470b7077c5d57e3862])
def n38d4_2:=F Wd 794 (Y n38w 810 1024 [0xbd529c56bd51c2b48ee2eabfcc49b3a4f4cb5d3d753d054f55fa3854f323854775c254bf31715aff2ff1385f97589c2b453623bdc2a2a54daf5470b70a0c0b6,0x51fada64bce93d5a9e8ef4f4cb643c9b63bc9e99ad546ce93d32d74f5d4f415a454ac264b5f9a8e1579c8e1578df254a9b5ea8e15a4f315af54cb12a5aa5d8ad,0x8f881828d96ab7e116cb56bfe106cb0ee9607b65aadf835b2c31aa3b5028fa4bb5a476f37e56d7e9e6276ff0d276fee13b7e5fe2b6bf13b031b266b85470add6,0x160af461d2df27d2c31e13])
def n38d4_3:=F Wd 794 (Y n38w 810 1024 [0x24c396183ed96ac3f0f765aadf879b2fd80dc0df65ab5ff0d765aa5f865b2d5aff861b2c6bfe15ecbc32fc2ad960aff853b2edaa693158e462adc8c541be146,0x587f88bb2d43e20ecb0ea8e26a08c1c46258c8f0a595ee8c47dbe4c3a5f898f9dd840d9785fe1fecbc2e8ce34de4d554d28f6a46ac28c1ad7c9a9a90936be806,0x135b1374db84c3a3768b0c2decb0ee9615b65f4d7c54d99ed48d55f8a1b2c737e27ecb5737e276cbb6bf13365da8146ae6fc9dbfc349abe5fe12765ab0fc47d9,0x2deaf47d263d98266364bd9da6f2769bd5dc4dda563121af546ed269376942c4dda497137aa4789bb7a1789da6f])
def n38d4_4:=F Wd 794 (Y n38w 810 1024 [0x5a909479ced1a562d7cd6c4ec5a29b1e663da5e176f261cb0c4c394f864d962b1df18b6714cf5f8c1b2dda6f17f65e17f8bdb2ddfacd147b4bc2e8ddc7cde2de,0x17d25cb392ec5a6f26ed2b389f4976354d28f69787a4786a5c91ed2f0d8a3c32b6475ce4bab72595ee91f635472ee4bb1abd1d8b1b923ec5af9376925c4fa4bb1,0x41f9785dbc85d9615a4d261536e107b2f0c0b91880b7c82d9785e05c3c6cbeaaf47d35f1d7678deabf1c365f49762d7c6ed9762f4ea93789323b17a7344ea9c9,0xbc2ff24765bd5e8dda6f24365e176f23f65bb4de476cbc2ff23365e17f913b2f0bb7947c17a349872c3130e53e])
def n38d4_5:=F Wd 794 (Y n38w 810 1024 [0xb1d71b130ee2626e15a29f65aada9355a8e506b4536cbeaac4e2976587e949b2d56d49aad40947b2d56d4a2d97d7eef27765875c7133b2c3ae5898d9785fe496,0x16e9b70b3d9625728adfa4c38526e15a2c36587e95fb315bf4aed961d59c4c3a4b8add961fe566cb55b526ab79a54ecb53f4a8d96257261e1dc4c4c7ba4c3852,0x176ba6962d9a9317cc24569707a4c6734b236d476d0f91da0d476cbd1dad4646ae6fc9dbf40313b4e23ebf425fecb95af97db2dc2a693b65ff2e765f517fcb7d9,0xb1d2394f3c849d6bbe82e276fd00c4ed3943732d56fcc8d972837e63ecb54a9a62ecb15ae46a8c7e626cb5063f30f65aabf30765daefb62])
def n38d4_6:=F Wd 794 (Y n38w 810 1024 [0x1951a58e91cb2f47d25dae8faea3783723e82a3eaa9a4c595938d7d23b41a8ed97a3ea2f475ae4be82f476b3791f4c7e41d2d1be4fd68b4049f5fbbc9874975c,0xa0b89d6b92fafd09a7b2d56fcd2d9e37aaff31cbb6bf33f6589546c4d52a378372370a9a4ed40fc9dbf40313ebf4386e5bc279f5c4c74fa6276bb7930eace26a,0xfce0d976bfcded955b5455bcdf9bbb2d2d4962d476d51dbcdf9b7b2ed7f9b5b2e15a6f270ad2692adaa2ad4ca0d6be6b6cbb5af9abb2ab6a8ab503f35365f5f,0xb158e462adc8c5419182bfe776cb55bf3b36788d7fcebd963a])
def n38d4_7:=F Wd 794 (Y n38w 810 1024 [0x18f643da599a97852d8de91e1a9723ab72595ee8fa6eb23e9a0c8ebdd5475aeabd1f48147d737f4396a6be7d6cb1af387becb557e796cb0711c17e6935737e78e,0xfe8dcbb6a8e56be80ecc7b4bc32a31af49eed4718d51da8147d25dad23b79bf403663da5e19518d7a4f769c27189ca93b4e344ed388ec4cfcd26ad7a4f753e4,0x1cb0eace261d25c8b6cb55bf45365f5fbbd11d976d7e87ecb1d7d0ed97d57e86ecbeabf42765db5fa11b2faabfe82ecb1af3881ecc789518d79c28f54a91e3a,0x2dda6f20f557724bb2c3d524d99ec744c5759ca2beaa4c74d4872c56baa8f6])
def n38d4_8:=F Wd 794 (Y n38w 810 1024 [0xdb526a95a4f7658d79c212c87aa56cbebf4f365db5fa77b31ee151f4d7eefcb1af38996cb1af74bf658d79c4b765aadaa57b2d56d52ad99ec397162a4c3b492e,0x1a3b23952ed06a3b65fcd276b4b97ac4ed97aef89f517aeb8956d56cc4fa69bc956d503f3555c4edaaa5bf9635e7140d96ab6a9fecb55a8ed97d49aa56a0396a,0x1b7028fa4bb65e8fa8bd1c2b159a26ab587c4d56b0d898ad7235462c1e26a0c582c4d56b0389aad603135593918b17235589922b4b83d26339a591a9c372ad46a,0x62b38f5562713bdb4a8d5af4e358017d247aad472d19923e54be92ed06a3])
def n38d4_9:=F Wd 794 (Y n38w 810 1024 [0x36a3515e8ed9fb23b671c8e314ba6703504c1bde8ed90f230c65e8fa8df23ea32c8ed76b23539791dad46a93941b579355acae276d593c587e55a8127d558edf,0x1261dabc4d56b5589a5a92c5ad46276bb4d89db3266971355ad26272e042f26ab2323558791aac0c93c57b9388ae3261f991ecc37330accc27292ef6c9779e,0x8a2f2378733b189aa5463a4628acebe2e2c3a789a83a5898773b130ee562707a6eb131596463a46f0f66d7131d23152e472cbdb4c4c4bdb1c4ed76bb1355ad6e,0x16a8bf40589aad7bf1354af3626ab5dbc4d52a31d23])
def n38d4_10:=F Wd 794 (Y n38w 810 1024 [0x51dab92ec2daf46a4b8356e4786a7c8c53b918a6f23525c12bd30dc28ece4f0bc2d89aaadc8d457a3c3236e93c2f0762785e0ac4f0bc1389e1a9f234c5e05df,0x16a951ab5e8c748c54b91aad2bc98e91aada3f13158e462adc8c5419182bce131af9d7131af9c3147b4bc32a31af49eed06931af963131af947131af9171315be,0xa823153ea8f1350a8314f6a0c4a7b55258a7b23530fcc8f661b99846643d983669780652355f191aaf4c8d466a356146a6351aac7d694f63523525dfb8235614,0xb])
def n38d4_11:=F Wd 794 (Y n38w 810 1024 [0x5aa5ab71350ab314f62aac4d31154629ee0a34b186a7c51ed491ec87b4b3360a3be325de992d314bb8f046a4b83851c163523d90f179d13be3046a4b8386a5df,0xb44d52b0989dafcd26e1577c9b96ab6aa26cc7b23523d578e46a4c5191b8523d579293561acf1350ac71350ac3135414646a5dfb823561d79350abb13523504,0x16a4b10f48d497d5a8fa3bd1f4976cbd1db1e646f0ae47d333aa4d52a378372370a8126a951a58e91f4976ba3eba8de0dc8fa4c7b85])
def n38d4_12:=F Wd 794 (Y n38w 810 1024 [0x6dbcc97b3f51bc2791bc2391bc09923dc2b4df961eaad6ccf61c9876883d55dcacecb55b5261f9aab6cb55b554f658d7baa3b2d56d49895024d52a3783734a36,0x2c575923da5e19527bb5c9d079d1bc59ba4f0bc258a3da5e170a4f0bc0589bf5bfc4dfada626fd697137e85e4de13c8dc2d5e4fa4bb5d1cb592fde9c133303cc,0x1785e29d02ecb55af7626ab5ecc4d56bd389aad78f572d56bd990397d3d5aac4ecb55af4e6b2d56bc7b9b96fd0bc9b85abd64d9])
def n38d4:=(((n38d4_0 ++ (n38d4_1 ++ n38d4_2)) ++ (n38d4_3 ++ (n38d4_4 ++ n38d4_5))) ++ ((n38d4_6 ++ (n38d4_7 ++ n38d4_8)) ++ ((n38d4_9 ++ n38d4_10) ++ (n38d4_11 ++ n38d4_12))))
def n38x4:=(I 384 (I 192 (I 64 (B n38d4_0) (I 64 (B n38d4_1) (B n38d4_2))) (I 64 (B n38d4_3) (I 64 (B n38d4_4) (B n38d4_5)))) (I 192 (I 64 (B n38d4_6) (I 64 (B n38d4_7) (B n38d4_8))) (I 128 (I 64 (B n38d4_9) (B n38d4_10)) (I 64 (B n38d4_11) (B n38d4_12)))))
def n38d5_0:=F Wd 794 (Y n38w 810 1024 [0x20ae01b65a84a8c3c1bbe4c3fc8bc026cdc783f7e01ecb0fd6f26a12a3129c462d4b162e8e0b85f9370bfa100b658b5fe00ecb7eb4de4dc2b5f26ed7c5bc006,0x107907fdc193011b2fd69bd1fad7cf083d5bd03d7e2de20f56f40f5f87d807d9beb0952d56a44b2faa354ad7c9e2fefee12a565af5fa3f7f86a4affb88ffb80f,0x2d42d462d388c4a0d460314b836ba355b5f9354a976bfe849876f0793163f3c261dbd187908b789876f461e421f62625fa3efcf02bc066c895d21c2fee107fdc,0x22c5ebf04b645e4a962daa312b5f212d7f989312fee13eb5f3c04765897f70877f7070c086cb7eb4de076cb0e15bc9aa0ca8d49])
def n38d5_1:=F Wd 794 (Y n38w 810 1024 [0x16f400a286bd7e8deb2116f15af5f89d89c2d7e8fdfdc0df1385aa6a5af5fa385ac051fa9a995fe97ec06e23fee0c9833c0aecb55b5f930ff2ff107afc4ec0a6,0xa3f535381eb1c2fd2fd80dc47fdc078e18b8f6bf1bf171ed7e3762e3dab7a3b167bfb5fa71ed6427843df5fa37f99791ba6a62a30f763b39be96f01b832626f5,0x91789bff0d46ff32f2374d4f1461eec76737d2de0297fa79ae03c9c2d7e8fdfdc1db1385afd1fbfb83ae27efee0e389c2d535303daa5c2b5f470b580a3f7e65e,0x176bfcbfc4dc2fcb9c4c3f4a7c4dc2a6a370bf28713f6ade8fdfe1a8fdf99791fa9a97ec06e11b89bff0d])
def n38d5_2:=F Wd 794 (Y n38w 810 1024 [0x197a62a30f958ed63b174f138ca1723ef7ea78a30f70a97eb4592fd0bd2fd67b2657638567327dfdafd1cae96e152fd673405257fa7991fbf38323f7e6beb80ae,0x7b5fd0907efce0c4dfa9a8d52a712cfd4b783725b85fa37ec051fbf4f361a4e574f14712cfd4b70bf32f137eb7a395d2dc2a5face64d46a952e538972e052e5,0x138cf7bb3dfd0b546a952de0dc8146a952ed74f170ad23b5f9a90f7eadf921efd5ab7c9aa54bb5d23dfdaa370ad404952b2d7afd3cc4dc2a6a2789bf5350cc5ef,0x1c5b5ae9b9f3f53c4ef671])
def n38d5_3:=F Wd 794 (Y n38w 810 1024 [0x9454712c8805fa96e16a8dfad37937ebaf91aa54bb5d23dfdaa370ad26943f02fd40fd6d723bcb4a96ab52ed389728352e5c0a5db2f4ba8731862c8b6bd7e0ae,0x5fa15af9385aff31212ba5a2ec7e854b85afee107efcbac4e16bf1c31385aa5fad7d1fbfb88f5f83cf083b5f40ffb832627afcf05bc4f5f9e07d816d961faf46,0xfc84b5fa7989cb5fd09312ff0d2625fdc27d6be780c6c99a1fa81fadd6468aa5489643c968846d60b174aa5ea6f113bd190f3854b8566b5504ae9bc7ea5a2ec,0x2de0dc96e15a])
def n38d5_4:=F Wd 794 (Y n38w 810 1024 [0x72dfad37937eb49a4dfa9b7026d90fdf86f821d972836bf27635f9e041b2f0bf7e0fecb1af7f83db21fbf0df03bb2e0ca96c6a6316d51895028d4c6256be0c6,0x1afc64c1beccf12d7e425aff310db667b7ea37ed5bca7b54a8c6bdfe1aecb7eb4de19ecb1af7f861b2c4b5f85bb2c3f7e166ccf625f94f7df9e057b2f0bf7e156,0x5b1e174b5319c6be8dda909e1376be2a60fb65aadafc3bd962dafc3ad96ab6bf0e7658d7bfc38d90fdaaa1883f6a9a4257afc83f6b0120fdaa6389fb5f9e107,0x2c3d542c4c5099d1876e32710084f1086d51bb4de81eaaeef94f61d38b6350aa30ed4849876f45b130ede8c3c86e130ede8c3fcadc4dda6f46f54d48f])
def n38d5_5:=F Wd 794 (Y n38w 810 1024 [0x1cb55b5461f9bf13b65aadafc49d961eab26261ea8f612365bb5f1bb089b33d1612c6bdd187afc40d99ec3a30e96fd69bc987aabf883d5bd5dc4c3d558c1f6,0x5876f461e43709876f461fe56e26ed37a37aa6a47b63c2e96a6338d7d1bb5213c16f65bb5f16f0a9b2c50bbf7052d98adebf147667b0e8c3d7e286cb16d7e27e,0xba7161315bd51b1874b7eb4de4c3d55fc41eadeaee261eaac6261eaa1626284ce8c3b719388436a8016ed23769bd03d55ddf29ec3a456f5461da90930ede8b62,0x16e17a43ad1be8dff77dc1936587aac98987aa3d863d96ed7c6ec30eccf61fe2f6ccf1efaa31ef6be4c7bff705dd9624ed5f8b9b33d8])
def n38d5_6:=F Wd 794 (Y n38w 810 1024 [0x5b1870bd1893b2678f7d518f7a6e1c1daf930ff43b14787fd1a51ed8f0bfe84987f9af8a2b7f99789877d3230ea76461d3518a17258f7a5dbf9970e0ffb8326,0x176a420f2785fe42e26ed378f58f32d587bf1ab65bf5a6f19f667b0e8c3d7e336cb0ed29d89876934a3dc14b4c58ee3c12e0e14c7a30f178e8c3bb1918775f245,0x163c2fd462c6a9c5b1aba96e15a9093769bd1ac51efdfd1a4ec6bfa126fd4d462c7f70987e96189bd5ff24313c2ff23f13769bd1bd53523db1e174f16c671afa3,0x78a1ac72f65c39fa96702a5d8d5a47eb4aee47daa99be4dfb548f147b])
def n38d5_7:=F Wd 794 (Y n38w 810 1024 [0x31ed8f0b854785e02c8dfaec646fd75f237e85e915cbb9315b1c1b14baf331d3f9d2e72ddaa3784f55e9c7b562723631629e20163beb31cd798c1ac7efeb5f3c,0xf5a57f13f5a6f577137eb4a7626a6397b0028a1afd4b70b546fd69349bf5a50b14f62c518aeb3a47b525a98efdd8531ed8f09c4b4c591f78c741e7ea3c2f0964,0x399ec58a3561ea31635f8e9b3c6b85afc70d962c6bf1bf663db1e17ea316354e2fa96e15af9376be0f1bb663db1e17ea312ce4b16354e2d8d5d4b70ad37937,0x2c4bb92c58d51b85abd1b856be3ae])
def n38d5_8:=F Wd 794 (Y n38w 810 1024 [0x1fa37fddf701f96a638385fe4f0bfe8485d99ec40bbe416cb0eec6f8ffb2c3bafbe3f6cb0edaef8fbb2c3b69be3e6ccf61e05c3c6c87ed53476d96fd0bfe3ae,0x1461dd7c8c3b6b91876d324f1efaa306bb5f261fe87628f0ffa34a3db1e17fd0930ff383130efa6461d63c8c3b7a30e9a8c50b92e6dce96f17a5b85e90eb46,0x16e81fd0917b2ef8c1fe456cb4c43fc87d961da58f14f61d1874b7eb4de4d4f5461da4d28f6a4c7b82977c663bd331a62c771e096a63838531e8c3c5e3a30eec6,0x5c1c2ff2785ff4247ecb7eb4de46ecb0f551b1353d534a3da9387e4708cd8f00cc77c663bd304b5617f9376be8062])
def n38d5_9:=F Wd 794 (Y n38w 810 1024 [0x217f7793bb315b187e85e4dfa17dc2736587eb69899d961fadae2636587aac98a2b7ab790766357e4deaffd09370bff7090d99ec3b793be331a6212d585fe47e,0x116a3169c4c5b3098ad8e0dae8ed76972355b5f93b5ff425fecb0fd4d262597fc987ec04b9d96f1785f96fb2c3f4b0d961fa53ecb70b562714bb2d56d7e506cb7,0x6574870ab46f9395d2dc2feef26f09efa0b89aa54bb5ff424dfa9a8dfb0132b5ccb16bfcc8d962317f989b2c062ff30f6587fdc30b658a533fcc0d96a4f16c6a,0x315cbb9315d8ba62383a5e062fea3142e4f1add2de2f0a8e574b784f25b850bd18959ec8c4acde46ab6a8dc2b1f91bf58cc8dfac5e46255f720])
def n38d5_10:=F Wd 794 (Y n38w 810 1024 [0x177d612a35278b16a3165e4b12d0b922b952c5a7118966bc8c4a0d48ae54b16e0518afb25897de8c4b2f476fe65c384a98ad8c462960314b14a64c56c706d7fdc,0xbc5fdf997b315bf5f5c4c4ae8c3857d3137ebeb82f28adfab26261c2ac78a2b7ea30e15bc9895d4ec4c4ae8d4c72f7ea37ec2191b1874b7e8546e16a9a58ae6c,0x1b5fe696cc553319c254b53388b53c6b85aff31cb0fd51b1353187ea69355a8d56d7e4dfbfbbc9897e80626a952de0dc96e17f4386e78b12a4572a58b52c58ba3,0x16e17e82e26f09e4b70bfa134f658])
def n38d5_11:=F Wd 794 (Y n38w 810 1024 [0x17f9efb2d56d5187e6fcf1d962bed5f9dfb2d56d7e75ecb0fdf9c3b2c385f9c1b2c4aff35f6587eac98a2b630fd6f2625388c46298ad8c5a9625dc962c5fe69e,0x215bac8dfadae46fd6d32370ad0646fd0bd319ce54f16c6ab52e597a5c62e97ef0b546f09eabd1aa54b783720538b6354a976b1d8ba5fbfad23b5f9bfa1cb1af,0x51aadaa354ad7e8dcb55b5462540a354a96f06e6be806ccf6a9523db1e1952c6bd33ddae8ef8cfd4785e12c93dbc0b923d187b633358f0b1b1ae151e1780b237,0x5b85afd09d96fd0bd1b85abfe82ecb1af7fa07b31e25748f53f523c385])
def n38d5_12:=F Wd 794 (Y n38w 810 1024 [0x1b6a8d52b5f4cb658d7bfd2dd96ab6bf4a76587ed522d96284cfd261fadc62e210ded64396ab6bf44b65b85fdde88ecb0fdfa21b2c4ae8c385fa1db2dc2d7e86e,0x2a5efe58d7ba30f0c6fa81b2c4b2fac072d56a44b2faa354ad7d3cd9625afd3bd96ab6a8d52b5f4eb663c3f51aa54bb5ea8dc2b5fbbf2f0bf7e9a6cb1af746a,0x6d462d388c5899315b1c1b52c51d9d1aadaf349896abee2625aaf9898965ebbe26f17855d7130edae5cb130eda65c7137e85eb56216bd555c4c4b5533130f096,0x58a53262b63836a5c1b174728352ececfd4e35100b6306b1cbdd2de2f0a8d56a5ca0dab44c462ec1e26031760b1314a675ff135278b6350])
def n38d5_13:=F Wd 794 (Y n38w 810 1024 [0xd58ec4d52a5dae98a8f170b5627159ad496abc7278b82977d6096abc951a93c58b518b4e2312cd791b18941a8c57d92c4bef462597a5c384a962314b018bb5f,0x5230fbd3c449792249ce97818bfa93c7bd2de37c96f1960a8d56be591aa57932312b3daa4c46298aed4b12ee7abc9aadab2989896ac9e26ab51aadaa049b85,0x18318a62ba87262b0c52c53992c53192c52d92c52792c52593c6b63b7f31db99985646e1c2d4b057a6e1c18279d6296255c9c5309533a7113fe4f1139e4f11396,0x2e0ca96c62d97a315de4b])
def n38d5_14:=F Wd 794 (Y n38w 810 1024 [0x52c5299315da71189672c8c4b38e46259bb2316cd7922b952d8c5a0d462d9a324572a58b7028c57f92c4b27649e2bec99e254b16a58987258b1f7a312c87abf,0x14e2c54391a93c580c5319cd38b6467a366b525aaf1c9e2e0a78cf63beb04b55e25aac9c96ab135a8d56d1d918968dc8c4b3f6462bed3c6462314b1af4b150e,0x5b5c4e0b1cbdfa8c3856d313162ed9e262d76b717162568713129c462d4b162ed0628ad8c4ae8f02fd0bca2cf671ad4977ee63bf304b561951aa314e2c6a1af,0x161fadb62705fa8c385])
def n38d5_15:=F Wd 794 (Y n38w 810 1024 [0x3c5895dcc4d425462d4b162eede261faece2625746a7ea30e15d8c4c4ae8d4fd461c2baf898774b13162ee4e263dfd723130eec670f130eebe70b1382e15badf,0x43c198a7b0f04e26988781f14f62a7c93dc14b63185e05c51ed498f461ed8ccd82977c663bd331a62c771e096a6383852e0b1a98f461e2f1c293531c1c2f0162,0x378e63b5b04c7aaf131ed8f0835d1e178c7749df198d31096a6383852c4e792c4979e12c53d8783b147b5270fc8e119b1e0198ef8cc77a6096ac2f06e277c6,0xb5619523d578e4bbe3414b52629c3f23846])
def n38d5_16:=F Wd 794 (Y n38w 810 1024 [0x2c58fad49e8b09630a58d7a58b4af462da3f231865bc91e8c3db199a12c614b0c6a58a2358a318656c93d895724f6252ce4c617461e3dd0c628f6a4bbe3097bf,0x29698b1dc7825c1c298f461e2f25462b1c8f01cc704258c2962c6daf462adc93d8a9f23150649ec06293d8a4b24f70531e8e1b9187a38366c66684b1852c31a9,0x177ee1851a98efbc18d94a7a2d435e53d8a9f14f6a49ed42d28f461ed8ccd09630a58636549e8b1af49ec5a70a7b12834a1ec4b8129ec577923dc1])
def n38d5_17:=F Wd 794 (Y n38w 810 1024 [0x146a7ea3630e96fd0ad26e58b5eaa26cb162f550f6421afdaa85b31ed493daa0a61f918f4708c8c3db1e019499eefdc96abe325aaf4c96a33424f45a92d430cbf,0xd49895da53b65a84a8c3c1baa4c3f5024d4fd6946d96a4b509518965e8d8c5a962c5d1aa54bbab3f51a9e0dc8d4c621633bd8e5ee151b85667549a9fa8126257,0xb786b751bf60fc8d8c3a5bf42a37ebff9a6fcb185fab0ecb0c6bf560d90087ed55fd961fb557b658b17aab9b2c3d5bd59d962d7aaadb3c5896aa7ecb16a58b17,0x18a8e259100b63bc331de31a1ae9])
def n38d5_18:=F Wd 794 (Y n38w 810 1024 [0x5a58f663da63d187b63334267a2d8c614b0c6a58a133f4a7b0f09629ec385261fadc6261fad06263de976e663c2fd48ade13c915b85a9456fdabc9bf6ac4e6f,0x33d878a740bb2c3f5fbcdaecb0fd7e7369b315b187ebeb82fcb70af56ab13b2c3c27922b70b5261fb57ac9b2c385])
def n38d5:=((((n38d5_0 ++ n38d5_1) ++ (n38d5_2 ++ n38d5_3)) ++ ((n38d5_4 ++ n38d5_5) ++ (n38d5_6 ++ (n38d5_7 ++ n38d5_8)))) ++ (((n38d5_9 ++ n38d5_10) ++ (n38d5_11 ++ (n38d5_12 ++ n38d5_13))) ++ ((n38d5_14 ++ n38d5_15) ++ (n38d5_16 ++ (n38d5_17 ++ n38d5_18)))))
def n38x5:=(I 576 (I 256 (I 128 (I 64 (B n38d5_0) (B n38d5_1)) (I 64 (B n38d5_2) (B n38d5_3))) (I 128 (I 64 (B n38d5_4) (B n38d5_5)) (I 64 (B n38d5_6) (I 64 (B n38d5_7) (B n38d5_8))))) (I 320 (I 128 (I 64 (B n38d5_9) (B n38d5_10)) (I 64 (B n38d5_11) (I 64 (B n38d5_12) (B n38d5_13)))) (I 128 (I 64 (B n38d5_14) (B n38d5_15)) (I 64 (B n38d5_16) (I 64 (B n38d5_17) (B n38d5_18))))))
def n38d6_0:=F Wd 794 (Y n38w 810 1024 [0x146a45c10c60e3f7e4c3f7f424c3fc1e4c3f7e78016cb0fdab7930718e0a210d7ed5187eb5f261fb590937ed7f424c3f7f70987afc1e4dfad7cf0987afc3ec006,0x83c987efc6ec4c3f5bd1a831838c705fbf461fb2146fdfd0a30ff079e130ff3c0fb130fdf85780cd97f03f7f7008d90fdab7a07ed7e7803ecb507efc04d96257,0x29178fdafc987afc1e41fb5f8e180dd961fade4d4254625388e08952c5a962c5d1aa0b189b731806bf7e4c4ae96a7efe849a83fc8bc4d48b8218c1c7fa30ffa1,0x2c5af5f829b2c3d7e0f04f6589522f1fb5461fad7c83f6bfcc4987efee130f5f83c98ed7e7808ecb0fdfdc043658b17afc0fd96257])
def n38d6_1:=F Wd 794 (Y n38w 810 1024 [0xc5f801f886bf6a96fd6be8dfb580a37ed6428dfbfb88debf079e137afcf03ec41fb5f86f883f6a9a8257afd03f6b0147ed7f428fd63f6bfb88fdafcf033c0ae,0x120fdafc75c41fb54d410fc82fdaa43f5afa07ed6028fdafe8507c7eb1fb5fdc40f5f83c70c4dfb5f8df89bf6bf1bb137ed5bd1bf6a9a9c516a4788459c45cbd1,0x7b580a37efe851bf7e656b84c3f7e5ce261fa9a8c3f7e50e26a7afc8bc4c3d5351a9162145c147887aa5876be8c3d6028debfa1468b0ec6f5fdc07907ed7e3b6,0x17eb3992e57645f9c5fb54b7ead592dfa9bf468b0fd4b7])
def n38d6_2:=F Wd 794 (Y n38w 810 1024 [0x24e57645f9c5fb54b7eb5fa1268b522c3f7f86934587efccbc4d161fa96fdaa6a345895d3151e28c3d16a45c1478fc878459c45e05172f7ea43f59cdfb80ae,0xb162e9e20ef67107183dec779647888517756478c145dc59160d45e0511ef7ed51a9fa81462574b522e0a3c43f5af9312ba5a916217ed5187eb501261fa9a89e,0x11f1fb5f9e02db2d161fb56f262574b522c42fdaa30fd69349a98d4254b129c4b12cbd2c428b828c512b1a2c5ac])
def n38d6_3:=F Wd 794 (Y n38w 810 1024 [0x17afc987afc1e41fb5f8e1817d97f04ae97f1488bc441de8890f3f521facd6aa3f81fad7c83f6bfcc49fc0fd487ed7f709fc0f5f83c83f6bf1c3137ed7e780b6,0x6bf09365895ebf26fdafcf023d99ec3f7e0decb45a84a9705fb5461fa8146a4587eb5f26fdafe84987eff0d261fbfb84c3d7e45e261ebf07931dafcf018d9625,0x8958c5ac62c5d230bf6a8c4aed7c9bf5afd09312bfee14f0f5f83c9bf5af9e067b2c3f6bf0bf65bf6bfa10bb6587ed7e16eccf61fa8c4b5f93ed7e7815ecb0fd,0x67b5327b82c630bf51895ebf29edfa96fdafe84a7b0ff0794f6fd4b7ed7e781aecb12bd7e1a6cb0fdab793129c4cf])
def n38d6_4:=F Wd 794 (Y n38w 810 1024 [0xb0ed7d187ac851bd7f428c3fee1e130f5f8cf8987afc54c4c3d7e29e0fb643f6bf0df678fc6254cf0fdafc83f6bfcc4b8bed7e781b6ccf625749ec3c33be1ae,0x2246ccf61d2c3d7e3a611f6587afc6fc236cb0f5f8dd844d961eade401618c21ae961db9d5461eadff261eb21261eade93d874f168b5063071915a2e0bd52d1,0x2d7cf067d962c5ebf1976587afc1e2d6cb0fdafc59d961fb5f8b1b2c3f7f7057d961fb5f8abb2dfad7cf054d961fb56f261fb5908a7b2c5af5f89db2c3d7e3ae,0x5915a2e0bd52d161dafa30f590a37afe85187fdc07930f56f1eb1e667b0c630bf5187ed7e356cb0fdafc69d9618d7efc68d961fb56f20087ed7e4c3f6b2126fd,0x33d874f1618c1c])
def n38d6_5:=F Wd 794 (Y n38w 810 1024 [0xa2c3f7e69e2e2118afdaff31261fbf32f130fd6f4e2c31838c6302c8ad1705fbf461fb2146fdfd0dc261fade8c3f7e56e28adebf24314f61fe47e261eade0f3c,0x3f002d170517788b435fad237eb4de81fb55777c9bf6bfbbca7b0fd4e2d16a0c8adfb5468b0fd6a424c3f5bd16c4dfad7e8d29edfa9e2d16aed52dfad7e84a2b,0x58c4d798c0358c4d198c6058c7bd9c421ac625ec8b3d1e35a2edfc8bb732370e08bc28c5bc7ea5bf5e4d548adfb57a37ed589c9c5b1a99c586345838c8bf2cd,0x1e2ed3cce22f19159c])
def n38d6_6:=F Wd 794 (Y n38w 810 1024 [0x354d261fb550b14f6a099ec1c4c7b64f70591ff21ed1666864ff8d1630b186358c5099fa8c3f5dbc8c3f5b8c8c3f5a0c8c58a78b82ce33d1e20145df5876bf3c,0x1468b0fd6be4c3f7f70987afc1e376cb0fdafc6dd961fb5f8d9b33d87ea7168b506456fdaa34587eb4de4c3f6aafe20fdab7abb8987ed558c4c3f6aa76268b0fd,0x238ecb181671a11185fb54705fad7c9bf5afd0930fdf997898c0f7f70a787aa5876be8c3fee03c70d9e2c31838c8adfb5f930f5f83c6fd99ec3f538b0c8adfb5,0x19ec3a587afc1e3a6cb0fd6be4c3f7f70987afc1e39ecb0fdafc72d961fb5f930fdfdc])
def n38d6_7:=F Wd 794 (Y n38w 810 1024 [0x678445e3f6a8c3f6af461fad7c987ed51ec4dfb5fd0930fdf9a7883f6bfcc4a2b4587efee130f5f9218987afc1e3aeccf6a099ec1c4b185fa8d418c1ced7e3a6,0x731261ff86930ff32f1456ce3f2cdf90f618c5e31838c6302e961d9cc98adea961d6adf461ff46a30ffa1b80fccff8c6174630bd7e42ecb0fdaac989838c7051,0x16312f74b0f17a58779355187ab1391a98e0b38fcb35863178c60e3b5f261ebfbbca7b0ff40f130ed7e8d29ec3a62b45a9ea968b0ed7e84987f9a78a2fce21ebf,0xb136e63135e6300d63134663181631ef])
def n38d6_8:=F Wd 794 (Y n38w 810 1024 [0x1704267fc630a5863533d838e8c3bb791876eb230ed064e2c1de9e2c1c4b1ef4c5f9c67a3c6fc87fc00b45df591b87063169e631858c5a399c45e3189ef3d7e0f,0x5838ff29ec3fe848fd99ed41d1de383d518740a353b5f261ebf4031353d7f424c3a587aff0d22f6587aac78987ab7930f553b130f54d28f461ed93da98ccd64f,0x2fdf973b2c3c5fdf96fb2c3f6ac4e2976587efeef2776587abfe4c3d7e82e28adebfa1261d2c3d7e69e28a1ebfcc4a2b74c56f5fdc243667b5327b8212c614cf,0x315a2d4fdfd0930fdf9c18987efcd7d732c5ae8c5af5f97fb2c58bd7e5eecb1efed7e5decb12f])
def n38d6_9:=F Wd 794 (Y n38w 810 1024 [0x162c5d2c7bd8edfc8bb632370e0ec6f17f6a8c3f58fc8c3f57dc8c4ae98adfab5640fd5a37c9a2c3f52dfb5fdde4c3f7e87628adfbf4171312bfe8d26257fd0dc,0x58c50b99159c63136e63135e6300d645781631ef6312f74b45878bfa917e34587e85e8c3f59ec8c3f59dc8c4aece6461facde4e2d16a12a5894e262b958c5ac,0x2c4b8148ad917e59bf21ed1704318bc952c5a962c5d18a17278b0712c1cc0a58f7a5dbf98ed8ccc577ce37e005a2efac8dc38318b4f318b47338fc878bc])
def n38d6_10:=F Wd 794 (Y n38w 810 1024 [0x4987efd00c4d48b0fdfd0e1b9625748ad9c5863178fdf997b2c3f5f4c4c3f5187ed563c4c3f5187ed5bc987ea30fdaa9d8987ea30fdaa69716c6a12a3129cfdc,0x9a7b3c5896bf3476587ed5bcb8a2d4254b129c4c512b18b58c58ba78838c8aa4719df38df8010fdaff31cb509522b659ad1778e0c62f1fa8d425afc987efe8d,0xbf7e7eecb0c6bf7e7e6cb16bd7e78ecb162f5f9e1b2c7bfb5f9dfb2c3f6bf38f6587ea30fdafce0d961fbf35f662fc6257460e3f7e4c3f7e82e28ad161fbfa1,0xb78bfb548adfb57a353f5028dfb56272345895d317e7168b522ef1fad7e872c61])
def n38d6_11:=F Wd 794 (Y n38w 810 1024 [0x19ed4c8ff90f68b334327fc68b1858c31afd461fadd6461fad0646a67168b5095315cac68b16b18b174b1ef6633be005a2edcc8bb6322f0a2e7bc8b97bf6bfa1,0x14276587ed5ff417678b12d7e826ccf62574630bf7e81ecc787ea350952c5ac62c5d2010fdaa312ba5a9fad7e8dcb5096a8c3f5028d4fd6be806ccf625748f6c,0xbf6a8c3f5afddf99ec3f7e9a6cb0fdafd28d961fb5fa4fb201618c21afd461fadceac872c3f7f77a23b2c3f5187ed7e876cb0fdafd0dd961fb5fa15b2c3f6bf,0x587ed54cc53d87ea30fdaa97bf9625efd461facceac072c3f6bf4ef6587ed7e9cecb12ba5a91621])
def n38d6_12:=F Wd 794 (Y n38w 810 1024 [0xb18b4731a917051e22f18c4db98c4d798d1601ac63dec625ee961e2feb44c5afcd261fb55f7130fdaaf989897bf577c4c3c5fd5d7143d87ead58a2b7ed54ddf,0x2e96a45c1462fce21fb5627135278b6350951894e2382c8bf2cd68b8218c5e4a962d4b162e9c5838963de9b35a98d578e6717059c6fc00b45df591b87063169e,0x5187ebd79187ebcb91895d2d4fd793230fd787230fd7832456fd0bd187eb3d9187eb3b92287eb31aa515895eaf261fb564f1350951de383f5024c3f6ac762625,0x162c5d2c7bfaf96461faf8e461faf86461faf6e])
def n38d6_13:=F Wd 794 (Y n38w 810 1024 [0x1624fcc624ecc9e3dec8ae4ccc624bcc624acc6247cc6244cc6243cc7065ec6241ce961e39c961e37c962145c178bd2c3c6592c3c63ba9c5a2d4254b16bbe5abf,0x8bc63146e65c381dec6281cc6280cc627fcc627ecc627dcc627ccc7067bcc6276cc6273cc6272cc6271cc626fcc626ecc8ac1ac6269cc8af02c6266cc6262cc,0xb13c663073de98b3d1e35a98017058efdc8bbf322ef8c8bbdf22eedc8bbaf22ee7c8b4c519f6c60c6a45c1462fce230b18b3f318b3b318b37338df90ff801])
def n38d6_14:=F Wd 794 (Y n38w 810 1024 [0xca992c57dbdee8c3c3191df583388bc3bd3c589ef278cf4402d177d60c62d3cce22f0e278b136e4b077cd792c1c9a325839814b12764cf0c6286cc60eff7f6bf,0x2960314b14a64c56c705917e62dbe4ff966b458851704318bc63164e631626b52c5b4764c5625dc98bf314df27fcb35a2c428b8218c5e318a273189eb58a58b1,0x162506a312cd191897028c57d92c4bef462597a456216457059167a3c6fc87b46e1c8bb7f22edcc18c6163168e6451792a62fc62314b1af4b150e])
def n38d6_15:=F Wd 794 (Y n38w 810 1024 [0x9456c61fa179456a4b5414f19ecc67364ff966b531df598d578e671621671704278b169e4b50bc951a93c5b1a85a917e4f68b108631792a58b4e2312cd7abf,0x11814cf624fc99ec4979d27b0f18ee94f61e05c5c587ebb989895d1a83f5dbc4c3f5d8c4c3f5d7c4e087eb758987eb6b8987eb698b8b0fd6871312ba3071fad06,0x1099ff1a993fe382c6a45dfb91705177361852d48bbef22e0a2ee4c18d4c7a30f17898ff90f68b334318c2c618d3899ec4e7933d89b7267b13664cf601a987b,0xcf770664f76ce])
def n38d6_16:=F Wd 794 (Y n38w 810 1024 [0xb12de49ec58b94f61e18c51ed498f6c9ed505387ef91ff308df21ed178065327bbf7327fc68b55f198d16abd331a8cd647fc87b4599b0593fe34c58ee3c1fbf,0xf5a53b65a83f6aa36cb12ba3531a916210c60ef6312f7ea30fd66754987eb49b99ed42529ec4a70a3d187b6333593dc1099ff18c29618d9527a2c6bd27b16a4f,0xb0fd7ab5589d98ac3f6ab26cb1087ed4987eb4b1eccf61fa515b22fc9ff002d16210c62f18c21afd461fadcea93630fd69bf3c587ed54fd96257460ef7ed4987])
def n38d6:=((((n38d6_0 ++ n38d6_1) ++ (n38d6_2 ++ n38d6_3)) ++ ((n38d6_4 ++ n38d6_5) ++ (n38d6_6 ++ n38d6_7))) ++ (((n38d6_8 ++ n38d6_9) ++ (n38d6_10 ++ n38d6_11)) ++ ((n38d6_12 ++ n38d6_13) ++ (n38d6_14 ++ (n38d6_15 ++ n38d6_16)))))
def n38x6:=(I 512 (I 256 (I 128 (I 64 (B n38d6_0) (B n38d6_1)) (I 64 (B n38d6_2) (B n38d6_3))) (I 128 (I 64 (B n38d6_4) (B n38d6_5)) (I 64 (B n38d6_6) (B n38d6_7)))) (I 256 (I 128 (I 64 (B n38d6_8) (B n38d6_9)) (I 64 (B n38d6_10) (B n38d6_11))) (I 128 (I 64 (B n38d6_12) (B n38d6_13)) (I 64 (B n38d6_14) (I 64 (B n38d6_15) (B n38d6_16))))))
def n38d7_0:=F Wd 794 (Y n38w 810 1024 [0xf6bf3c20fdafc33c0aecb0fdafc13d961fb5f823b2c3f6bf03765895d1a9170431838fdf930fdfd0930ff07930fdf9e019b2c3f7e016cb0fdafc987ed7e78006,0x3f1abe310fc70422c1de8b0711625efd4b0fd7cb2587eb33aa8c3f5a461fb54df930fdac049fc61fb5fd0934587ea5fc61fb5fdc261ebf07907ed7e38627f187,0x1ed7f70987afc1e4c3f6bf3c0cf6587ed7e176cb0fdafc2bd961fb5f847b2fe3507ed7e0c6cb0fdafc17d97f03f6bf05b6587ed5349895d2d48b10a2e0a317e71,0x19ec3f5187ed7e1aecb0fdafc34d962574cf08b077a2c1c7ea587ebe5aa8c3f5af930fdafe84987ea587])
def n38d7_1:=F Wd 794 (Y n38w 810 1024 [0x1afe8d27f187ed7f424c3f6bfcc4987ea587ed7f70987afc1e79961fb5f9e0cfb2c3f6bf16b6587ed7e782a6cb0fdafcf053d961ebf3c0fb678e43987ed7e1b6,0x1cb0fdab794f61fa9c5a2d418c1c64568b828c5c874fc8759b90e00bf8c43f1c108b1788b086bf52c3f5f2c961fadceaa34587eb48c3f6adff261fb590930fd,0xb0fdafc75d99ec3f5187ed7e3a6cb0fdafc73d99ff1887e3821fa961faf96aa30fd6be4c3f6bfa1261fa961fb5fdc261ebf078e1b2c3f6bf1bf6587ed7e376,0x2d48b10a2e0863178c60ef63071d2c3be5aa8c3b5f261ebfa34987afe84987aff31261d2c3d7f701f98b90e])
def n38d7_2:=F Wd 794 (Y n38w 810 1024 [0x390eb35fc6af8e08458bc45838fdaa30fd5ab7c987ea587ed7f46930fd4b0fdafe86e662b0f5f921b33d87f91fb2d41ebf22f667b0e917e71f93fe59ac3d7e0f,0x5c108b071fb5f930fdafe8731cb45a83f51a83f6bfc372c3f7e65ecb12ba456c8bf38fcb37e43da2d48b8218c5e31838c6302fd461face6462574c568c5c8771,0x21fb5fa01b33d87ea312ba62b45a918b90ee390e9efe357c62108b1788b077bf6a8d161fad7e87317e30fd48ac3f6bf34f678b0fdafcd1d962574c5f9c7e357c,0x2c3f5afd1b96a])
def n38d7_3:=F Wd 794 (Y n38w 810 1024 [0x1261fb56271312ba3531c1645f9c7e59ad16a45c10c62f18c1c7eb5fcb0fdafeefcc561fb5fa0bb3c587ed7e826ccf61fbf40f65895d2d5f188422c1defdafe8d,0x589ef322e43a7bf8c421162f0e3189b73189af31806b189a3318c0b18f7b1897ba5878bfa8c4ae98b90ee2fe350458bc7ebe59187ebc9aa51587ed5e4d41fa81,0xb522efac8b55e391e390eb358851e390e9ee0a370e45dbf9176e645db18338e4398b4f318c2c62d1cc8bf38fc6af8c43f1c1178c8b90eb35fc70422c5e1dec,0x6cd])
def n38d7_4:=F Wd 794 (Y n38w 810 1024 [0x25c5b1a84a8c4a7122fc9ff2cd68b10a2e08631792a58b52c58ba7160ef4f160e258f7a62b5322b10b22b45aa0b22fce33d1c677ce37e43fe005a33da83f6bf,0x2c3f6ab1ecb0fdab7e587ed54ed961fb54dccf625728f461ed93da98ccd64f704267fc630a5863533d838fd261faede261fadd6261fad06])
def n38d7:=((n38d7_0 ++ n38d7_1) ++ (n38d7_2 ++ (n38d7_3 ++ n38d7_4)))
def n38x7:=(I 128 (I 64 (B n38d7_0) (B n38d7_1)) (I 64 (B n38d7_2) (I 64 (B n38d7_3) (B n38d7_4))))
def n38d8:=F Wd 794 (Y n38w 810 1024 [0xb1838fd461faf96a930fd6bf961fb5fd1b961fb5fd0e587ed7f98e587ea30fdafee6587afc1f961fb5f8e1b2c3f6bf3ccb0fdafc33d961fb5f82bb2c3f7e066,0x19ec3f49895d22fce3f27fcb35a2d48b10a2e0863178c60ef])
def n38x8:=(B n38d8)
def n38d9:=F Wd 794 (Y n38w 810 1024 [0x2c3f6bf])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L:Lo n38R n38T 10:=by
  have q0:L n38T 0 n38d0:=(hh81 (by decide +kernel))
  have e0:2 = n38d0.length:=by decide +kernel
  have f1:=S n38cfg (nx:=n38x0) q0 e0 rfl
  have q1:L n38T 1 n38d1:=(f1 n38d1 (U 2048 46 [0x86b0da1ac35]) (by decide +kernel))
  have e1:10 = n38d1.length:=by decide +kernel
  have f2:=S n38cfg (nx:=n38x1) q1 e1 rfl
  have q2:L n38T 2 n38d2:=(f2 n38d2 (U 2048 46 [0x10fa1f4388730ea1f43786d0d61f43b8730ea1dc3586f0da1ec3c]) (by decide +kernel))
  have e2:40 = n38d2.length:=by decide +kernel
  have f3:=S n38cfg (nx:=n38x2) q2 e2 rfl
  have q3:L n38T 3 n38d3:=(A (A (f3 n38d3_0 (U 2048 46 [0x43a87f0fa2044888510620c3e89f0e61dc3987f10e23c3c88b11a1ec3886f14a1b4358710dcbb458]) (by decide +kernel)) (f3 n38d3_1 (U 2048 46 [0x21d45187314e2a4498b512222444]) (by decide +kernel))) (A (f3 n38d3_2 (U 2048 46 [0x990c78a116e2e4578ad1422ac5a8b314e1f44a89313a2ac4e]) (by decide +kernel)) (f3 n38d3_3 (U 2048 46 [0x11322d4578af15a2b44b8ab1722ac5b18f13499132]) (by decide +kernel))))
  have e3:250 = n38d3.length:=by decide +kernel
  have f4:=S n38cfg (nx:=n38x3) q3 e3 rfl
  have q4:L n38T 4 n38d4:=(A (A (A (f4 n38d4_0 (U 2048 46 [0x86f11cbb43c8811062193288d10a2043e87f11085c4526511063ced8730ea1c4369d64ca79ceb9793ba75cfa]) (by decide +kernel)) (A (f4 n38d4_1 (U 2048 46 [0x2254492650f49913288cf51ea132a024c95a4fc2651267f8687a8f5264c422644ca1f93294e5d8991322650f0991329450f89949a2644ca4bc3d87712099132,0x11322e8560ad1ba394658cc15a33056]) (by decide +kernel)) (f4 n38d4_2 (U 2048 46 [0x26846c8f25da354682ed1923b13289d15e2d13226528a2b4598e314e25c4c8b516c991328b015a27c5c89b16a2fc588bd15229c528a3140961768f11dcbb44f,0x23944a8e71ae29c6f0d11a233c508a51b632cd00ac4ca271762644ca364ff8ab1be304698a31d61b1329a84ca364748c815a384618df1ba369768c7188bb47a,0x13ad12507352262404869df48063d0626541463d0418f34c63d038fa1a063ca818f28e3d8c793631e3e473]) (by decide +kernel)))) (A (f4 n38d4_3 (U 2048 46 [0x2634a23533ae6e5139a736e890689b343e874a996489275ceba1a89275ce69cd4368b1b09f33ad124eb9d73acbeceb18d43275d0b3601a2850bc2fa2f284d08,0x5159954528ad029ff3ea654c9]) (by decide +kernel)) (A (f4 n38d4_4 (U 2048 46 [0x27fca2448892455024493e4bed179d745a45224]) (by decide +kernel)) (f4 n38d4_5 (U 2048 46 [0x135a4f4d893926a3dcdb9b937629cd79bd1fa44cda9b334a4ec9992f37e704a192d2504cc935d124a4897691f32e46c8c]) (by decide +kernel))))) (A (A (f4 n38d4_6 (U 2048 46 [0x13dc5e4ea9e10fe588c718f2c659c949692b6564d595129e53ca795529a5145b9404c8994fe93532247cff94528a534a594858245ca2]) (by decide +kernel)) (A (f4 n38d4_7 (U 2048 46 [0x98d31e660bc18d332614c198330661cbf97d2f8634be97b2f5124bf9d12fa73cbd9772e25bd1196f4425bcd1]) (by decide +kernel)) (f4 n38d4_8 (U 2048 46 [0x295d2a9a92be584b297b30e37cb996d1fe5acb7967266934e99d6ad24c3cd9b346a1c4d10d134672d10a223c294d289812ea6852d0d01a2664cc9ff31262c7c]) (by decide +kernel)))) (A (A (f4 n38d4_9 (U 2048 46 [0x2724e212748e91264353388d4d219c747a8fce2a394763948c88d38646cdf9bf3766dcd918e31e4751b9aef363ec990d1340c94cfa321a255868a5864a67176,0x275d2ea4f388344e312749692264]) (by decide +kernel)) (f4 n38d4_10 (U 2048 46 [0x638c79d73a4638c718e31e75ceb9d73ae758c718f21e41cc19d921a75c859d73ae424829113e25fcec97d3a273ce79cf39a7c4f118f3b274a244493da7acf4,0x275ceb9e33ac63cec18f3ac63ceb]) (by decide +kernel))) (A (f4 n38d4_11 (U 2048 46 [0x27fcffa013f4becfc18f2567dcf89e22f2764eb4493ae75cf11793b275ceb9033ca614f85533ae75cf59e84c8991322653c8991328e73ac991322644ca75932,0x129e80ca29353f24bcfb3606c0995012fb40680cff2fb2b499132a0127e7e47499b2464851898e4ca51492]) (by decide +kernel)) (f4 n38d4_12 (U 2048 46 [0x9554b2554ae86b462954aca4d2d28b517a2d45a8951295343e8750d95141a830bca0a5f649d05]) (by decide +kernel))))))
  have e4:819 = n38d4.length:=by decide +kernel
  have f5:=S n38cfg (nx:=n38x4) q4 e4 rfl
  have q5:L n38T 5 n38d5:=(A (A (A (A (f5 n38d5_0 (U 2048 46 [0xbb0688921a063868d1015a22893ce4159dd0f5362eea22c9e3672111243a555c4d120ce2c90e1552aae29b561c16430a4ce1cc3786c890c298586a5121ad2a,0x1bf4538b0d8e2bee68a3b5a25b7edc713e2c4528ad13a2c80318f160c645731c63a2945689b156264548b516e2d4551a1128ae95113111c4c44611911e24446,0x750c70d0158758930ac228590aa1302285e0a88a05f4c645908c31c63b7f]) (by decide +kernel)) (f5 n38d5_1 (U 2048 46 [0x5ac6d89b5546ec649071963144c3464c9ea52c9274a1ea4948c242c5acff8be42c99bdc92b17a3010b16b1f05acff8c918e2e45dd0f0da25e48e371754745c,0x2cf5a77051e099d978ed1d6181332671d21812c94924247c8e8d92058746e8df1fe3590b2d62d63510b2d62d45ac692164ce344a192519c858b516b19a3dc8d,0x11e63d0c7]) (by decide +kernel))) (A (f5 n38d5_2 (U 2048 46 [0x157141b91220999332662d4b517db961185947d944ac6e416b9445a863dbeb8c2d632c6490f2185adb716a2d639c809051c899c7e9124ccae8b5b6f1f642c98,0x24dc9a18e4eb29165e3a5ac5a87d2fa67c3ee4635125c99ca6288ee42b06777325a4eca0c801a2489332672364617dbaa11a462adba923099dd39172664512c,0x9947921727e52c9c2fa11b9549c55bca4a397d57411b22f2728e31f33f23]) (by decide +kernel)) (f5 n38d5_3 (U 2048 46 [0xe5cac0ad2acc94a68e31c2281a355d1dca092e3605f4be9b0e5bcb8638c79464ce3b13326728a50c3889f91f990c792c1a03444e56231c63e46e5c09b3fbd8,0x9995d9652a2624c39805765ecb02ba5be5a4be2ba4cc99cc195c5745acbf96a57485cba9c12b6684e12164b2561922164b04c4aa1192a05acab3252aa544a9,0x26e4ba99e4b085cd932e42c964d50ac33a6c133267330a24b395535e6b4d328931e589449725461d933cca4ce661449a92bc464c632e42e6105698a5765f133,0xc90c718e1a266e80350158c94c29aa1a2659920ac64a6f192977344344c90d01a0344c896c1a26d4db18e31e668683252acc91929bf29e7110b9ba4b085cb8,0x2b04445615a730bcbac15a728bc150c8c8209819d38a70ce03245f4becce08c67c2b192324158c90560ad2f2690670ac676654b70ce5f4becce0cf36f208c7,0x13a956f359d44cca24e7]) (by decide +kernel)))) (A (A (f5 n38d5_4 (U 2048 46 [0x638c79c93a063ce7758159d6ba918e31c638680d01a0638560ad39a75c3a8a39139c0560ad39674ba90d13ac5e7379d45f55d2ab08d90f9b4e917822955893,0x636ca0ad3fc6709c9fcaab784fe30a334a1f49e85d3c4d4fc6e2d10c282d9f630a7d02b19dd1ba39445ce5105b95dd047f4a06ba19db07640c6d933b2718c7,0x31b504069006826350d18b2e6dccb6a1a2c68fcab155e98508aaa6c283d4eaa341a8554caa141026056a13412a2546a0aac8340f11e01a1d58f1cc7a53636c7,0x6881ba39ed056a123f318637]) (by decide +kernel)) (f5 n38d5_5 (U 2048 46 [0x34df3ba3346e8c51acbfa6b1cf3a0d1d03191582b055e880cd552aa678d13a19448c2d0fa1d44686d14a1e31b65e3be7342bae759e7f40ba5f3e283d403473d,0x39f527c574c2dadb3b69730e5d35b1872cbb55aa8d4b0d1d56a6f5529b553280ad298545aaf4869852030b47e8f3ac0d138e2e51d752eb32f69cc71cf28e93a,0x3a01561274e5b4681a6d8df1b534a4d1329bd3288f4ba91d38a5f4c7a6533c694a692635e8bd22971cbc674b6951764488934766f88d934e5976c63cff17e2e,0x10f31962d]) (by decide +kernel))) (A (f5 n38d5_6 (U 2048 46 [0x29414119d51282545aba512add30a87494a04f2a05492a5573ae34e6ac530aaa6c2a8d50adb512a7d69a735669802ba02507a8986a7b4acc31562ad49632c64,0x8ca975784c08c]) (by decide +kernel)) (A (f5 n38d5_7 (U 2048 46 [0x4d550a98da31875c20941e83543eb031a85f56aa9d56a9f54aa488e85f531302304c08ce9f066a5549957521da19ae9c0b6a144daa351ea0d5ca8956282f49,0xac7d76b114405745eb092c28233aafd6028957e9bd0aa6d566ac74913956a9809a1314ba8452caac64cd81a32094ac9752a]) (by decide +kernel)) (f5 n38d5_8 (U 2048 46 [0xa1f4a283d487e1b0a1141e83503d6b5b6b5944e59420b9d6a28941eb65062e62584b505ad8844ae86b87baf680973d7159ab2b684cdab533223d4488eb275e,0x1aeb7]) (by decide +kernel)))))) (A (A (A (f5 n38d5_9 (U 2048 46 [0x33d599b3567ecbae7b2da7f4f5958ef64ab5d91a7d64c462cfad56129ed871184e2c1d85b0561abe92c0d19f02b67bd215e21f15daef5da38d73ae3ad75cd17,0x2d5dacb546a8aa4e4b45176d351864f66ed0c36dd3a674c59d565672d15a5578c9f4bab2b436684ac79b4b69b4dda2b49a765dda1b47a59125a0b519474ad9c,0x62d706e05bdd276f2e7dbb2ba2a2dd0a8b7257cae8aab71100545b687e576d91673fa59ed85bfb296bcbb13a]) (by decide +kernel)) (f5 n38d5_10 (U 2048 46 [0x2e195d2bacfd9f1332665bcb7dc92a3716e14e50acca193db10ad0e375326b74ac95a8560ad6c2df9fdd26c8334dbe618159030560021580085640d3082b15b,0x9d046cee159b1dd8bad752eadd39cc15994519ba215a1d6eb749749592b5ba5106e89fdba1742e80562e173ee775ee9e546e35cbb8972ee40b7acf496e55c7,0x5dcbb776aeca24]) (by decide +kernel))) (A (f5 n38d5_11 (U 2048 46 [0x2ff80f0d031c6386801f83b41dfebfb7f2fe09341824d0660dcd57ef05e0cca77e6fa868c99a2b255f5bed7df25bcac9da2646dee2822702b30b0acc2c2b30b,0x3463f0ad8ab58e1f12611b585d1c2c1a30b1fd0ad40f0a893c2b82910602c25b3f00e11d9d8070561018db3700a20c1fb3111609c1181f03605c0980d11e00,0xc4b88f1161fc4387f0f63e]) (by decide +kernel)) (A (f5 n38d5_12 (U 2048 46 [0x2b2010ac7ef1f08e2969d02204633e9d222068d086a31ee3e8865106763c2fc2f0636d00d08bc499fbc74dc1a20c668a1a3120ddc5015b14c422898fb13e26,0x2ce65dbd9a2ef3d8aec60b416e50c9fa92bb048d415df26176c961a03422cc9231b68e469ce1a30e856bf1a46f86b3c8011049e1c0ad7e95a046d658fcce99f,0x28ee55a34adef5c4bdd995af55e9bccad6ce613caf7d72dd89ebf9628f32956ead2f42b5caf9705860cbef96f2e60bcb196af6cd1caf966f2df6caaf2b5f185,0x1582b2c59aa15896d5fce19bf35e68ccd78b46580ec998731332cc06a674658]) (by decide +kernel)) (f5 n38d5_13 (U 2048 46 [0xfd71608caaa74856570adef0c4fddb9b95b5df56aacb0a056affd802b056c1b782276cfcd96bb2a598cda7ec9757e2b1417351facce7e9558560ac0002b000,0x2d4e926cd5e7b36770893ac2b2b8a3777628eeecece96e92b55658582b57aec574aef68daf7d973a9923264b0c80470ce64342868ce99ccbe893e3211955093,0x1005becce1580685604a158020560081582b0c718e81c2b2710ace3f451760ac5eb43004a76a248568f3259f8ee67d0d011c220460881583d0560f552aeb856,0x19fdd73ac406808638c7b3d94acb65088b90034068]) (by decide +kernel))))) (A (A (f5 n38d5_14 (U 2048 46 [0x372ab5cbaea878dafcc996c3451ccab403716850ad8385e8bd0d01a342056d079e4638c740680a2b6ccb3f94d008f14016ff3505656280334bac7bda00d8e41,0x3434efce33b02b06d1dd167788560ad6ab300560aceb82b3af0ac158638c7b459603406875aeb063dd9cf169a8fe868ae1a03406875d3b7740680d0801d44f0,0x250ea39c1a7f50e9c448159a30560ada4c2320700811b430470da3b8be97d0ac15ad5e61c2e158348bc686d0af7869]) (by decide +kernel)) (f5 n38d5_15 (U 2048 46 [0x358a62d4c1a03426ad61a9c49893d6023357944d59a9849893d58233559442fc5fa79ea8b17a98bf1a99dc6a4d4d223526a4d4eae4ca990246aa4ca99270ea5,0x383b756eb59a9cf06d87adab2767e0a4cf82133e064cf814e2e03c037fefedfbbf099efb267be957ef9267be35a575dec4ceba6f5d52111316b1d59aa022067,0x6bbe3260b8c716d9fb3815d6fe2a0d6b70cdd72da156f0455a58156932449c037fefcdefadf84f08d6c8935a933]) (by decide +kernel))) (A (f5 n38d5_16 (U 2048 46 [0xc2ee2449b84010c718e596878c718f5327a6e0dbfb027ced9c03afef8ed2a21b767cede30943f6d8c668a5976c4f4db4e0b6b6d7a73546a8539a9e61066ebc,0x361b452fc5f8b29852fc5fa7aef2be5b4f616f1004617780c7d7fbbcbb8c730bbb49a16518e6175f6ec2c031f7516170431f7493230bb94f0985dc861371989,0x38d6c2e302f35ff17e2c594c28bc1793df8a53c08b7d36a9651785fa8b6c2d7e31b88f12a20617878c6e20594c28bc1795367b70de19b145e0bcc05b12f9ed4,0x3706e1db0d95b2618ddf0e3726df6c9b538d621c25b4f69717c2388b24d12da42f05e4fbe2388321610c797e71d0c6191b4b77e0fd9db37662b19442f066ec4,0x186046313b8c234fee1fb845e0bc2fa5f463364a2bbd289cfcdc1b7f6de19e2382b892246cc89112706449c1499132449bcf04f078aed9a1d6e718e31e90436,0xaa8c26de]) (by decide +kernel)) (A (f5 n38d5_17 (U 2048 46 [0x1918bc08c5f4b0eea555c29126e8e2000955700de9b9c236ffdccaa8f0ef2dcb45f87ee11782f0230465573ea836fca033f7706dddb986b8baab30941b726df,0x9cf1b2ec3ac23046556aa8bef19558ab386aace1741f8261f2fb86f8d7182fbc48bbef1178aa8bef0e2c1bb9558bc5545f78b70c26941f768bc08c5f4996eb,0x39a5d4e53cd2e9f28e665bf9872fb2fc7395933e53ca8c1723e4e2f2c3f21e4e60ab452be4dc93905e32664cf8f944288b409cd812a2544a8f252665bec2722,0x39a1b02fa5f6eaf2ab5bc78338670ce19cd8508e6572f93f2e33f720638c73613e0d873136031c63da7e3a1a0340680d01a0344f8e646c2e3723361554d81b0,0x3a65e48a1d57a0944288b40a2139289640a8d912734c0a0c49e7b6371673c2edcec2b2530ac3f0bb738badcdf9b176e6bcdc1ad7c133cd79b182b11420d81b0,0x2b9744b255c3a194119dd269d141eb0507abd30]) (by decide +kernel)) (f5 n38d5_18 (U 2048 46 [0x1c9951ebbd76c7941282ab957540eb6238470ce55dd54a0aae19d5c7ab1412835a7a9d3feb43386756dea8504a1f56ea9d444e749138273a774dae7d3ac709c,0xece937b0993]) (by decide +kernel)))))))
  have e5:1182 = n38d5.length:=by decide +kernel
  have f6:=S n38cfg (nx:=n38x5) q5 e5 rfl
  have q6:L n38T 6 n38d6:=(A (A (A (A (f6 n38d6_0 (Y n38h 1077 4096 [0x2fe7f21ea872bf8686a0443b576c654c6c6c6c6c7020d408347043f6e10dd8a571eacb1e6588350d94131cf9b0febf29d90d543757cd8630aae4660e5bd5d1,0x315a27a8a2e3d229315a2728a0e3d456882a212886dc5c40887882980290f91a1a0521eabbc62ac685b604c681204056363634083487cdc5c261d2810690e9,0x1c742ed922f250117d62c808b941d16945b748d17962dfe8b0a2cbb26226d5c74d521dbedebce0b578d22aa8aca2a28aed79c2bce070afd8360af381c2bd14d,0x617230abf6250766a54a52ba8ca0ecb69055c9aea509d3db2ca405e721e175bc9c3936c55620d16d45d76556c4a0ece9161d9721c1e2cd3decb8d16945c6ac18,0xfb691e91a3428cee91b1691b1354ec48c0a31ba468ccd54f3684a66d086cd9898917952326f2067c66e0f566db9b24f68d2cc7ba32be1118146167ef1c8caa3a,0xb3333333031fb6e43a332c27ed1659fb62629fbc793f78f390f8f31c9e3a3c66a1a1669833b355066698711368c8a31b8e9fb469617d2fb9deded9009bd23,0x5763625de6f6ded17d46a670f3879de779de77e7aab8c16aeaeaeae77ab60c2b95cc7751941d89892031283a83a3428cea83cfdcfda30a8d2e7c6687959a1cd,0x7eeb2362641e3f6d77710ce5e3d625621a1a39af23728e2cc98edea05c74705edba37b5e89db005622373c18010123628daacbd41d9fd78d6b4f5ee211c662,0x147551dd963a3b3b87c9f343866dc088558d898239b8030060047251c160c18237a8e2e00c0193eebeebeeb27dd600fba]) (by decide +kernel)) (f6 n38d6_1 (U 2048 46 [0x2abc7e8f740440835aaf1f42b47a1ed55a3e4799c8206aacde1031e23d0b616d30c5b0b62d65ac5b0b516a2d85b0b596a2da3cc7b16d1fe5d8b57b923883553,0x28288abe612c4e61654c4103e9d420867c90c8d9047516aded2424105b0b72d65a85acd1bc612c5548f04c6e2eebfa76d23c131c6ac704a4047f1020d41ad55,0x14528a91a4308649005aec41b82d2084101b02d05a0b5d883776cb2f0d83706c0b4e402d20d7f84d8372098681bc147b14241bc1490941f0cc8e90786082147,0x15d0b62d65ac5a8b516c2d85a8b696d2524bb1494126c5ac933c06f1fec9204d244ea03604c750aac90a0f214a0902204410d81d4c344108219f06d2381b836,0x250ca03da2071b03793f278f688193925c408350ed8d8f02ba4ec7824c0361021da4d2ba9fc530ad4999282041a8810ed24e4a8b606e2d66eb3a574ae95d496,0xebbc70da3e4b996a28e5903f93ecbf28c3e9732e66c10aa3192729a224a2949294b596b2d73190303794729c3586b0020041b8372e65a89fe460fe59035b0d,0x25983513fa274587f2c92c61887ea084e0a58359605403f09f2700a83f964954099db2cdce129cd81732e61f654bf876cb233016a5e61ba541bc3764f4354a6,0x5bcab16f21a5d0b516a2d45a8b516b2e05b8b516a5d05b96e16ec5f4dc7916f28e5c83514c5189c3171002d45b0b742429ca308206e5acb50b7d37a70149eb,0x243cbd16c2da620b616c5acb58b616a2d85a8b616a2d8410799812e2674f90c8c34b5a8a5142dc5b0b59ce4905a8b516a2d4b7494]) (by decide +kernel))) (A (f6 n38d6_2 (Y n38h 1077 4096 [0x76f49015ff93356e3693ee25482bff090087f6721094ca612891521e9212954c16a2ebede9262a9988952dba4b2996a7fbeef846dd3296d152914bc69204961c,0x215856848953251212425fb5f16b6fb7a4f80ac2b7c3e04849f098aa5f3b70868087b7dbedd275db85615a442990890952874393fd4e861d0e4e745a46df6f0e,0x4fef0b5e2f015856f87c5dd3e3fdfe44552dd7c266297aa64215856f84cb6be9928434ca52e94d04bcbd1e94c942b4c75f099ab044d7abf0da6c506927940568,0xa4c29a8a56a9a6a45a9aa890951f45153e98984212a14d27fc7ef4506925ddba563b748a5341db892673b7dbedf6eda2b683b7a2a8abc34e28f6edd29d4cf56,0x1b396bc3a1a7d2e22a3a2239167b43a4b3dd9d3103e1f095ca6d2f87c22329acc3a1da52135d4dc7dfdd084aa53654db5b8dd4fba10952a6c2b7fa57374b141a,0xbbc23514d3a229e069d8b71f1ef4ee22526e06020959c8262752f84a3f7e62272a9cca5d30b674f5830fc6d93994d75b9586d84938d58494293859d784e0537d,0x1426f282cb8b917139150153f58724934b9f10e89253cd49169726a29254cf0e9f27d3e1126d4f95f1ee91ca13c148c530d4ed53b96e3e3de22d4eb53b161feef,0x7dbd93955b89656d40947d53d57234fc4c931d4eb7e4f64a1e336e044aa6491ea632876b375ee251f7a4f27de9e79724dbb43a78a98abce29248e5084ef52ed,0x312ea7bbfee24f65d0d3557b46e7372b49ea8f4c967a40a9e8b91b91fb39199391990de732f6f64b453a544753857234fb458e9eacfcfd31e98ef66d31d3e1,0x47cfe9fa834e0d3b3571999ab89cc8ef1328eea068f1e655113f14cd53b19fd0f9668d7130a7dac1d0d331bb4e86f8ce443d59a6ec89f097c4ca65a760c1d3d,0xd5e3a17d4095035341ac44bac1836df8a06a6e2dc6e7e6de249bc2802b6dd2c92a45af08078fa89512a2191917c32ae57136d4ee6a25444485389743743006,0x18ae2b2784f3809e70080478285be1e0a1893c8ad66b3b4370584b0895ea843612c237b6f73e9f4fa7d3e9f1fda84b56deeaeadbde3a5b1d425506534550550fd,0x2850f5449510544527915984f0db8ae2b]) (by decide +kernel)) (f6 n38d6_3 (Y n38h 1077 4096 [0x1af12a2a8aa2abf30e986a2aec0255ef6da6934edc03c18c87e287a8421db803b700e00ede1e1e0611495309c01349a5433b289bb02963b6f2cd66b3279e1c758,0x198f69ed3da98f69ed4c7b5b028f2f06d8130f60cc3bc1a628d2b19dedb12428c35e24986b0b55f670d2882842145d428b2a1aa8cb5e2424255e24255ef6b60,0x2203df6e370227f7d48d51e76052d5edb5225edb48cea42a94aa28ec0f6dbe1d4814c3db7947951d730eb4c7b53101c22978511508428e2851b543951f44b60,0x54a91f15f87828caa3e98430992ed184bb515ddabb576aed648ad4a560c2c27c9e0a56b71b8203deb082788f0f047845715a95315a922847be2022b100203df,0x2dd6a60a4297ab0b47f5fb471a486882a94cb6671521b190ca764297290f831869898c69897923a94315a95ac1864bb413dab8c5ff8610c22932a4e9848ae2b,0x521cfb53954c153754d90aa0221acd1ae27553b662c537560526249136a972a68a9b2dc7c02bde9dc4d2a5ca99aa6aad8d9c151441314c52245fa14c15821cae,0x284217c7fe0bea19c10e3dead9f378833caab868fc3c7a4348690d21a9d2a70a4360c14bd535521a4360a64a98aa76f183f98f746db5ddd8306193264603c78f,0x154760b95ccda3f75aa1c7a2caa8e8f1ea87543e47bac8f74f74f74a877ba7bac83d8162647cc7ca1d0a1e3e50f9e38a1c50ffc22c2a8cef8fc1be3f021668,0x1c2ad4f36bf87bba392ef7795f9dd3a279d06e0eea9fedc5541311e9afb5ba3b44d7cbf0da8b7f2ca0907fe246a96f7afaaaace6c08c318710439c6a952509519,0xcf84f7697e3376a969fd97e2ed7392eab8bc46cc48f90b01f11c8cd3f5add91ee52f6fe8fa8f1f0b1dd77c9ee19b3f53c08a06e8dc6773db2cdbf4b5ee27d,0xaa6b71d6b3f8ce7fb42a2c0f7a967cdc7b7f17b38d51557d2a7b70a9caa9ea9]) (by decide +kernel)))) (A (A (f6 n38d6_4 (G 2259 n38g (Y n38j 1077 4096 [0x55617ca84b8839fb1249142d13ed6e7caa0fa15458a6b76b76eff509327c33bed6e699f45010204f95450bdd3bd5410bc6665ff78e6a98aa6a5685266ecca4,0x36bebf4f12af2ad69054017a9207a2afce0bc8ed32d8dcaceab43cb6bc4a50777afab93382bbaabaf2f906be2094f270575554d1c495495564494f15415551,0x141333cc00b0125250b5042ae9c17fd6014a34110456250441104278abea0882743a0ac0a08822af2abaab7aac8afdaf5d89d04c4f89f139d4752b03d056a55e5,0xab53384e1384e1e4a3b93f4774774764138102b22f419b6225e840ac2b372b6aaf4b09a3ffb0a34932ecfab82ae2ab63265606815ada0932afb3844dce0e5d26,0x119b19b4e601e4e69cd39bd228d7a0c559f57150fefbf1802b8231532fd7d5cd05c820a4d5bd44e55b98f744dab2bebee5c336f4e802b63d0056b516956d559d,0x52054755611b002c1aa0f7f2630070dfb5f2451367d6015815f7ec68fe132fe5204fd7f3f2fe7e57f4b8089b4e63379c07e45b55e956855e544f55d956655a5,0x17a2c8127589bae29d5d460feb78bd5cf97996299a31cf18a557515f864ed8d261e571e7bf7327e291207bd36bacbae5ff4b7a73157558a76d7d9f9f2146518b7,0x788eae23a89e0f965fa5f8662788ea5d857a9207a3d3cd79190f6d32cbc49e0c8ea50adaeb2336c46ce0404137a477b3d75582a5985615c542e947e79c97a7,0x1a1198da4b5b5da5ad6d2843aecbfdfdbc0e6c0494943d0e6c028b1464f17690e61cd7710e61cc3993c5d9439873c4f965fb5ebb13aac7bbfeeff5d87d2f49779,0x15db5851])) (by decide +kernel)) (f6 n38d6_5 (G 2259 n38g (Y n38j 1077 4096 [0xb0234dd30f836b2a20b48abc1b4959d59452b9beabc19b394c82b32b26b478d9ca652b2ab24b478d9ec0178160359f1292efa9699e15ae66ebbcb112f42020,0xedeb89f77af73bb45fd57e33ca5f6457eadb6447c49f4fb7e396adfd3edcdbed5fc42fedfb1a4f9607c3ee0cd9add5a159560e39d41ff0769418f7ce72553c,0xcefe4bf5e9497e4bfa328c5ec68ca328c69349a4d2695196bd7a155e562da328c5b9f0b725faf42bb0af3aad4acbab7d1fab4ab2ca780bcac6794beec9d819,0x64ec16c57a8a4af7ad28cf13e5b2119ab7ab36b4b6da4bdee9a9456e566968069aa0f49f995cd50572f5aadaacca1bfa46abd29cce76ab62bd0bd15ada31661,0x18cd7655f1633226efe50f89f2db3a2d1ca8cf76a1edbe8f0ebf2e27cb2ce3164a88abe4e546789f2d65e440e1159794bf0b063276c85fc582be8f4797d5cb627,0x139c73984939cde73a338cce71ce559d5d0e82b03d058d57a16204497690bf7abf11b98cc0d01a60f40d01a03519b4b29a4d28cda4068f86bc55f56313e1af07,0x617e5e2e555372d2791fd57efc75e057f5a8e2d95fc72d28d5e23d16ae5747a39c738e71cf771ce338ce39c735f5475f457e5fbffeff5e958b98b988552e4712,0xf71c0d2fba41cd1f8becfee5f8e6405edbf39dfa9e2472beaccb6b1cd176f75f455c159d5ced5f37f36fc9fbeedf5c9d1e2acb33c8ba57c9c7c73f27a6a4f96,0x7bedc8])) (by decide +kernel))) (A (f6 n38d6_6 (G 2259 n38g (Y n38j 1077 4096 [0x55c959e5cf18bd72ce848fb9a8bc523d6027cc0fe8bcb0a2bc4a9fabf6afd2be0af22c02a403ce9e07f5ea5889ddc7327c0bde690dff75f96f0ae2afc247e0ee,0x5b18415d7581d6c6c6c60e4d0bb636308aac2ac72bd6d0e30da1b122d8c22aedac10b30ac2b8c264fd37c2dd7182e52b9ab3eb9eb180b02b29293121f77aa6c,0x1fed83d64612558958f57b1c646438c6255835dd808ef6cddb063fdb092bb8b04bc6a6dd7c63b27dd92ffbcf5c632d80f02926a3155df58292faf188ed6d9bb,0x16185865e630da2c56349359045c6861b5775617578d6165920fa9c2c171a185588347aba2b40bd081845a4416c1caa32ef089b5ff7bbfef77bbddff7fdaf2bbb,0x7e7f9cf83e320c40aef2c3eaf0b9057956952261e488a655dd5a35e840c3ae9a9457656896802dd5d55a15e840c38da103f732be73377cce66ef772941e9494,0xb122af4ad4aef49058858bb56a1620481a16eb4ee41885c8643e762556ff3a29ac3ad9719aeb2bccfcf15ea1bb164aea39062062a557855918ae56995a45645,0xaebdb69641a4d26934b6da4baed7edabfab5eaeb5d67c1f0b73e2cbc80ec4cb13bb6d2c8111d586e25be8fda4af4a4ae626403cc529010fe8147e7a2be28fdd6,0xd08376525f8664524d643473c1921b264a52490bc85c25b90a4c5882fe818a9cae9bd206fe922b142a89f0e62170bad97ca53bfe418a1c864175aeb62b575aeb,0xa8db213df1fb22e57ca2eeb24eab13e683606e24da3c13cf30efe1762d553a509e1588fd31fcd22dbd871848b6d2616dd4783545dc0149651b104f358ae437,0xb182ba6cdd8b939d749])) (by decide +kernel)) (f6 n38d6_7 (Y n38h 1077 4096 [0x2f315cdfaae04524f2c6acfd57e8fb6c293ce943ba87f5ec68e5399f59f2e98cdca761a35bb17aa53ae6b8cd00317b054f5960a94a71237520deb37db7dd8c0,0x30231aebac7eb1eac7cc0b302a960a8a8b1076e5198dc2651bfee7ac0ab62d963003f63f19ee00e43193c60b6ad94923294318aee648dd04c58056c162438d07,0x52995a4215f4a558d8d02d32aa34944322248755d911291215fd5cc8af6f64957642be4108d08d15564145e76f64050c6c9ceab95b1c1c3ff6d1349aca373c,0x2ff66e6e466a869766f51e6f3d076f5482119d4f8c74a950c69a3755dabaa1389c6464e4a850c69a37179dbea747d19e236f281690c84a11a11a381e7e9acd,0x2cacc50a88c23176523110ec80aa198c87e72e64d7bf9184195164b4bddbc02cf6f3f33803dbcb78c98dbcefe4677f233bfdbc23193db79dfcf0463fdb843e86,0x9be53b06b43b8ab95732f2abb572ae2308c55cabb01ef0d37cdf3780e6f2308c62648c1782f1975179dbc5e119dfc8c509dfc5e1467809e803b8abb4c522688c,0x16446c9193dbfb463aae276445bf19eb9ed9632060ec86b190378c66f707638141a]) (by decide +kernel))))) (A (A (A (f6 n38d6_8 (Y n38h 1077 4096 [0x16950dc7b1ed1d1fa5149e7c7343f5757575753282841a8d5eb9eddb5211f11c94e747306f36263631f62d881baa50dd5d4845374dfe23d136a63301bcf2a6337,0x2cae951515151620f94d26869771420944a661c1ea80189a31b29affdd9ffbb3ff76eefbbd01004b1e80ac36808f9d4c4d18d9454ad2b3c3b94ec6787eaea62,0x1e79082b18d451289a655576bb5fb84058d9716586a8c6b989a75750d1531b8430181c241fac6cb4a6ba995de09e7fb1c1c254d0a9349a8a5a8698d76d658592d,0xbb3b3b3b39dcee71433b12eeaeaeaea421bb6ee1d227d5dd59814d26991965f5d950cecedf9f9f9f6a25121141a2a4d32b2bb8b2f2c9aa6993165d535cf2d56a,0x54a66850a52940301cdf37cde0301b3428476674e001d2a94220acdafe6a56ae8884e271919394a52baba99216645ef3fc4fd9f67793dde745f598d6475989,0x181660552c160a8a9a342a2c42128019cd720510566b59a5686b81bba94cd8a122294a53372a5444fcd99d4294a577ddf503bfd77ddf209b3a94a5337aa56ae,0x179e83b7b382982902451b053de33db34744d1d0cf2d7ebf3f4d68cd1fde2eceeb3ab046bf1ae5d9d95af119d181a5fa05d596dfadfa4a9d75df59d567359d1,0x5cf3d9e73820bc341a9875e70af9967210bc0a3de7bce79ef104f79ef36919e947bcf795b56d5b56c0b678f68928b3b3d27084409828bf7829b48823cde6f3,0xd91b4a3647646d2ab49b6467876467879f4786d18b47b646d24a1c309ae4b24d1ca524dac8f3e9a353c39b64be4f9b37f9f72fe8357ae68a5fc14da21264da15,0x795b8abcada79d0696ca24f4a9d2744b553ac3d7f0ac292d169051d96914763b]) (by decide +kernel)) (f6 n38d6_9 (Y n38h 1077 4096 [0x43b3a14eb64b50b455154557d1545578b55fa2abc4abd34d9016a068aa2abebece385149bd9064e8fb4fae66bf146350ad78a26c3719cdd69d5a79a3113613aa,0x17e28c75b72646e2f7be5aa1a936f93deacda5db1739b8b917134c7fa6f30a6d4ed61d3af40d48a24575a8d4546604fb7a4eaab20ad44ad9ad46d2429c7f8ff,0x499041c75552fd6425aad4ebf5873faf1c1c4be5aa94472a83b3fafaf4bd4bebed2e8ed13632fc36dabb6a96935935873fafc312d3c92c2a3542cdd47fcd9a,0xb61ad84f61b60afcca61b5076b6eb5f210daf5b000a087485aaf843086892d27c358a9a6c86b57298292fd6795ab1a3edb8ada2d5aa69b402db28e6dc71f99,0x1e6f9b16abe842db2d78cc6a645a457f4a4234ad2899a95dbb65b5fdbb57b5fdb8eea36534a10c842daad76d2a48138ff0878543975d311a83b5b85b196c55911,0x3846d88a1e309ce7679b25267d064ed80a632d66d4a8bc4e91876446876c203f9b374a9322ad60ac4ad8e9ca9737cda62a7f4873f971f6ea9524216ad6bf6952,0x8f7e7515185f5f4c851365b8d8d82431aa32b5da3b6b85ad545460fd43a782d226ca61711a4a263ad6c9118ef08db21c23c236c947e11d4c23a8c53d469d5ad5,0x1c88d80a36ad96ad1c3e54a9465198d0c6f6ddb76d9132222c29d32516a7e9ae9d287e957755fafe94d8abf42d5ad91ac8c348d82a64a3b6b967e9ad9443f4a,0x14cb5b05]) (by decide +kernel))) (A (f6 n38d6_10 (Y n38h 1077 4096 [0x16c947f7d5194634f23d0f987d7bfbdaa5fcff366f01e013316c5490ed88a37b460fa32a54a31f8a31f8243bf088dc743d61add71d9a2831419a91b71edc73ba,0x16cd56e56d36be8aa2abd65af178afaf6cc6f08a8a71e3eeeaeeaa545a45a45a46c868ca31aa96cb5830229e5a32319194bd1e99a8f44b47efaa9503e54efaefa,0x5b5dd24d24aecfa494a95ffbff7fd3456d6591d6d559e99eabebebebd0fd8c66aeaeaebd9eaaeae9524216e96d469526318c6336fb75e35b4964655096cf5b39,0x5b813c46df5e7370af387f47d1bf0fc633037b9c77550f10f11e763228a4216f16e04987110d47d3516e168a38483a5499256da56ed6db63b3d26318ca549921,0xa21b0fcf7ccdf9fe6cc8a225d4ef53a021a11a56944c38349a50434505e82bdc21ac0af727373bdb76ddb7e6cd2b9b9942ee70b72bd86dc6b722248dc4ea9355,0x175a7223cc8dcb8377ade097b76addcfd1e217a67e4f7ed54f9f08a393783eeb8377a9b762b829823d36d1e8911919389c4e27191991b7423cc8db951edc88f,0xe83e6bc66fa5bd16f35491bc9d56180ae8f5716ac5d3cf4aa0b77b8c76ed70c4b58c74075a9c2f3cd4f353851b0c377ade0fd1bb96678d47bc4a3f3e2383d06,0x29bad264a5bfdc13041a9d17782269ce93a491a6eb35a29210b7ab7f235852edbe6f5341dbe56f87358f1f5b209a0edeee6b619ac7bcde79adbe91a5d9bd4d07,0x28e4777bbdaff7aa98e16a098b74b74ff7aa70a6659cfe8c341310799d115ffa23823b0670356d6dd517a57af3fc9f35bcecdbfcae0496bf9abd7736ff0cfcf,0x57f787b19e970e6e276675c3170d755668370b755aa4748e9c99474ff68e91d23ad391da769c8ed07a76a1a3a8750e9df18748e4ccfa8678473fdb84ba0dc29]) (by decide +kernel)) (f6 n38d6_11 (G 2259 n38g (Y n38j 1077 4096 [0x7c831e4f20c6be79061ea151e4e9ff4fdf05e9f8c41fe31af8e24ed1a757097cb933e03b45e45c214de5c3d707768e28ec66556da6c6d2ac2b4ba1d592dc45d8,0x620fc8e4ddf7c0ff03fc0c0f03d107145c4d70b413a9b45f545b455f7125a7970a41442fbee20b8a233acb9f09d7c713769af9b47103688c0b91ad18b833e418,0x686ef4cfaf63d5c695be5c9515d0c574315d0e863e862ba1c15a2ba1b25ae38d0d3371b5c657175c59ab298ae28aafe64737b44615c9d6e45c3555f55feaf10,0x17285ca5db7255c917235c9d835af0c8ec267c7f8fadfae4cf5f8cebf19d7e3319058f5f8c72244fb93a2be3ec98b8fb8cc66331899f1f71e456e3ab39ae4289f,0x7cb7465e9d933e1bc380364ff9f004a5f973962e6086753a9e53beba9000b962e5eedb23ffad3f29fb95adcab952e52b8fc1443bf8fdca9d9b33fcdf1af19a1,0x2e64d1feef8d9e0507402ae62c1aa1ba22ef5e55cbd3464d5cb95c05cc1ebf19d7e33afc6528099ba438cebf19ac72d5cb1051074b5f3a3af80e01172d759e4,0x3b7f44ce38e88bb3bd619ee1ea3b7a05739da733d28ee8c73d647fa3b7a39cbc3fdb8e3a42c3e8c9cb9b2b82b9baedef4cf75b879b9b9ab2928a3f3d1cd122e,0x175352ce6fca2673a92e6a703dd3d6896ff3e8e968be0e3b39973ffa3879d197475a85c9c081777c557b50595cdd1d6e65a22a64e65730639fba2ae908314e,0x57b9])) (by decide +kernel)))) (A (A (f6 n38d6_12 (Y n38h 1077 4096 [0x601a019d9176260181d20181d12901d26d3684f66c3b1dcdb3ea6d364a47065d797035d8180676166d3675b4033ab8eeb48b8eeb2829d61a40a984e74fd6a572,0x3e13c24163e13c2761d3ba774ee9df61f8401a05f661d327aed8bbdaee2faa837c92e1aef280d7cd76b5de10526ed4be0149a74aebeac1aebad03e4a019d8d,0x3647c91bbb6a035f85e09268c35f250842e12eee8ff1fe4c3fea338ff8c38c3409c7facf02c16bef70a3cd9cfe8c39882efafbaefaccbbf0ea1d3be30e9dc1,0x101a7d649dc66d9b84159b888cdb842ee2b36cda05bacc45ba26265f550842d62ef4f37cd937374b9b70751cdf36f0ab7263c23066fbdc3142f06cc4198881db9,0x3a73c0bdef04c2eb142a4eb5dcd7732580eefee03e03bc023f01cdf01cdcb27379b4da1419b664f36cfa4a49b4d9c25772701ddf99b4d8dc0603375fb57e94fa,0x1b9d73a185b9c775738827c09ee75ce4769c8e5094034e6fb4ed3b4ed43b9d927765dcdef1e3dbf9413bd1cf0ab04728faeeee49dd5a00ee4f7a39be1e7748e,0x16666443bbf28e2a391c3d1c8e471b9bb34cd4362cd421d9ae71d9ac43e21d1da72391da769da7221f4eef671f50d9a4723a80239be7835be6f91c8e6f8f078,0x32d3096bc8f2d464e80e8e47385af06cb52d29aa3c7a7623de05efbc34de6e6e03379be6f9be6f01bc023e6f666687f59912266888cce03b647239c291e3dd05,0x10180d9999999a20966666644cccce03b6edbb6edbb672c51297855d3147394a3d1c3dd259be6f9be6f666666666666ef4c9c78f37378a48a48a477f65a96a5a,0x14ee1e29f0385c1890d787885e25c681409f351a376ec81ade255ff3f7cb0d6bd3cb3cf3bc3a39028bf8bc32724a384921ea6c8f78466f9be6f9be6f9bc0603,0xbc83ac71e3de6823c6a982bbeb1e53747a7723fbfa8eff5df77ddf77cff4ff4f188f7fa66668805989ccd1119bf3fcd99ea7ba9dca91ee1a8f6666f49e0c1,0xcb89e41a7cfc52c9f36ddf7be9e154e3938ef2684f9ce31be4c970779357fcdef79f3fc1c1d09d26e86e87072e4f24a51f9b9f3fceac79de318cf68e02d9e45,0x18b87e9c7072b6b9278e3cf9f]) (by decide +kernel)) (f6 n38d6_13 (U 2048 46 [0x2a034556178f97b50560a4f885df684902f05d556178c97960560a4ed85d3b4ae81b1dadba493cab0600815155869088017ca056f2611822067f2801434068,0x90f9cbfc0a002054f8c0a41587df8a0ac14923f88213e11f9f7c1258483800815002054b8beec1a2573a3713dc83604be6802054620484e88040a80d12b804,0x2383501a0ac9493726e338431850f20b4398600bfdbd5085f10c0ac159e5f9c109528790f4a9bcf0040a81fc16fcd5561089512824621415929250483ce8c0,0x3e6028142127f2a07fc80342a004fc610bf10290a8011a70422405ea798282f4150021482f24a89bb1219a127f082b]) (by decide +kernel))) (A (f6 n38d6_14 (Y n38h 1077 4096 [0x140ce66f3aa498161761c1960c0e2cbc71cbb1a0d64b8fb74b34210b54bde2b359a11c02570095c025095c0257045c79b62e45c6505e5d5ad5ee98b9cdf371713,0x162c7ba22292af44861dc270fb14bdcc02b6f2cdbb8acdc1fbb79d1d17a166f3b01e7da81dccdc1e33ca739f3d7497b1588e21b1b11b1b11b11bf31b11a659672,0x17f1da699b3b02b6ad3e7bf46f93e6ebacda12556a7d35331a294e6035bd978f5ad11a3369e998cdee6025bd566dacd79f65ebbf5d25e8162e7b99b323cb67,0xbd1afa8bec2d26cb6b7f25b7d75e8b740e3ea1993a93af4896ff92de841e1f6df66cd6abb92b7c0669df49f93e9aa39b4262fa2ea4f9f5369f989df41f935e7,0x3a103e5861f38ce1f46361455b5b68f5d795be02dec675be0684e070381c05b4f56be7c87e030fa66f766cd6cbb9b3e2c74f47e44d3becb8d3b78b366915619,0x2ee8b4b2ecaa2d9f214f559a75886be6036033ed23f01b01bda9958f4dcd3d337c2f20fb7b3482ebeadade033e3aa4ca942b6b6b65bee33e847d57426845b5b,0xcf9b63634db1a6d4467c953d97ae56ef9be23edaf88f88fb88f7c49ef893fe33cf464614d6b85dd56985d99e07038b896ef9a2db8916c3e30f3e7c61f8b89add,0x2e20bd83e46f96bf77b57b5e8d793c9f7d60f2793ef33e7e377b081def1bbde377bc6ef6fddede5dede5dede4f94f7bc6c6ef69eebd7ab77ce88cfbad1187cf,0x843c7bccdf1ad53ef46bf0a13f1b8c603709f895567701f2eb9a7f231e3e99be57915ae95bbe7e46c3c8fc8df811fe473fc8e78b4f3d8306b95dd96995d9d,0xbd723e1eae737036a7e60fcabd4213060fc884c1e6c58d8dc40f5f88f48ebce2d783e9ba6f8b89aed7777f13f101e81ea7deb57a7421e3f18bdaf19f7ac5e99,0x1735aee3279a8d53f8b8b89ee56be5de5f5debb2643073077b35ec93079f7c62141b9f3d8306bd5de130730768a5d6544b5d357115ed1c9917277af504309dec1,0x1407463a03e4c89f2bdf3911ef560c10a0dcf9fdb63383edbb6edbb6c89db2266c993d73dc3ad3f7fff43ecd46ae2e2e27ba5afd77a7d77ae7025f31f5cf70f77,0x29f4be137f77f6f82be037f6c182141b9f3d1958645b095405df177b5da1bfbbfb023962231defdeeee61e3e7cf407c6c6]) (by decide +kernel)) (A (f6 n38d6_15 (Y n38h 1077 4096 [0x14fb5f1dec4602392b6b63d6d6d6d56d6f1d1998655b1177e5a4976156f80b6b7c0e07016f81f290cfc05bb247c37bbb9878f9f3f8b89b0d77d6c92c929276c4,0x23daa11e3de011eed2b49aec4adadb8923c7ba12c07cb5f1d1f921e9be9669b15c8dd0f4c07ca5833591b9bfb7f878c07c9610f91b91cd549723350d483d646e,0x5e5173a7e5579c7fb3ed3ec3fdbd9615614a14efdbb5f6f67d45b2177f5a5176356d6dc4d7d554e11e3d3f11efa4fc92f39bd771bd131c6f46761b51e3db25,0x14775f657cf7b8de96096ee51a146261b97d85e396e85b9d1e3de3178b5a5568d55717d15d9175c5cb544c5f5d74e56dcad1eb63dd2970455697d05cfd7015a11,0x16ca5e0920620644d78b2649f63ea004cc77d659a1f17847bf7dd7c8f9320fefdf6d7d55b85969e0dc96b87daea028df4978159a1e11ea74a9cafb48f7d65611,0x19fc64f1f63edf691e3ec78f6ef5830603c78fb1f793238a23d80f7e15f951bdf7968fb0b3333364c83b8eef47d75e15c83bf777371712141b9f3c819f4de2e2,0x590c8d2c40a3c78eecccc3bb30bd0bd0ef1ac778d63bee1c5e970f1ac770a5a551583d1de8efbe894ef473a3bea38625ac317473a3a03cb58607cfb1f6b87dcf,0x6a00410f1e428428fc08f214da353532d1a987b3330f666f06b95c7e5478f2142141dc7787a87a53b47a952a568ee3b8ee146b17a0f87f7ec3ec866433ee3c86,0x5fa9e75c5ce878f63db134a86e8e88e9ce9fad7eb504cc6aa1085c75fa1afb61ccd4341319e932098998114210b8cbf3a3914b5362a36098ddc554340b19c8f,0x2fe2a7f24c39930e639b292fe48e639c52d40ab86395d5d7185fcd67e63452626b826b8b86515fbdb8b88a5a814bb1c2eacb8bafe2b3fb1a0eddfb1e2e2474,0x18006296a383f98ed7f773b999de773266779dcccee61313302aff8b29aff6ae42ffac52d4705d8e97f65fd31fcfe9931fcfe98fe98a58967874adfd55dfd1,0x2c6ec69300ad3777a5cd01006a80e2501008f77ddb134c67fd7406807fa7406377de4efbc9df7df7914077de80eee0115e0057fc4cdef7d8197ff59517fe5725,0x7cde660e61a5f3434304ac15b0c8fba7fa896a50c6b47e8245a3f415234bb47e863c31ffec6a059ffb8155389c6834d068a9f98f15ae61bd8556061720605d,0x12af3580f7cc34a439bef0e4ad4aceb3b30d29014ad4a61b04cbe2660c60b559665660255cb61758c4616a4b5265560215ca61718c46183d86c6311886b61a9,0x6cecece0a7cb153e6f37998f9806573185e7ccfef33fbccfef33f9fde605308b70582a658603187557b86104b0550e8ac4c702c1532bb016f99fcb13799fc58,0x468cdf9a0d75afbadf9a2ec5edc33ab04ec3bab2defee0a5455845b85d56e19a581c58fd8076e2e21d9b88347cde65d667460999ffe67f2cb79bcde6]) (by decide +kernel)) (f6 n38d6_16 (Y n38h 1077 4096 [0x54b5978707f3f9c21820451fe9f46767660a17e69670ffcee36020083454c1ac18accac0cacb4c072b9cc30270440541cee0200931149069465960355cd617d,0x1055c335b03cc3d20ac11b8dcf78a7ba5196d80f7c1f834fdd9a981d61e505672e1c21821e1383f96267f009cf2d4cbac09b188c677674835a959c022fdaee049,0xc3fa9fbad05efbb719b582061f9da3f835a97bb717ed770fa82ae2e19b181f61f1b87e690f6b3bb052bf344d36e37068a999981b59718106e2e2e20d572260c9,0xbfa311862b63002009188c2e7b0c2c633b8c67718cee319de771883260c56e19cff88141570b418370dc66e608588041570b135c3720b5612473e796a65e6051,0x2d1a31831f18518f8fd246c46c46c7070b1c1ba54fcd1a2e9b0c4b1ba83efee0ab86e419adc1cd849e36e3719bd8224731ce2091ce0d972f5b9188c4c59c70,0x7dbd961d438611d84861119237efa4f6fa4fa486e61b5fa468153b4f29da391b0a2fd2432b153c54ed49084b468b5cc1cad4920efc00336d4643b60f95d360e9,0x17e7e57d55f154a61698476115793c9e4c1e4f2793c9e50e0bc9e4101e41002002e60c0173922a7ac2cae86b82aab2c2bae80bc9e4f28665e4f29b21e743c612d,0x15dc50bf30e129cc3cc3f06c3c1c39be0e1c94a253c1c343defbdaa638d8d0b0800fcafcc242f2793c8203c983ca1c568d1cc5c6c67515e50ce82e60c0173f77b,0x161c50bcc2cafd0a6c28bd70f2205c62c42c2fd090c3bbd70f6b06114b50d6316212d2c16211d8464b170c2e2e21d98756e2e21d12a2a7256179b886958301a,0x160e4cc30a39c3638c35144a3085c57ed7ed7ee139c118608c30487d576bbc121ad6269c5c43454e11c242a38ce11c242622eb885d43c260300ba86a71a181,0xa004010ccc33a80100432ac21e2a3b0f1a34878dfe1e37f878dfd0077df5fb8e5f141a2a610baf3ce790acb0e79cf21411cd80e6c0731ce20987f473b55a9cc1,0xcc98d0cde265e2f0ccd4644361e960c153543e61d987761d5ae573aea8c6b8d743830e29ae5fa68d1e91a1ae35d0dcc36a6ba1e43c72762056683c743d61a5,0x7ed7e3303120c4c2dd2de1b498897ed7e447b5f7888e6b0c34c46b12eb68ad16de223158a90a91859889597d543622188762195d06229bc5e165af15f7898f06,0x7ed7da8966255fb5586158ac44cb130d63f3f18306d36229fb5f6b2584f58c993230db586707f3f2245fcac562265ac449adc6e3753116fbe113fbfefb0db58,0x66343b5732aeae285e2e28748a071d7163a1eddb77c5c4da8c4f30e90e98eb2131330e2842174589e58c630998caf63264c6318ce0671627189d5bad89b6269,0x664c993264c6f9be6faefcc993264c99575757575756a96a82b168c58356bbaeebbb312cc2aa23162c563156c552bbaef575718ed5f61eae64c6faefb7cdf4c,0x173f61eaed8f160d5c62a5f3fb8bb5ce4ba2bdab8c06aeac9739ead775dd775dd9c946b62cd8ad5775dd775dd775deaeaeaeae321ababababababababababab,0x1e7a8dc6e371b5096d8ecf8c5c27f67f6df8d5d5c5b356dedbddcae572b95cae4a1292e73c5badf6d5b6b3168aa7317292e73d5d5d59fda83a4b9cf164d592e,0xde19f58cc632d6fd63296d86f27ecc727ca3e51d9918c9728f947bff7fc9aff8e4f7fd9b3a61affdffabab54f50fd8c363118c25bdb7b67862fd66362f9e7a,0x319a8d4f78b06a7]) (by decide +kernel)))))))
  have e6:1088 = n38d6.length:=by decide +kernel
  have f7:=S n38cfg (nx:=n38x6) q6 e6 rfl
  have q7:L n38T 7 n38d7:=(A (A (f7 n38d7_0 (Y n38h 1077 4096 [0xae705d75ce086e93b2776b59643850edc7ac7a43950f5b5a1f2ae96da359a22d3c9d93b9e9aeba7658b3cf3cb5886ca1e2b21aa4ed0e943f67f5ab46cb92f40,0x2b52a40a5814880829115050d0d0d0d220a343434343434343488c8d0d52382c704424e08889c014704434e034343434bb5d72a5d75c14baeb82868686971a1a,0x71cb3c763914dc722739032063913d45171c8a496b2c5b54f8e4808a6b1137901135c80c4c590365b2450677465677454764029c6b7cf1f1f1f1f1a7c69d2aa4,0x2a47d4501345011592808b09405232808ae94026c9b26c9b62626226c9b26d18126c9b2804d936501a1020c909020408102040810ea9c810ea9c810204166b3,0x30ba1742e85c8b8eca77d96ca77d96ca772e775a77dccfb2c74ee8bae398a1742e624f73b97b5fb832bf5fafd7ebf4d7e9f526935d5d4a469a52344e548d165,0xe3990e8a4e3b65c19d15d1fb1fb621fb621fb1fb46371c3f73beca77d96393c7c76cb65b21fb1fb4780c8204180c4c18983019b20667bcf689ea2da8acc2e,0x24dcee9ed893db127b6245853da7b4f69ed3da3133beca7785d3becb65b29c3ec93da7b9ff3106acef309cc27309c14331313131b2989dd69dcb9dd1319dd179,0x2c490189203122ca9012024046471c90277d94efb245b517dcf9ef07ac1e3ee9fba7ee9c153efefefef3bacb4ef3b965cee02009b2509d155c74ef8e451517d,0xe3c46271e1378f09bc798ec763c46371d8f1a1797c2825e5e5e5e5e4d979797979797979797d418bcbea0c5acb16dc6e63ba8c8a6e4045371d8ec71368b4a40,0x177e429fd75d753d50d7d3eca7d3b1316cb90c7d3f7a7143e260c3889b26c9b26c9b26c9b26d18526f1d8ec730c763b1d8ec723238ec73131317163c618f1171,0xbd0a842db6bfc770cfdde7c849093d35d74f90c30cbc7ac4ac4343143591a146656ebaeba4677aebae91a54836c975d20cba41b65b2d96c91c779e894216096,0x43ea7aa1bd67c75d676262bc3b1e7ac591c534334346c4d0e4248446d6424849088e49a1c8446f5659646e51c179e0c30c30c37830cd0c30e424840c379b11e,0x7be16597b7b6597b790c17852d852c8f2a3daa78968f8e3b1c1f41f48e687d07d63af0ef0d75ef0d7bc3c75e1ba4ee93b91d77a05085b6d5a4ff59fbbcf0fa,0x52154886d6912a3f340c8fea4125acad196da78a12d5a880f18d9729e812c725b13b475508ef9df3be77cef88f4a3ba847650847850df0b2cb4e053612fbe77c,0x1a06a06b5acd664f09e5ad21d2d20d4844b2f89129923ea646540d0e8724033e4f267c918ad1a42a15ad2190b8d67c7c6b348178172de048b4b0896c15ad1d5,0x1b5dad23d0740e81d03a0756b4915249490525d495524d4964b2d05d2e2c1d03a2cbdbdb2cbdb36ee58414e8b4e8b37edfa4a2930b7f9449a6d76b48a5676ba06,0x14a151f94a45349a49d527149b528d4a078070049e52895695a32323256938da6428fabb90dd62e7b88220ac69a63204135959493ebb3282ec94ae528e7cf32,0x1128709170e8743a1c9b29919411c3a7d3eafa5929afa1d0e4d35f2562984c3931a3a6be47652c949b7fcbe872f8b5931a5d33f6b8581e283471aea423a923d,0xac972f035f57d020f49121c2d2aa2a82d0b550fcfd2b5af6b96bd30d3f6078a268464c686aa912414b17fdfeff259b0e5f4397cf85f4397dfeff7fbfc2424be,0x11685a1692b9a2b6e988a57b4543935f26954c391dda484bf76e8a4924a5d28febe12f17c7fbfc93aa4e3feff7fbfdfeff7f930112124ab4492ed124b56a916,0x5f1feff7fbfdfeff7fbfdfe4c17fdfea42425b712127c0925c225feff7fbfc968d28725ebb7873e21c96ebe3fdfeff7f84a1c9608957d2fddb843dba5b210c5a,0x4c8ca7d0e9013e9244cc50e56f54e0e17f9ed7ebfcf766dcfac9f58447b36d1e14cc5279c244ab5329dbdb9f16b2212bfb1ea23ba1888eaf4922d27c25f3b7,0xededededededb6db7b7b681ac0ec7485b2ce62c2d9b66d9b66da6916596730569a45bf36ff124d4cb7093093091335cf79ef6f6e7db7b73e2e7d3e9f4f9369,0x50267b32165989daa0fc4af76ce8d3e90094eafb6f6e7d3e5966db6dedbc7447956c744945648153456d9b649f5b66d9b66d9b64d256592b94ad52b14d0533d,0x52554d352094d5781f034a0781f03e07c0f81a6b2be4232cb2fbfdfe5f3da7b4994a6a2be5f53a41039377a1dae7af79bb51da8e6f5471a5f5522fa291442320,0x143e4244341963c0e90597c592196889d2a5b2952afa5a75ad6b2ce62c2dafe9d62e7d3e876dcf9dc179e5974ec7b88d0e823875520e2430baf9cc185a4990826,0xe7174ec1c2ebb65a10ad1925132013155f25da9a8edcfb6c1c888cc58f43a1c9c4c367873cc2baeb2e9b6f85c562e7d3e4e1521d08ce9d4a5c3b73e7915e796,0xeda65a9b8dad385e140ad680a29c58415ad608e4b1c9649249659245a1084896d6ad1925225f13ad4c757c978a6ab3fa22befc542f2842b464946c11ffa1cbe,0x53994212fd42592846deda66289f4c6410c1638b0e2cb2cb210b160e92294886d76bb5d2ea5c942d2ea5d4ba9752ea5d6ba5c97ca5d2962a6f29a6dad389db,0x4040113199f43a7d3e9f6dededcfb092c26dc80901b73e424403936d43d5dfd0f87e60049898012cb36e7d617df12654242a85690df1be37c437c6f8df1be37c,0x14de523987411c11c38c8ca08cca08d3a15f43bfd0eff091c48f3e9f311919c4dd538726be4d053b99f6d965cf92594dc52359f4809013e32329006520139d,0x2dc5a105daed6912d0317c2f894c991917c322f85f13b1b597c6e3713254c861d0e4d74400809f4f801913fa6fa105eedcf7f76e268befc2fbefa77b0e2d25d,0x14eb6d66464c18260a980a59a9d0a6b2ad2b576aed266a9cedad3a9a64e6547c4ad4fcfab41056bb5bf7b6b4e9422f4467198631797b06e6e4d2724303913c1,0x14c4530d4c253b94ed56db9f4f92a14ce5658b0160ac2d0b6d63f3f3f3f2f0b2cb42d2b5e166db6db6e247a5399e25695a5695a4e5539156ad76b616bb5dad3b1,0x1dbdbdbf0f0f0f0f0f0dbdbdb7b6f6d409dbdbdb8ad650062bf0f0f0f0d816593fd5b60dbdbdb7b6f6cb023dab1604985648b53bdfcfc4a57f3f3f3f3f13c1596,0x565d34d6e43db57afcfc7850d3cd4f462b5035115a7bbe1e1e1e1e1e1e1e1e1e1e0a0af87827d29f2ec084fd7608af60501760f0f0f0f07b6f6fc36f6e2bdbdb,0xad15a7aaa08f878787827c3e1e1e1e1e0a0ca7e2b2db02cb2db027da9fcbcf6dedededededbdb715edf8786dbdf877947513ea6732096780429fe1e13d35d7,0x1f7e2a18542141d58be8be94212fa2fa50957cbe5d75f2ebe923c91ebe9751814e6d9cc8259e050a797d17d4f5431a1a5f88cc4c4beb1e7ac46da14094f662b,0x1b5cfb59650d544122422450f544de310a3e63dd18cb6d13b689dde7cfb9f73d35d75974d35acb1679e796b10842852a18cfb514543951254456638550111d,0x431175c310310313e0ff072d0b16de9de090f04853e7c624624fc622279b9b86257a7883441be0e7396d17a7cf4f53908b5dad429b5cfb9f6a16cfb9f73ed455,0x2843c211e108210427f021080100108f16858b2c479f3fe030fa87d4388442a7cf2004027c80227a69a175d7426b6842678e287143ff153945d422312311461,0xd805d7b01602c028f282d0b163865df33239d6742a7cf0a40a49f0a444f3737b01b59cd27349f48e73ac79eb146947f1fc7f082004008028dbfc10044c5471,0xf5537577777575320ac5ef5771021d4c6c88b1f510cacaea766515dbab2a9a9ba91d55206be0fa4a52a568c25ad56ebff8d6e91b2e6394d23e91d0148149a47,0xb542d2cd24552a703f038ef81e9543f3fa55ed76d7d23f6e259c5a48ece15853630ac2abe89a15a83b4d75d33f6ba5bfd48eaeaeaeaea5215081f0fabe2932a3,0x394992ca4263780a5b04c810134c86266132047858b3a91b249ad37e2709ad7ee08d8f2068eed2452a48c236119489a58552c2888cd8107a55fafd2448a952,0x17b36e8c006406363d853037734a0769db979e2d35ec789904c4ca40a104462232922d86c1336308cd852350d86c1039353a26efef262674f5cf926ef3737ca4,0xa92b8525194854a325194a1c2afb3e14d86c6159c2c48cb2cb7b75e192f88f88f88cb4d36c6149999996599bcaabae584f6afcf4f49aedbe18d5295e3979e2c2,0x2a4eaffc4bf8f1f0fb8b8b894a15225491af95f17f529547c54dc4fbcd7ce29f9f9faf95f02097f5fdfc15ff8822f2fe2c680d71b88bdb9bb8b243239389bb0a,0x2b2c843d253d2549525161a4adc3dc3929e51d44ee59c7df8778209087b85e1d4053e7ee1ee1cfee1a27a69a175d7426b6a4a849dbb6edea9dc48f4f17157c,0x2d0ce371b33590a58a1110e21a98ad8886bb61b0d852f50a3029dfb38fabe97090f10853e7c438873f10d13cdcddb16538f63dae73ac79eb1642370f70d4ad,0x16c36175d753256594b553457886a5cc43886a6ca982a6695152993953a69f11d7d2fd6a2cc0d3d6d1a443886fd10d4d5]) (by decide +kernel)) (f7 n38d7_1 (Y n38h 1077 4096 [0xa4a19559084217f5fd7f45aeb5d6b94e95fed729c2b2ca72a10a34731f8538517f1f71887cd7f1a3351a90854f9f6bad74fdae44f4d342ebae84ecb10f3cf22c,0x54fdc6efdc378dea90d03a9eaa9cd03aa625bd50953e554554d552d2dff2f92ff5b97b97faff5febfd7fcf5badd642cbfa9baa76ed1c53826142dcddfaca039,0x155a54f95c41b3de86b60b9fd0fc6a7ac03f1aeab0aacbdeb5c8d9735f2447d5519ee5497bbb9521ee44d552954077faa22a86eff5415515ee547553d4355541,0xab236b5b578d6ed1b2e7a4ed57d6ba6ba6ba606d747075d73839c1ce0fa73d39e9cf4e65acb16f12a10abc87a77a7b5d35d4f744f74eee9e50e862dd39ba7643,0xa2e56f55b945cad8ab83dcae4add6ebfd6eb72f72ffea43758f1ea7cfb836820c6c6432b295b5766525d95d5ca7ce7cf5bcf5badd6eac296ac6a9fbd01589,0x2883e22a0ec88d501223a95088cfcfd5edaf6bd6bd6053f2ece9a700fc6aa096b91dd44e01d74cfdaf13c3f2476cf00e8fcab8bdcae6f77723b913957455ad,0x2b06ac23c6b42ad3a12d7a0285b67ab87d08a6da5755d5b955d1fd57d512c028912112b5b1478a3a257a55f144afea202b86aa955c6895f9a4870b51b498a7,0x2b148db83816a5082d6b802e3e3ac3e04395be91c35884e15053838589d7ebfb06dc16056461ac1b2c42ad89a195e95877838025b05359c58f6c1bd0f1865c4,0xa1d2e4cab13389fc714b20f41531e82a13d0e8743a00c2ac2e48830e71b39d62d1b70702c9ab5084b62f1ade25b8aa4ebb163cf2adae3ebdad2c4a686d6913d,0x2b2aa242b2885587306e05feb757878f80be5fe054d5cfd01b3c36480563dfe1645fe3f85907f856d7a1d0fe114159255ed06163958d4181b0d86c36e80d9c95,0xaa954aa552a954aaefe3e35c478e28fc7c7c6b0ec316618677ace3c7c64c876ba524c593f780d06f9277150d770dcdddca6cfc7c7e488102c6b3219998ba0a0,0x1e38671f1c316594365665561406b3ef7bb8a88bb8ee3b8ee71f1f1f1f1f1ac7377e62ad30cecc5d15655bbea40a412b36acbbdeb3cf7f7f7acfa8efef56f55b9,0x13c9c29cbf1b9230d0f7f7f7ad03dfdeaa552a954aa552abbd54aae3e3e3e35c678f8f8f8f8f8f8f8f8d54aa552a962d862cd30cefef862cebdf0c552a954aae3,0x12de75fa313bc5b740dc1460e86a520d0968d6b105c5ad56ebfd659e35bd50f12d5d2a7aec772561a5517568de3e0e03b45076b5e79579b1edc9f8d7fadf8d539,0x1763acac6aa82ae9c9986c77275feb78a3f1980fc3a858386b53d15a642e042ff5bab83586b04f1abe2b30f00d8bf389f383f617d6914e9d6cd096d559778d709,0x2bfbaea640e1b952c56955aa56dd5feb7e3e3e3784575d59d2d67e689aeba6670daf07005c0b34f00fef06bcf2b325accb9e963c12d1a4220b885b657fadd665,0x35865f4515715e0e3e3e0e3e01b701a18be36ac3ac31b7021eaf60ce27f1bf680faa2a1f0ff84f3131658362fd890aad221232885feb7571568d615e357d566d,0x8480b28b3577568d68f28b0cf1f1ad13c6b06acd66b54f0706516c978557f2cb5a32299519a6a6e5b0e0e2c7b7286f6e4ba4a79a9eaf0707017d6e1082e0ac3,0xf028d28e0e0e0572460c8a4ae3aafe83c59d5671079c036e01b053061830c186dc087cbe02de385a87b06dc16303b1151dec4ec406032c1b705890aa74f94,0x1a145496852850e47259165c97175150a50912a0286ee8363a0d8e8a6ae4284219d2cfa8675c1c0b10a2786d6ead38437931d521263931d6415d3521d5b251b1,0x2b24c6e1c18daeaa66102e29ba842da2914acd22159ad9aae69377584566b35b75601c5cb40acf38bb83800900916255b84d45ad6a82cb2d6b15b64b6140bbf,0x1e871d1e752d51015c057055bf566b3eb59f5f5ae43d6aec80a2ba2028029d6b14ae2bd6b8ec0cabaead296b2c5f94fd6f48b90b47e92354a648da349233333,0x2ba697d5d573b9cbe8a8aeaab02d5ae8aba0d5a24ab9c97cbe5fe056a5ceaf2ac630d2a1fb0d8ab225f2f97d74d73aa8ae754b5cee773b9ead5658686afa036,0xaeca20d76d5da441bc36786c5f2f8d86c366c36c31b3c5acb16f9861e933adcb11e9f3ed86aa4b61cf9ed869aeba7430365c473b9cbec86918ae925f5d44be5f,0x8119df023e35d7e3e3e3e3e33bebc296b2c5be6647d6ceb71c32f3e7c08d54d0239f3c08dd1201cf27943b1e7ac48d57712faeea5f42ec2d86d865f4555779,0x3ddd5ddd5d5d4bcaaf1abc8d2da96cd0684bd776daee62d7a91d4e6ea2043a98d91563ea219595d4ecca6bb75654fcbd4bd4fa472bc09df5e24efa177d023023,0xb76744d28b49b4a935328a54a88e954723391aa1f9fd2af6bf6be91faebd2a4dc8b3934974906749d31f9d274097b16815a0d4d75d33f6be572db8d5d23deaee,0x38fc0838f9326810134c87166132049350b3af42df96bd6b7a2df0afdc15b1e78b71e5e4916924934a922454912f1a5472a3a2f23791a94e94a7482363e89799,0xd8f23325ce8dfbb52f3c5a6bd8f24aa4ddfde4ddfdfdebc8c11a08ddf8fe3e4d8f951f1f2c3961d7a15e971fc7f9b3f7b9e24c8267c326370230118dd34f1f,0x57b3e38b7a762017f47fa3a69e3fd69999996599a83a5a4bb2f4d02a3bbeabae5bbda84d7b070e4a7b25a4b32f4d014cebcee3ebd2b7eef8bcf16ef4a262045,0x1b7a6fdedb5fe3e967683bca842b32d88f4fb7ab7a9e9aeba7430df824fd9f663fb21ce8bd48414e8748bca9d21d275ce9bd9e74c7faf1f3a43a46fdbfc7e74,0xb7db7dedab49cfb3b41de142159d723af3e7c005544009f3c00744c7f4a74ad2beb943b1e7ac1fd65f06deade87f5965f157c979bf6fdbf79bf1fdbf6fdbfb7a,0x2df6df7d6bf0840eb63ce9a7f47818545983355a5723aed1f80055540068d000338dc6ccfad6eb5f657cd00000003ac00c7c005f1febc7f1fc7dbedbefad7d5,0x16025801606728c0eeda276ae9a0f98d1d605bf1889f3f2e95599753e7cba4d75d3b2c6015e79e6086cc7f1f5d7ddebeb5fafad6eb5f9570017d100000003ac00,0x58c1eea831e53b3b6554a83b68648541d909e6f3ea24cb944217ed9752e97fd60357f5169cbe5b3aea640e1cd4995811ca2d9442fd32ea5d6517f959660557f1,0xb1b08babbb7b1b073dbc763b1d8eea54a83b1d8edab11d8ef8a71d8ef8a7a842a5449b583d6320c64081063204086ae20c640876f63edfd4c6c7ab19b90ee63,0x729705c3e9f45c1b515c27d709f424ea938b0ba8613578dd5cc2ceae56b7572357306bdbd855edec18f6f476fd5ddbd849edec20a20ac6c9cb0a2c66e4086ae,0x2edd4ecc7cbb2dacaee766327b883b31900fbb1c1c1c26b6fd72935cf5b53ce3a986dea61a48106320c6436a7da9d50c8315ac6863ee636317b9a3463ca7676,0x2ed94edc8794c48bb21dbb9d98cdee2041d9d9919637620f476ec7609d38b3944e89d4f93a9f49e588156c587d456588560c6de30f2c3adbcca76caca76caca,0x241889efec4ef7f61e5875efec52a3bfa44efec4af7f2043bf9021dff2592c9648dcdcdf2592c93a8b92c91b903737f4364b25e86eaea60d5889cacaca76caca,0x120c6c64329c0d94ed94ed94ec43c0c432b2b28a0503b4ee89da9f3b53f947690940a18995e452231429115bd56e522315284884081020c9e902042a102040810,0xf73212ae4f765321a2bac8eb092c4ab19076203e38f8eed94ed95dc106eecacacaca76ba5d1813ec09f6030181dcc060653b233aedd4ec87662c7b957d76ee,0x395b86e0a351cf329ea3dc1f296347358fa98d0c6c6af7321a4250c831b190eea9cfb881020ed94ed95c93f24ff3fcf4f53f4f53f4f5dcec8dabb753b21d98d1,0x502f1db29d8e1db2b2b2a133e5653b54e04cf5383e1f0ffce7cb7e765757575207dd465d5d4c6cf57731dbddd5d4c26b132c643a883263d4c64250d28676ca76,0x1ee63ee20c7518ea31902041db29db28e7504e73aa150fc37cc5d93dd4f85d9d98e9ea764a25195539761ee76ee570508b0b25ac30bb31907620ec4102f18a5,0x7a942d47525228ee4290b7477777722cac9ab0ca86320c6410410ab98a942ae76ca76ca61f50857c90a0d86c6f1bc6f0d8dec6a10b1f5251a82073977d]) (by decide +kernel))) (A (f7 n38d7_2 (G 2259 n38g (Y n38j 1077 4096 [0x17c56ca6ea26ea26ea2631b4ddf391bcc6371631b1f8f8d8dd5f07cf8fce57e31bbd9ecc2ab13bc7ace3161616e316e3fc585b8cb9a82e6a124922e6f9a97316,0xf18b718b00fc07fe6c84ae142e1410c86b85c2e3cd70377a1ecac98e152159015f37cecbcd79563f6cb252bbcef3caf2bc5a1bcafc62dc62d4250837a12ca84,0x6571c6ec36bd9ecc80b0ba3b07a25c62dc62cc408f0b1e16525ac65be83e6380e86e8ec72a50ac6cdb5d2dbcfcfcd5cdf395e5761a5ecf663f58596287cd90d,0x59358b4c46d0965425b508f6a11885a1192da122d508c8ed09094cde6398e6398e906d3798e12d98ec3d31d8787055b42ed87b61d7e9f31fcd5c51d8711e57,0x476545e61d9651de61de66584779995d7cf0ef9e65647fd4fa7d3e9ed0683429f4f1bbd0dd4b94416cac992564a6d9ecf6b65f462d5945ab68b4f68b4ae8c5a,0x1cdf2e968ba5a87c4b43d2d32e296997d4b59be9699754b4361b7370da05d98e6398e6384c6634b531a5a1d4311d9694a647f31ae1e041fcfcfcd16965b5955,0x476647cd0ecd08fe6998d1e68cc48ecc289333ba931f526ccc8ff8a4b5ad6b58cb7d179bb9bb9b9c9c99792f0f8690f85f37cbe6fc3e66f8fcdf576737d981,0xb0e1020dbd834c2de9555eaba515760884b85b56ab6c41b074c2041887aabec3a10f7655bacc3ff0ff42008fe870e875b55ab61ed875fb55263aa4d5dd1d995,0x2941f81f894f36c2a1e1ebaa0d8302ec0bb912c19e1617541b3cad08ba61d896a85dc8554956b3a2af4b39ac18d57aaf55eabd5767560d852cc29660f6c1a91,0x557160de948dc8dc94c20d841cbff068dc8dcc043c5dcd94c4c4c83fd020d852d5060d43f03f19d983a59852cc20d8328106cf6b3d2c18353a3b060dec1a656f,0x2e9320d81151ad381c8a0df75d843cf32bf76e106fb44b52ec60eaa5528360e74aa17eef72e9d2c167d583946e46e67e582252896b060cf8bdb074ebf957836f,0x198ececf2f258f258967979258aded16f6763198c466f633b425c797633198ddfb183ac120d83b3aa85f4eaf4a68a5bdd76326c499d3e568255e9455e0dd30,0x399bf92debddce8bcbb04097696481ccc2cc4c3443e4b0ebc9d2c3af258f258f9963c9626262626161f0f27c1da59611e5e4f16ad7cfff971b8c964abd2983d,0xbdc1b602f6c20dc9ecbcb259ef7bf7a59ad10abda1d6f68b5bda29ce2f6a2f6a5cebda973abf515fa8dfa8dfa8ded12ea558bd567d2f3f52bdc5a8af50a15fab,0x16f036c20d841b7b54a5e06d6415dbf5ff6f2f99f1771725a2f696ad4184126e26e68d437cbed3dc6fcc4c3dbaccea0d56b4e2f6df9c26e26e579373da53083,0x3f3ec20d841b794fedf074b7cffcfa21b046e4ff5267f58302eded52b0834b75a5d7b46b5a957b74ebf0b4e97996f57e5bcbeafb08a06c0da501b4a03606dad1,0x2949bed5ccfba7dcc20d841d420957b69d78c0453a767b76e13dba0df4b85a6d608dcb07b603b069a5bdaa957f5be0e2806127e7fe7d2be7d2be7fe7dad56f,0x14a2ae9439572ae55cab9576af5841b0aaec20e964ae832ae55d1118394a0d00d1aa3498c20deea03c6fbd81c07541a797b6f6a25bd37d37d84d4df4df4a4df,0xe66af1c2d2505a4a0b494385a0b4169ad96f0b4c20d841b39a3a22b086ac6d18ccf33b2304fa53ed60c1a857b609768f06ebfaecadec1bd5f11d5ec0aba5157,0x297ab025cac0d3aaf6aded4ab7fbd2bde94c28fbfded60b0836106f64dcf6e4e4e4b0b06e1781b4dcf7fbfdfef3d65dcd93d6f6a1a8ef69788edeebf1c56c76f,0x4dff23319be0e6401d83069f581817c56f60def3694f3694c2abcdbcdb58ac03f1841d2cc20fdf20de6de6da3960c0b9a0c818230832eed1bee961d4c304c3a,0x1f21fe5ff8b0df6ff8e8708ed40a5f2c0974b034f2f6c9e7b6fccd6016f95b4a95b4a616656e56e56dadd6f95b6106c20e7bf3df6f6aa5a3d2ed4a971ec61ec6,0x1d735cd717dde4cfaafb87039ee37ded2fd601dec75fc5bc76f57d7e61fe6578f309530953094c2e8f31313131313130d64b0836106ce8be03be10148ed208f,0x5817f5f987f99efe660f999899898989898989898989898986b3662619dd7c077c1edf0607c3e67c1a6d7c26262626202d6915a497bf260f23fcf26974ff35c,0xb7e6799b5b399a56719d9ab1ac5ab19d5ab1abdab15f562beaccceac6b55beac68d51195e8555ac15ee2b9d5eaf57abd5eaf6fccdad1ccc4b9799f912e4bf40e,0x9f74b52d4b1f7074b52c7d9f67d9f65dc87b971262641d2c95066cdc8d99f67d9f67dd2d4b2912982a602d66b592d5cabd5eaf57abd5eaf57b56aaf6fccdadd,0x30888d635b24cf33b237e3c6547a6d92b2176415c6b99d9074c653156c3476c1579d366d849b35824d98e6ccfb3ecfb3ed8613ecfb3ecfb3ecfb3ecfb6c44fb,0x3d32ee43dcb88576fccd29bd91bf33e9f4fa7d3ee6e5dcc750e476cb53211f331dbc76fccd9551fa7d3e9f4fa7d31fa7d3e9b672dfd36c77b98fdcdb191d11d,0xb78adf289f4b542ee40aa1d3254c75b351db29ccf33ccfa6dfd3e9f4fa6c32f4fa7d3e9f4fa7d3e9b7f4fa6d90f736cc7b9b62bdcc7ee6dfdcdbfb9f4fa7d3,0x58c864310da2b69386649b61ec647644b8e5dd7d1f2d27e24619929603b13066761550bbaf23809a746f486d35b5d199ce5542fddee9435a73103606621b41,0x1f2da5875e4b0330ccecce2dd75f22fffc94e16d148870161123a5ba5b986996e96e96e6d948e96eda631188c4619866239b4d40042dbae2c6eec6d591c29e,0x1b9d7b517b530cd4f777bb88e6d75c6f51d815e7e757b0c50a30cd591c473f9a472f771b2f2ec1025d904005fe5b455835b49c3198d64264264261b5909909b59,0x5c928bc4f7289ef53d4dcdc9b9b322f52c1758f2f2f2f2a8fca53de5ae11cdb6918bb198c3e0778dfb1a2fffa6d670cc330c6d548e239b65fa2388e6d872592,0x1a8ea3581fe43fcbff3cb5cd73c9ec7e9fa844f1f13d61589e3c4f7a9ea61c5ea7a9ea7a9b817a9edb98f6e6db8b731db9c4f6e6dbeb737a9ea58762fef72e258,0x250db22d8dedb74b76c04022cadb73f72b88ee1dce2fe036089f800e6d8e3deea03bd8ebfec4f1e27ac323b32a3bd4f53d43e9f7a9ea6e15b796e63b736dd47,0x9402709fa704ee80edf4e3b8770ee1dc22d8d822280736c8948d4ca5bb96eb561dbd6dd8deb61e5875ab55aad56ab55aacddeec6c3863b1fbfec116d9402722,0xa8f2decdf01b0e50aa2ea8635e86f5b76b7aead56ab55aad56ab378356ab6c6c6c6c3873b1b1b1b1b1b1b156ab55aac4450db22281436ca156ab55aac4450d8,0x7636361dee64aa2ea881ee99fd8b10e1c13f68c3e9cdb80ad8aec339add8f5870b7084009fb4c103f7fd8cef91ff920375bb0e14e4fac43cfb87fb573eff33f,0x11c700e1ec5c9b5b9ab15f03c384cc427ed1881b7c6dc7619d16ee7ad35f1ae64395bed4cb70e58962407025bb5eb21b8a734550f5440fe2bba97adee84fda09f,0x5b75d8d86f37638ff1f9ad2f8c9735f1a6be339ab7311c6e33c6ab5f1bc8f7fe3287adf6ac4287fb2b3991cded0e6ce6dc0dc38e6d16d70d5b19d8d86f276366,0x170f59d519cde0b77a3382784f5d8263812ed8e05872efe813f5a08272ec27a85013f578761cfe8e1c0bbea025ed428c1266247fb002df6b333995be6d2df1c01,0x227c4f89f13ee1ebbd9e59b3cb367b99acf2ecf219e3d9e2203bf5d9f038ebd26fbb7dd4863f67a66ae0084f09edfeb7f213f0e70270ec39c0d70170ecc9171,0x72b6dd05cae2d0f687b8b6aeabaa04dbab6dd5cdedca32ba53f7125b1d7115c41d9950e3dc0efe3fd851014c14425c217095c1de3fc7d62970d597113ec4289f,0xac5ae26b113e1ef0f38a3755d4e32ef5d4e7fdd44450db222804e50db22ba89402272a76c7db])) (by decide +kernel)) (A (f7 n38d7_3 (G 2259 n38g (Y n38j 1077 4096 [0x756c2308feab080bbdce08140aabc0b512409676b1c616c86ea713766eb0e1cbd543aa72c47648145676b1cfffd6e5caa2ea9cad1c63dc1c9d545d5777bb463,0xba77f980e52b3e0d167ebb3e075d7a4842842a451fd9eb39c5d613e984718759acfafa6765c5159cb3976c702638131c09845de8daedcb504fd08259ca142ce,0x2ccecbe4be36f2e3ab3bb35aae37f81c6ddfd8471c50ca90dc57780de021b8a25fc8d02cdd5751771a4bc21311b085084e36966cf2cd9eef67bbd9f1603bc2c0,0xb962c48d73ae75ceb9d7372d48d9ed67a59e572b5ca997c5eaa5f17aa45eab1400514b0ff99faaeeab6bc83dff573ae7f9d39334a5f69c8dd272f6ae24d504e,0x1db09dd09ca750567559c7296322f20189579f79fe279fe279f79f758729e7ea5528246a55dfa9549d549d54aa5b644139114329c7fca22283cfbcf915488d64d,0xba1ab2eba2bbd94e92e53afbafb132ebeebfc4ebfc4ebeea6a291504cef22a1ff45229848a6115b79152bfa9ba9b6eb5d11db22db224522b6d1c1dbdedb09c7,0x395b794b30d963d9786db0e710738839c4c528e1c0e070381c0e071d514c4c83a532964cc601336c8b6cee04e445028596441c0e11266f6f6f0fdf9bcabfdede,0x158f0c3aaf8957c4abe262a4755aad56ab55aad56ab759729562bc22ac999b263c64db22db226ec6d78f6bc57db4fd53f909dd21dedb1d3511dd112295fd769,0xe52cd2e9cdcdf15cdf1313b737736eaae08eb047582608698231ff826de87b6c88a0139114143c4573773645826f28823ef0e9aa8ee8ae5547873a967d1f2963,0x1deca58d68159e7296345be245be2628516d16d16dd69ca45b233a233a23118791b17e462311b6c8b6c8baf3af1bb574c729d41231188ba401c2774657c9cadb,0x3df9bc3ef0ec04e50f94b368f861f67716cee2d9dc43eced9db3b676ce7565b891d6161607ac6b9ae2c6d916d9137723ac2c652dfe3a1da3ba3a9a6ba1bbc31e,0x10e0736c381c0e070381c0e071d5d0e071313131321214c4c4c834c4c4c4c4c4ca3546a8d51adb22281436cee11596445028070381c0e0703844504c280eabfde,0x115c57849590576f15c5715e6799e6799dc4db5ee9cdafdb7106d7ed8f6bf2ad7e55af55aad56ab15f66c57d9b09c2709d7a5b2dd31b2d76ddbb2c27b2c381c,0x5d550cdbc16ef4337575d510cf0c19e183358c3375872833b9fc6ee7f1b1d4451dd3558d6359f4eaca55aad56ab658556ab55aad56ab55aad56eb6e52ad56ab,0xbaf3a766a7ad0e8e9d4914d65d5975370d86c361b0d86c3619d49c3652c6eb4ac6b1ac6eb6bacb94b1f171d73dcf0acea5ce9573e1b52e7b9ee7b9ee7714433,0x246eba91bae2b42bafad5dabb15ad5dabb576aed5dd81c59772c5e2f174854858b05149d7595f86f97eeababcbbdff3576aff959bb3b17f8f71d8b3f71fb9bc5,0xbbe0eef8de68eb0b03a8923bb129ae8f95b107938f94b1b2ca38d6358d6358d6358e358d635bb1b94358af08cb274fa6c98f1926799d91c4537c1cdf1bc91c57,0x94150a0a987f22d271dfcbc8ef84e280f8bde966f0fbc3b01bfbf1ff7eb448ecd08f51d4751d4751d463d4751d4751d46ecabd4b0b0b03d635cd716163ff1c75,0x4754ede8eed8f632758708d090a94655440c793eb2d1aed8b1629df4efbb6a41a1023faaeeabcbce3dff277d3bffb2f0bb965e65e14387f566840711171112a,0x11d7df51797b51276a2ed9dcbb04bb04c7021d6bbd4e776a2ed8e49cb4b20150ea9dc9e371bb3cbcbadc61d6eeeaa1ea9dc51e477e298dd64371493968eecaa,0x99a33466b6e66bf19afc46d28b49ad02bbdae789766b7b3b1cdd7513f89fb7a2ef4e9f4e939dd51d6eee8eb776568b4048d282fa04a308276d527285093bb8eb,0x23cd7b1722f05e7e179f85e0bc7ef76e2f0d1a5573d4bb363d9d8e70badfcdfc49fa4fdbd577f74fa723db91b7dbd8001452ecf52421a635e2f06762d4cd19a,0x1bc0f78208ed8bd6b35bf35bf287c65adf9acd66b359fc1bc359ac411bc32d2cb9f3d9d9780bded50bf4fa7bc1ccf669cd7473e9944ea48d353ccd6dc7ad5bb7,0x16f2fabec6081b037f80dfe03606dfc96f036c85c0d8ae2bf4dbfa763611e644bc6f6415f4fa76f7b978bb8b884d848e920e04343fd060b4c86722f045e16b5,0x893c52411cb5e91c5f3ff63145b85bbf0b77e16e16e7f348e16e233911bac0b1b45fa5e1188ceee77769f4e473dd29b2bc5a41a119f8d353ef405ec5bd6b9,0x14326d2f1a9068460fda6a79f00b60e1ca9ef18c9eaeeaefdd5dfbabbab9fd1c3bab917581c5a61878e80b9fb0f3b3b0a7ea36379159b36cd3600e0431b01575,0x7b3b2ef2ef33dda4d97f09c0a00e043f90156d1278c486116c5611509fec66ad72d77e5aefcb5cb5cfeab08b5c46d32ba0bd9d8c23dda864359fea36b7915886,0xaf0bddc9627f86bbfa74714854a3aaa21ef5eef7ebfbb52822727a720d087bc55936f78e4de4de0fda6ba0067634507e83ffc83ffc83fc9b45e607969a5d09,0x1ca588decbca3a7d3b0fd87ea8754f26f1b8cc0ef75b25c962fa01fe96df6a4d36e9f8ca8baa7924790beaf77c15c9627f96a5d8cf7552a969cb367aa2ea9e3d,0x23bca315c108603b1334fb81751f4b90f86f77c446320d08d5f2f94f84ac79f8d32a8033b1aaf3f79ffe79ffe79fe52c42ee4b11622c4ca05b56797ff12c4e2,0x2ffcb6528a7455920edc5b3fe464ee1ff18d409c9cbd77f232773c0360a8a7445320e1c9e9cb8e5de69f2f28ae080681d9e45d51e65ecd3ee0a02bcda5d51e59,0xcc50f315314fc889097911f964f262578217c0239f016cd3c11ab3c774ee4ee63653b93b93b8f09dcd3cba1ac623631e1f0dc9e4d0c863c3dea4096df121193b,0x97159a42d83d7204edab952b33ddeb9eec6eacfd67ff967ff967efca9a34fae8cf67664f2793c9ccff499c8013887f014f11c8bf008604475a447230798a98a,0x15a55e995677bbd7bdc966384aca18252b7e2b7e2b7e2b3f325d14564539229145d148a2e1be8a566142e14e2457136228ba2896258562b6f75e95d3e9d142b,0x15427ff4d2177bfd004ecd78f3c1e29234c44e33b1cbc77c77fb8eff71d9e0d1a817477b3b13dc9eed3e9cf0f7ca92a68f48c2d495614da6c8a9dbb175ea5e8d,0x23948e00700311039046477f39a64c8673118940fc93f724fdc93f0fc9392724e49c90c4411bd3a5c7ecec1dd35323b41a25a7d3b7c238f34c17de526785b448,0x749e4fc274d735ed800a292d80465ebff5d67b8fdd69d1d40ecf3f33cfccf3f0ecf19e33c678cf1f9d582fa7cbe9f5670ddc4b1c4e4b0b0b1a7d3b7ca3ef800a,0x5cfc9e4f2793c9b9ee7b9ee7e4f2793c9a2800a29428046aa4ff5d77b8fdd6a11d40e8f3f23cfc8f3f0e8f11e23c4788f1fa1232e3f6760ee9a9d1da111297c,0x393c991a688d34b4ce9a1f4d39ee7b9ee7b1d2e7b9ee7b9ee7b9ee7b9efd2b9ee791ff047fc350ad04ff03ba43fc69afe1e6dfe1cf73dcf73f2793c9e4f2793,0x2a8f549734931feabac3d53d4a3c843d474dc5a1775eeb70ae086dc04002d84919d31d3a1951754f508f2077a56d994737a401133b19ee931334e59b3f264793,0x489c89c89e00d3c11391f6763512e929e1f112f717bb4fa73c3dfa40ee7c7c49dd9695dfc012d96bb12c9084ba6a5c7977ab47909bcfe0bc4f75c10e005c5f97,0x23aa3d62381c173494022d98e08e9ce9c704763810d77e46d31afa7f1d907822922daa78227fc44ff98ed])) (by decide +kernel)) (f7 n38d7_4 (Y n38h 1077 4096 [0x67d65753d5d4f5753d5d2ba63c55d2baca2e9ae9b67ab2cb351ae94bd63d638aab37d2f60e51f0142ebbd6a5ac87a65ec95f6421bc36fcd2015f75d35d3f7f7,0x67b1eabb5dbf52f35de6c4df625ebe9bea86baedf6faebb7dbebb6faedfc11bebb7d76bb5daedeb1eb1bea0d7506b13b1f4b1e9b16cb3ceb2ebbbf19b6b2994,0x15ef425825eb565a95ec53073cc1cf30660d8f930660cc1983306fd6ae9ae9b682b2cb3522e96d120a1fe1f90d0340d71a1f4529928b3cf2bdc84b04bb9ebb,0x6201999a4925d6f82ac8e489f68b5c84225d23293e8e327f193f8c9e8e338ce32019ca718ba174d74d09b68ab2cb210f58f58df6a1e57a1f3a1a99a2759e7d,0x11c4dbe98e451871be6666df1c093929d649a9cab1c9e8d2fe8e72082eb096ddeb881100e414663f62044088100ef5c403926b24ce5747392cbad64b259440,0x517d847513130898f7fdfdfdff7f7f8af7ece2acf7f70e5fe2b7ef7ef8af7c713b537d32f88c707071e91605565aa5ec97e5848c48c48c70ca7640448c48dfb1,0x66004011b0db90e5cae572b103b2e481dcb2273fb40d09109103b9289a85035411f7fdff7c2b1c27e2ac4784fef845f0901f0fefd87fdfd436fdefdc0425fdfb,0x23858e2f023886230e53537e4f4cc467ee47136fa6df1c4107104b95c90913dcac309d03b2e5722ee4c0ca1771b9203e1f4240fdca9a98a27a64247ed5131308,0x894ee68948a805846d3e5022d05a1016502472d9000c8a6a65a353003003404b9400647bfba3ddb496e371ec96cd5038388f7fdfb95c90f938e26b93b7d31c,0x9a9905351a8d46a351a8d46a7f14d46a2cb2f9b2dedd2f9b6a85a15e6d0e9ef36cdaf36f6cf366a351a8d458945894df88948129b99129ed1128d46a351ab9b,0x11c41c46424712fc7bf1c180c6d3590ec877c15aa97504e52e4b9624ac97124924924a5c49047e38e20e224a5c35169c0965965965afe596b5aa10bf9a8d46a,0x1149d6499c8e459672393e12c86f567549d5273926b24d64b2392c8e4b20a5277247249725c72472408c33a1f2f7ca70af7acb964f8e92b25c970b2e5c971ef1,0x59b84b5f3966dab168659b7cc5d4566d9b966df2566fb99bee66dc59af6f9ad7b6fd6bdbe5b5edb9daf6f90d7beeaf7dd5ed9baf6ee8d7b0a6b3a712f869c93,0xb7f3c07dc5f59e03743c07d3781f2f9701fd9f97026dc0775780a4ca71afa0be52ac0a352f9ebe3b3c37dc1b9e1beeeeeeee5b97bbb837dddd3eb79f6d45181,0xfcbe5f2f97cbe4ffabfdbf2f93e73df3f97ca7be73df37cdb5546166d09abecb366ad5a1d9b3ebaea4cd99c166f66cfa8b9db36f94dbe536717780fb0f01bfd,0x67f0a7f0a00de29fc251a8f8b89ab9753718bf88be151e2c62fdc37007a07ac8dd91ba7f7f7549d4e553917dd5f6d7d5555d4745f697d256f3f3ff2f97c9ff1,0x18535b11c98c5f90bf217b57b739d5d7546e77cef9d91bb21c646e6e6ef9cdc5f6e6e6e6ec9c5c5c4fc88fb88cb8b70dc3707d567f709fdc27f9ff8a7f9fdff9,0x25ff865f91bb2371df7f872282aa0ce4c8fd2f1644e75fb56ea9d3ff3a7fe74fbefb93e77cef9cfb8beb3f38bf00097c22f8593217c22f97e0211e5f0f87d189,0x59732ec9d8c8dcdcdd91b997370fedcdcdcdd9319425c6e24e85fb92f39d3ff873ff873efc0e37e1fe1beba77e0053be11df08ef8fa8540bf1aa6354c62f2f,0xe317bf17bf17f597f597e46ec8dcdfdbff5bfca5edff19bfb70a1a95b9323f2b3ecba7d9732e7d847f087f0b2641fc21fd80ff008bd1e98c5f90bd8306b15d55,0xbab2eb9d7646ec8dce00bf6b947fa4bd894c5c6c67e654a17ec67dfa7dfa7df85c67e7e7e7e7d97ac2eb0bafae01d61d7d700ab4698df4c62f2f2f2f2fc62f,0x14e6789f919f75d3eeba7df897e35d73ae75cfbabedaebb281650280647e502ca30ca6520251f94a6a66e05b85c62fc62f7654bdb5960c1fb16b35ac96885fb9,0xa31acd42baff2b34d6ab44acd3fc2eb0b34c060334c0603359310f9310f91b9b9b9b9bb23737373737301b9bae8dcdc10419b9b9b9bb23737273265c43ee2,0x31af20f8d6e06b80b1ae0211f1ac6f5c38deb87668d6eecc6b52953a97fa5fdd6030180c06030180c07f6581911c9c993264c8a36e4c99324fba375d27dd1b5d,0x4361b9e1b9e1b1bc6f1bc6f0dbfeaff68de37b6c28c8b342c300ab33672d92b30f763599ad968a599987badaeb2b3330de37f6c378dfdb38c31ae0118d791c49,0x280fdff7e80f91c71681918340e2680c1a03812d02001681dfbd1bbf7a34b4d01ddd6803d45551460191f0048f4ec53ad80947bff2121410de378de378de37cf,0x85ddc253a54ed6100cb07ff789830e2efe7b99cd3dcddff7fdfb9bbfeffbfeffbfefdff1efdb6d96984b4db2f1309698403ac25a6b75a2d96a00575a65aeffbf,0x11ec7b1ed9111ec7b1ec7b1ec7b1ec7b80d47b1ed7626c345d7a8baeb9bb639d2ebf3a1ec7b1ec7b2dde16ef1c117788779ce9de4062ef07b1ec7b1ed7778bbbc,0x1eb62c7da75f5aebaebc07abf5f5f5e3e95ae95a5695a565d839760ee0ad83c08b60fd760fd760e95a5695a56bd83af60e3d965965965f3a2f9d2dd3ce91ce87b,0x1eefbbeefbb333378cccccccccde333333333378cccfbbeefbbeecccccccccb2cb2d2bebeb2fafafafafafad2b4ad2b4ad9154ad2b4ad2b4ad2b4ad2beb4ad2b,0x3d7ee3f5999999a3c4785965965a802d402de2a02051501ddf77ddf76c8cf77ddf77ddf77ddf77ddc0abddf7666c5ee3433335d75d781257500baea03bb5fbb,0x1820641a5128944a0303c744360858daf1b81f636b46cb8da8e31b81e57e1ebeb643ae3bd667419d975478c8ea3c8f1da478ed11e23c8577ad1e46cce36671b33,0x6945134e97835bc1adf3e0e0a9f06acaf838297c1a5128944a3242944a25128944a25128944a251290a0a51294a41ad20dc19907050c836e9641c13b20fc1c83,0x1b82a2a2a2a6494a8a8a8a8a98292a2a2a2a2a2a2a2a8514a8a899fcb3f9c217075fd05ec162fe6ea5fd056bfae1fd042bf8a8a8a8aa92cb2cb52a434b2ed6,0x15ca8a8a8a8a8a99292a7e60b4a9a15342a68550a4b8d2fe5dfce12c1831b338d99932cb2cb1313453396a58986975c9ae16b85c056fdb883160b9b85686e20b5,0x168c96cff9ff3fe7fcff853636671b338de21a36666667cf4673fe7fe7338a64aebaebaeb2d10d4c9e234d3ca9d2a75d7ddb85ee170583255a5eb8417ad979,0x32f20899786030180c130319e36baf1b8dc1b306ec6e36b2d1b8d965c6d4cd44460bd83060b10100433e09d779eb8df5ae2b08eb2fb3fdfa363876838768387,0x4b306706975ca972c5d162e97174b8ba5c245d41da2e8c06030181730180c0603032626030180c06030180c10a8980c05cbc2e5e2f2f17978e14cbc83865e0ba,0xa9a288ac18b064c172dc6e75d5197e5eb5c8648d721ebebeb66073e3f32daf48d1e91a3d23464d73e67ccf90b0f5e7c8d99c6ccdc358475762ce345d72cb2cb,0x576bb5daed76bb64e576bb5daed76bb5daee1555daed6506b283a4a0d6506e16a83839541e08a0e08d506bb5daed77eed46516575d11d5e0fd84060f92d658b,0xdaad4b676b676e3293676b2d9db872e18e77090c1d39d8e79dc1239ddaad56ab52e34bd28a37d64a2d496596825692d822d8252c116c1170dc1210dc1176bb,0x1efbebeb6ff0aef5b7f4e289930d2cb152c4cb2cb41324cb0e6b0e64c39ac39ae32b888e7092c22a39ad6ab55aad56ab55aad56a64f6d56ab55aad56ab55aa159,0x2c18713f3f3f3f3f427309ebf3f3f3f3f3f3f3f3f3f426afdd7d7d7d7d7d7d6c3afafafafae161ebeb68d1a38dadff19bff137f60dfdc3d6ff0a6b7f7eefb7e,0x7f2181fcfc2c0b5e165af0d72b5c37885d6165bc562f10b8de3f3f3f3f1e79e7b6f6dedb79eac3cf563f3f3f3f2f0f3cf3d782f622f5365119c6c68516149e2,0xb190c6b18ddb76ddb76f494f3cf3cf4958e9e7b1d376ddb76ddb18f3cc6160fc58b0160ac2d585cb5729ac42fb0bcd63f3f3f3f1941fcfcfcfcfcfcfcfcfcfc,0x23673bce773b9dcf56f3cf3d56dd965965965e3a2f1d2e638e918e9bb6edbb6ed9456edbb6edbb6edbb6edbb8645bb6ecb2d8c2cb631aed6ba58c44312c663a,0x4be5f73b9dcee76525cee773b9dcee773b9cbee773b6d28cad5c3830dad5b5ead78d5d5c35b0cec33357565fab2fd5b9dcee773bcf3cf3cf17c6c5f2f97cbe5f,0xdff6bf5af9bff0e4c38b7fc7fbfe3fdffecfb3ecfb31fdbf6fc7f1fc7f79e79e1fc7f1fdbfecfb3ecfb3bfef3d7fd4a94f253c586f61b986a4be5f2f97dce5f,0x965965f663f8fe3f8fe3f8fe3ff67d9f67d9b29bd9f67d9f67d9f67d9f663ff67d9965dff2cb]) (by decide +kernel)))))
  have e7:298 = n38d7.length:=by decide +kernel
  have f8:=S n38cfg (nx:=n38x7) q7 e7 rfl
  have q8:L n38T 8 n38d8:=(f8 n38d8 (G 2259 n38g (Y n38j 1077 4096 [0x483423698f69a1c2d343d5a6f4f4f4f4872bd3d3d3d3d3d3d3d21f2f4f445187d190e9a321e34669d190eda33d3d3d3d526d2a92eb6b6b6b69e9e9e9ea8db546,0x515597ede5e8a6cbe8ea3b172f45165e5245947cec8fbedd0d91ea22a293df6ff8154751df814eb1686e97342e8a0ed0fc5f0226b2f543d56d548bca272972f,0x76e888a21bb745c515ddbd1d4751c88c82a8ea3a8ea3a8e45d68e207e2cd316894a24a890a23b8b45b515944f717b7c5a2a38ba3a8e222f1f17a262896cbd169,0x146d6e69d919488f5645e08d50151248fbde0190b85c2e16a216442ff42f6889617215392e46ea59c045cca8855c5511a5dcc42212422ca3c8d115236e8b08f,0xc2e168d0c2e170b85c2e170b85a38b0b8590472c211c122588d4a34b2c1d1b1965e2588decb2170b85c2c8b988b991adb987b9af17323737342e170b85cb2e6,0x54d948d4847b467d5d3d251effa8145023bb4141400ca0a075272e8f0974875d49f8120d61aa47955755492ea42296c321109232323bc11784676f03de2170b,0xa1c327496523d93a3f28faed6918a43290aed7de4fde4f41414140904b0d23961a40a900b0d24548b587ab61a49bdd87414141412761a442c32122543650d5,0x1ba7eba6d10e82e42a7a5c8dd3a38089c2a2157954469738467511144352494905229efab4957beaf56928f7d5d050505023e34141414141414141de82811fd,0x243a127149b5d0942a4f2e8eee8eee8ba5d2e97422713822713849d670940ce3bce3bce2e974ba5d1d13849f67113b56a209046a5490464323bfeba5d2e974,0x4592bd161b8b25722ca142851f818a142854354281ba850371650a058844548c8fbeac8efabd5eaee974ba5d1269ba5d2e974ba5d2e974ef74ba1046e821289,0x274ec4b83545d5174b8346851194b852c549a7cd2ddf347c7cd2d1f34aa50e51ba5ca96c8dd2a54a846e966a56a37f31ba582374ac4592d5164ab4592c916f3,0x7385f6863dadadaecdada6f75b5d9b59cce6733897ec1a6330697ac1a62306df06984c1e7339b54b7652c417725374bb9716d776f725134bf76ffc959cce7e4a,0x533d836f834cd60f399c4cb50dd2eab0a68a5f8b69bcba662df9cce41974c160d1a5448511d4c953214c3526d6f4c75bd1f56f4c55bf399c4a87399cce671329,0x4bf723bf64b2592c964bf6486dd896332a2ea8ba58cc8d4a252892a6aa9a8a672938b7a69ade8fcb7a682df9cce254b9cce673389ace71301834d260d2f983,0x72592c9649385c9649d6d766d766d6d6d6d64b2592c910330cc40cc3326da3326ea3311c3326e23364b2592c93a199d0cce37b4a0e977252b4bb977239c9451,0xf07010a9514e154a813b83be1ca8a2aaaef877eda665997eda3ad8542ea9d6c147a7208d381232323937d208e47f48e4de48ec964b2592c96492a9c964b2592,0x70e4ef53adc3b32cc92adda66599665996649e2e649b6a1d3b09e4a763b097ca5ebb1b09d4a73a9ccec6c61db09d0ec6659925f069f83834fc1c1d6e0ccb32,0x3acd66b3838346f813f154a8a58aa54eec22a28b2abbb09fb59acd66b359fb59b4aaea545504baa3aba925a746b513144b53c14ee53a549d70e4ed70e4815201,0x161086112096113dd61359acd66b12b1d66b359acd66b359ac4f8759ac23ba88eea4c052fdba93d94f46ea612ea4f56ead66b359ace0e0d3f07075b8383adc1ac,0xe5243290ae5282aa00e571dc7256bc771dc771ca0cf1db5b4ab2bada4adadadae3b8e4f4489405224e753992250453fd22ca224fd48b8ee3b688b688882323,0x147a552a771d7f968b45a2d169f969b431ed766d6d6d6d2d168b45a25b3b92f83adc1c1d6e0e0eb702d168b45a3ae7725bae0e0e046c513d50353f949e729409,0x6c562b158ac5c1d6e046d514550e542d49f475a86a3ad2211d6a188eb5a2d168b44ae568b45a2d168b45a2d143d5a2d1510fd54a842a54464552a2852abb8eb,0x7f58ac562b158952def62b158937143b6a4aa2a8d3524cd5309a928ca9fad48baa7552547552ef52a977a954ac562b158b4fc1c1a7e0e0ee2ee4befc1c1c162,0x8402010083adc37075b86e08dca29aa36a8c2a8880aa542152a232aa95145d55df56a82ead24defabd5a5a8da5d8ac562b1257b62b158ac562b158bf58ac562,0x10804020100804021f82010087e080402010ee10086d0c7b5d9b5b5dea2775df6b6b682010080413d5dc147ddc13a1dc1479dc15174bdc15174bdc3bee1df70,0xe4d485c9aa212f26a884bc99e326a30e4e773b9dced159350b7268dea2a2a40a8eae4882977220bb923325dc94712fdf56a84eaf57ab75636e82010080412c1,0x6773b9dcee773b9dfe9dcee77fa773b9dced5159dcec8d14468a4ce530d4529129fca28b90e88748a556482e43a451e114a3aa2a773b9dcec8c9e4c8c9e4d3a5,0xa628f299f57d4ab8383adb4eb7070703425f0707d5f57d5c1d6e0208c8d4952216460a23233c292241e12293c291a7823ee7853348ee789dcee773b9dced2c5,0x16853c4768fabea50abeafc51fd5f8a3fc51a59251fd5f57d5f57d4a8cfd49baa1e298aaaa972989aeaa2ea9d262a3a54e93133d4c453130750453fd4c4c68,0x7f5aa2e97fad3a9fd63febfc3f5a8cbface8743a1d1d7eb75fad5117d460551514b52150745a515553d4752152f49a5a502d0a5eb424c2abbb42a7768491522d,0x3f82463f80ff81d0e8743a282e743a7e3a1d0e9f8e9f8e89669d0e8743a1d0e8743a2a3a743a6d0c7b4945d2863dadadadada3a1d0e8744f67f5a983fad5174b,0x1d995279a97b32a1d2f664ef53add994f11f66efb377d9a9f4fa7d3d936650c766724614bb9105c745b515953e475225d2b374942fe0a62fe093297eff83977,0x1a7d3e9f4fa7d3e9f4fa7aa63de9f4fa7a6f287ab22abaa6ab226d29b2974d85d32171dd2842e9913414c54571d415500457eec9dd929f4fa7d3d3ddd994d1,0x783812492492492492e0eb70103a31a8c4a9ca390a648e8b8a2baa7e8ea46f769bbeaf56928d077494757abd5d3e9f4fa7a84ba69f4ffd4fa7d3ff53ff53d2d1,0x52492492492496aa492492492492492492a4292491754eb04547582103f0434c113494c67045305405c13718228fb822492492492ad675b8383834fc1c1b84b,0xaa2e96ef20b31e59a762ef52e5dfaeef51a5de361b6d167d859a598da5a392a951514995441a10946aaefb854efb823703f7091cee14d1dc24925f92492497e,0x1efaee5df5d289235d4e91fae91eeba9abaea0b8dbf520dbf527ea41b0d86c96c8d86c361b2a4a362f9218f6b6b6b6bb36bb36b5dd6d766d0d86c361b2a2e96ef,0x5509ee462190c8643549f4a5a1950f4b431086430f432193b543297a86d5a19505ee862190c864323219435433a7a748e69772725274ba38240f53b479094897,0x1efabd590c87f8864321fe2190c864321a5ba432190c86432190c864354d7b90c86432e9c4ba23171ee88c9be903c8c3d4e91e464d3531d23298aa0491b5646,0xa7da9735aa1d2e6b226b1f35a7829dccd6a7a8f3598a6b51b66b5ad6b589ad4399afb8e1dd1d547650d91ea728f52854a5211613452448ee9dc8efabd5ead255,0x3f8a5f8a4b5ad69709496b5ad6b5ad6b54a56b4e453952e9c6ba582e3ba5095d2c270240f581ea768f584d553514c953215853e47503560c4b0a40ac2d6b5aa,0x53c55daa32bb50bb50bbd5aed52deebbd45da87abb4594143c88590468b28f21495212994a77b9894e51fb9888310f3124929209894fd1cc4a12f15aff1496b,0x2361b238a8baaa52a8aa850a142850a142a22a3bead535efabd5aa63abfc0c4e150f9d455a5525d44d65329d45475419d450a351428d4efa9df513e15daa42bb,0xba7a748e8a1bae4aa6aaa241a1094aeb97d7235c7eba4b3aeaaeeba5db48361b0d86c9728d86c361b2ad2364f95de5dde43bc7bbd3c977aaaaefd777aa8aef])) (by decide +kernel))
  have e8:25 = n38d8.length:=by decide +kernel
  have f9:=S n38cfg (nx:=n38x8) q8 e8 rfl
  have q9:L n38T 9 n38d9:=(f9 n38d9 (Y n38h 1077 2048 [0x4288e853e7cf9f0e99f3e7cf9f3e7cf898cf9f0f586aa7135892a70f1876a7119880a612710d4e7cf9f3e1fb64486c87cd9115b02b221364f9f3e7a764416c,0xc3761b312d888c3942894850e1]) (by decide +kernel))
  exact hh4 n38B q9 (by decide +kernel)

def raw:Nat:=17216980999112491093
def wit:Circuit:=⟨[⟨.or,[4,0]⟩,⟨.not,[6]⟩,⟨.and,[2,4]⟩,⟨.or,[8,3]⟩,⟨.and,[9,1]⟩,⟨.or,[7,5]⟩,⟨.and,[4,0]⟩,⟨.not,[9]⟩,⟨.or,[13,12]⟩,⟨.and,[14,11]⟩,⟨.and,[10,4]⟩,⟨.or,[16,15]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit,legal,by decide,hh6e legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):12 ≤ t:=by
  by_contra! hlt
  exact hh39 (T:=raw) (Tp:=n38T) (V:=12) (p0:=0) (p1:=1) (p2:=33) (p3:=41)
    (by decide +kernel) (by decide +kernel) n38B n38L h hlt
end PEqualNP.Outside.V_meta_129440__k12

theorem PEqualNP.Outside.V_meta_129440__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216980999112491093 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216980999112491093 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129440__k12.upper, PEqualNP.Outside.V_meta_129440__k12.lower⟩
