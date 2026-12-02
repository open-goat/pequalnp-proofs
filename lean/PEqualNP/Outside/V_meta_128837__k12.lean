import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128837__k12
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
theorem hh82 (a:Sig):nrm false a = a:=rfl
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
theorem hh83 (d:Bool) (a b:Sig) :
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
    simp only [hh82] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=hh83 d a b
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
theorem hh85 (f:Wire Row):table (inv f) = neg (table f):=by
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
  · have:=hh85 a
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
theorem hh5 {u R T E K W'} (hB:baseOK T R E = true) (hI:LevelN u T K W')
    (h:W'.contains (R.map xN) = true):LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def hh4 {R S:Type} (rows:S → R) (a:Wire R):Wire S:=fun r=>a (rows r)
theorem hh55 {R S:Type} (rows:S → R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (hh4 rows) = kept k (hh4 rows a) (ws.map (hh4 rows)):=by cases k <;> rfl
theorem hh2d {R S:Type} (rows:S → R) (d) (a b:Wire R) :
    hh4 rows (comb d a b) = comb d (hh4 rows a) (hh4 rows b):=by unfold comb; split_ifs <;> rfl
theorem hh5c {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
    Run u (hh4 rows goal) s (ws.map (hh4 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,hh55,hh2d] at ih ⊢; exact Run.two op hd ka kb ih
theorem hh3c {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
    (nc:¬Constant (hh4 rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (hh4 rows)))
    (hl:∀ q bs,Reach u roots q bs → hh2 u bs (hh4 rows goal) → L ≤ q) :
    L + mass (ws.map (hh4 rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=hh3d nc (hh5c rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def hh2e (u:Bool) (R:List Nat) (T:Nat) (s:SliceD):Prop :=
  (∃ (f:Row → Row) (roots:List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,hh2 u (roots.map observe) (hh4 f (observe a))) ∧
    ¬Constant (hh4 f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (hh4 f (observe (W T))) → s.2.1 ≤ p) ∧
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
abbrev RF (f:Row → Row) (v:Nat):Wire Row:=hh4 f (observe (W v))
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
theorem hh81 {u} {f:Row → Row} {roots} (cs:List (Nat × Nat × Nat)) {bank p P} (hr:Reach u roots p bank)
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
    ((kidW rest a b z ka kb).map observe).map (hh4 f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u:Bool) (_R:List Nat) (T:Nat) (c:CutV):Prop :=
  ∃ (f:Row → Row) (roots:List Sig) (bank:List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (hh4 f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (hh4 f (observe (W T))) → c.2.1 ≤ p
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
    have supp:supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (hh4 f)):=by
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
  obtain ⟨bank,b1,b2⟩:=hh81 q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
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
theorem hh84 (r:Row):PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he:sample r = fun i:Fin 6=>r.val.testBit i.val:=funext (hh66 r)
  rw [he]; exact ti_row r
theorem theTable (T:Nat):∀ r:Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,hh84]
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
  have hs:∀ a ∈ rootsW R,hh2 true ((rootsW R').map observe) (hh4 f (observe a)):=by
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
      have e:hh4 f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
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
  have e:hh4 f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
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
def Wd:PackedIx:=WX 317 18446744073709551616 32 [0xa0a0a0a0a0a0a0a055500000fff0000020202020202020200ff00ff0000000000ff005000ff005000ff000000ff000000f000f000f000f000dc00dc00dc00dc00cc00cc00cc00cc00aa00aa00aa00aa00700070007000700050005000f000f00000ffff000000000000fff00000fff00000ff000000ff000000fafa0000fafa0000f0f00000f0f00000eeee0000eeee0000ecec0000ecec0000dcdc0000dcdc0000cccc0000cccc0000aaaa0000aaaa0000a0a00000a0a000000000ffffd0d000000000ffff505000000000ffff000000000000fcfcfccc00000000fcfcdcdc00000000f0f0f0f000000000dcdcdcdc00000000cccccccc00000000aaaaaaaa,0x32323232323232323030ffff303030303030baba3030baba30303030f0f0f0f03030303030303030303030003030300030300030303000302f2f00002f2f00002a2a2a2a2a2a2a2a2222ffff222222222222f2f22222f2f222222222aaaaaaaa222222222222222220202020202020200f0fff0f000000000f0fafaf000000000f0f5f5f000000000f0f0fff000000000f0f0c0cffffcccc0f0f0a0affffaaaa0f0f00000f0f00000e0e0e0eeeeeeeee0c0ccc0c0c0ccc0c0c0c8c8c0c0c8c8c0c0c4c4c0c0c4c4c0c0c0ccccccccccc0c0c0ccc0c0c0ccc0c0c0c0c0c0c0c0c0a0aaa0a0a0aaa0a0a0a0aaaaaaaaaaa0a0a0aaa0a0a0aaa0a0a0a0aaaaaaaaa,0x55554040ffffc0c0555500005555000054545444545454445050ffff505050505050f0f0505050505050dcdc5050dcdc5050d0d05050d0d0505070705050707050505050f0f0f0f0505050505050505050505000ffffff0050505000f0f0f000505050005050500050500050f0f000f0505000505050005050005000f000f0004c4c4ccc4c4c4ccc4c4c4c4c4c4c4c4c4444ffff444444444444f4f44444f4f444444444444444443f3fff3f000000003f3f2a2a3f3f2a2a3f3f2a2a3f3f00003f3f15153f3f00003333f3f30000f0f03333bbbb0000aaaa333333330000000033332222ffffaaaa33331010ffff505033331010333310103322332233223322,0x88888888cccccccc88888888aaaaaaaa888888888888888880f080f080f080f08080f0808080f080808080f0808080f080808080a0a0a0a080808080808080807f7f7f7f000000007f7f7f007f7f7f0077777700777777007575757530303030757575007575750073737373505050507373737300000000737373007373730073007300ffff73007300730073007300707070707070707070707070505050507070700070707000707000707070007070007000700070005f5f5f5f000000005f5f5f00ffffff005f5f4c4c5f5f4c4c5555f5f50000f0f05555dddd0000cccc555555550000000055555500ffffff0055555000fffff00055554444ffffcccc,0xaaaa8888ffffccccaaaa8888aaaa8888aaaa8080ffffc0c0aaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa0000aaaaaaaaaaaa0000aaaa0000a8a8a8a8a8a8a8a8a8a8a888a8a8a888a0a0ffffa0a0a0a0a0a0f0a00000f000a0a0ececa0a0ececa0a0a0f0000000f0a0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a000000000a0a0a000a0a0a000a0a000a0aaaaaaaaa0a000a0a0a000a08c8cff8c8c8cff8c8c8ccc8c8c8ccc8c8c8c8ccc8c8c8ccc8c8c8c8c8c8c8c8c8c8c0000afaf00008a8aff8a8a8aff8a8a8aaa8a8a8aaa8a8a8a8a8a8a8a8a8a88f888f888f888f88888ffff888888888888ff888888ff888888f8f88888f8f888888ccc00000ccc,0xcccc8888ffffaaaacccc4040ffff5050cccc4040cccc4040cc0ccc0ccc0ccc0cc0c0ffffc0c0c0c0c0c0eaeac0c0eaeac0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c000c0c0c000c0c000c0c0c000c0bfbf3333afaf0000bbbbbbbbaaaaaaaababababa30303030babaaabababaaabab3b3b3b3a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0a0a0a0a0afafffafaaaaaaaaafafffaf0000ff00afafffaf00000000afafafaf00000000afaf8c8cafaf8c8cafaf8c8cafaf0000afaf2323afaf0000afaf0000afaf0000aafaaafa00f000f0aafa88f8aafa88f8aaaaffaa0000ff00aaaafafa0000f0f0aaaaeeee0000ccccaaaaaaaaaaaaaaaaaaaaaaaa00000000,0xf0f000f0f0f000f0f0f000f000000000f0f00000f0f0f0f0f000f000f000f000efefccccafaf0000eeeeeeeeeeeeeeeeeeeee0e0eeee0000eeee0e0eeeee0e0eeeee0000eeeeeeeeececececececececececececa0a0a0a0ecececccecececcceaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0e0e0e0e0e0e0e0e0ddddddddccccccccdddddcccfffffcccddddccccddddccccdcdcdcdcdcdcdcdcdcdcdcdc50505050dcdcdcdc00000000dcdcdcccdcdcdcccdcdcccdcdcdcccdcdcdc5050dcdc5050d5d5d5d5c0c0c0c0d0d0d0d0d0d0d0d0d0d0d0d050505050cfcf8a8acfcf8a8accccfcfc0000f0f0cccceeee0000aaaacccccccccccccccccccccccc00000000,0xfcfcdcdc00000000fcfcccfcfcfcccfcfafafafafafafafafafafaaafafafaaafafafaaaf0f0f000fafafaaaaaaaaaaafafafaaa00000000fafaaafafafaaafafafaaafaf0f000f0fafa0000fafa0000faaafaaaf000f000faaaf888faaaf888f8f8f8f888888888f8f8f888f8f8f888f8f888f8f8f888f8f888f888f888f888f4f4f4f444444444f3f3b3b3f0f0a0a0f3f37373f0f05050f2f2f2f2f2f2f2f2f2f2f2f222222222f0f0fefe0000eeeef0f0fcfc0000ccccf0f0fafa0000aaaaf0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f000f0f0f000f0f0f00000000000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f05050f0f05050f0f03030f0f03030,0xffff7300ffff7300ffff7070ffff5050ffff7000ffff7000ffff5f5fffff0000ffff5f5f00000000ffff5555ffff0000ffff555500000000ffff5050ffff5050ffff505050505050ffff505000000000ffff5000fffff000ffff3333ffff0000ffff0000ffff0000fff0fff0fff0fff0fff00000fff00000ffaaffaaffaaffaaffaaff00ffaaff00ff8cff8cff8cff8cff550000ff550000ff50ff50ff50ff50ff0cff8cff0cff8cff00ff00ffffff50ff00ff00ffdcffdcff00ff00ffccffccff00ff00ff00ff00ff00ff000000af00fcfcfcfcfcfcfcfcfcfcfcccfcfcfcccfcfcfcccccccccccfcfcfccc00000000fcfcececfcfcececfcfcdcdcfcfcdcdc,0xffffffffffff0000ffffffffff00ff00fffffffff0f05050ffffffffccccccccffffffffaaaaaaaaffffffffa0a0a0a0ffffffff8c8c8c8cffffffff50505050ffffffff0000aaaaffffffff00000000ffffff00ffffff00fffffaaafffff000fffff0f0ffff0000fffff000fffff000ffffdcdcffff0000ffffd0d0ffffd0d0ffffccccffffccccffffccccffff0000ffffc0c0ffffc0c0ffffafafffff0000ffffaaaaffffaaaaffffaaaaffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8c8cffff8c8cffff8888ffffaaaaffff8080ffff8080ffff7373ffff5050ffff7373ffff0000]
def n0T:=0x2e2e2e2e2e2e2e2e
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
def n0t:Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp:TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg:Cf n0R n0T n0E n0t 0 4 4 n0X:=hh3 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0d2:=F Wd 317 ((U 256 64 [0xe7c1a1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L:Lo n0R n0T 3:=by
  have f2:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 1) rfl rfl
  have q2:L n0T 2 n0d2:=(f2 n0d2 (U 2 512 []) (by decide +kernel))
  exact hh5 n0B q2 (by decide +kernel)
def n1T:=0x20e020e020e020e
def n1R:List Nat:=[0,1,2,3]
def n1E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n1B:Bp n1T n1R n1E:=by decide +kernel
def n1Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok:hh0 n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[],[1,2,3,9],[0,4,5,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp:TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg:Cf n1R n1T n1E n1t 0 4 12 n1X:=hh3 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1w:Code:=K 9 0x1c4 512 455 [0xc150d360ee7]
def n1d3:=F Wd 317 (Y n1w 333 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L:Lo n1R n1T 4:=by
  have f3:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 2) rfl rfl
  have q3:L n1T 3 n1d3:=(f3 n1d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n1B q3 (by decide +kernel)
def n2T:=0x2eee2eee2eee2eee
def n2R:List Nat:=[0,1,2,3]
def n2E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem n2B:Bp n2T n2R n2E:=by decide +kernel
def n2z0:List SliceD:=[(0xf0f0,3,[0,1,3],false)]
def n2Z:List SliceD:=n2z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok:hh0 n2R n2T n2Z :=
  (show hh0 n2R n2T n2z0 from zCons (mkMap (m:=0x6142) n0B n0L (by decide +kernel)) (zNil))
def n2C:=(BC (JC 16 1 0x0))
def n2X:=cutIndex n2Z n2C
def n2t:Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp:TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg:Cf n2R n2T n2E n2t 1 10 6 n2X:=hh3 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2w:Code:=K 9 0x1c4 512 455 [0xc150d360ee7]
def n2d3:=F Wd 317 (Y n2w 333 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L:Lo n2R n2T 4:=by
  have f3:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 2) rfl rfl
  have q3:L n2T 3 n2d3:=(f3 n2d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n2B q3 (by decide +kernel)
def n3T:=0x2e00ee002e00ee
def n3R:List Nat:=[0,1,2,3,4]
def n3E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,18,22),(3,1,9),(4,6,22)]
theorem n3B:Bp n3T n3R n3E:=by decide +kernel
def n3z0:List SliceD:=[(0xf0f0f0f0,4,[0,1,3,4],false)]
def n3Z:List SliceD:=n3z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok:hh0 n3R n3T n3Z :=
  (show hh0 n3R n3T n3z0 from zCons (mkMap (m:=0x86142) n1B n1L (by decide +kernel)) (zNil))
def n3C:=(BC (JC 16 1 0x0))
def n3X:=cutIndex n3Z n3C
def n3t:Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[],[1,2,3,5,6,7,17,18,19,21],[0,4,9,10,11,13,14,15,16,20,22,23,25,26,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp:TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg:Cf n3R n3T n3E n3t 1 10 16 n3X:=hh3 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3w:Code:=K 11 0x724 512 455 [0x20ee760a869b13]
def n3d4:=F Wd 317 (Y n3w 333 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L:Lo n3R n3T 5:=by
  have f4:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 3) rfl rfl
  have q4:L n3T 4 n3d4:=(f4 n3d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n3B q4 (by decide +kernel)
def n4T:=0x6060606060606060
def n4R:List Nat:=[0,1,2]
def n4E:List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5)]
theorem n4B:Bp n4T n4R n4E:=by decide +kernel
def n4Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok:hh0 n4R n4T n4Z :=
  zNil
def n4C:=(BC [])
def n4X:=cutIndex n4Z n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[],[0]],[5,6],[0,1,2,3,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp:TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg:Cf n4R n4T n4E n4t 0 2 6 n4X:=hh3 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4w:Code:=K 17 0x1d264 512 455 [0xe75c15a7ac150a44774d]
def n4d1:=F Wd 317 (Y n4w 333 512 [0x36a9c])
def n4x1:=(B n4d1)
def n4d2:=F Wd 317 (Y n4w 333 512 [0x3cabf4])
def n4x2:=(B n4d2)
def n4d3:=F Wd 317 ((U 256 64 [0xe7c1a1]).take 3)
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
  have q3:L n4T 3 n4d3:=(f3 n4d3 (U 4 256 [0x39]) (by decide +kernel))
  exact hh5 n4B q3 (by decide +kernel)
def n5T:=0x606060606060606
def n5R:List Nat:=[0,1,2]
def n5E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n5B:Bp n5T n5R n5E:=by decide +kernel
def n5Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok:hh0 n5R n5T n5Z :=
  zNil
def n5C:=(BC [])
def n5X:=cutIndex n5Z n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg:Cf n5R n5T n5E n5t 0 2 6 n5X:=hh3 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5w:Code:=K 17 0x1d264 512 455 [0xe77e8927b0560a843f4d]
def n5d1:=F Wd 317 (Y n5w 333 512 [0x26e9c])
def n5x1:=(B n5d1)
def n5d2:=F Wd 317 (Y n5w 333 512 [0x27abf4])
def n5x2:=(B n5d2)
def n5d3:=F Wd 317 ((U 256 64 [0xe7c1a1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 4:=by
  have f1:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 0) rfl rfl
  have q1:L n5T 1 n5d1:=(f1 n5d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n5d1.length:=by decide +kernel
  have f2:=S n5cfg (nx:=n5x1) q1 e1 rfl
  have q2:L n5T 2 n5d2:=(f2 n5d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = n5d2.length:=by decide +kernel
  have f3:=S n5cfg (nx:=n5x2) q2 e2 rfl
  have q3:L n5T 3 n5d3:=(f3 n5d3 (U 4 256 [0x93]) (by decide +kernel))
  exact hh5 n5B q3 (by decide +kernel)
def n6T:=0x6606660666066606
def n6R:List Nat:=[0,1,2,3]
def n6E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,5,13)]
theorem n6B:Bp n6T n6R n6E:=by decide +kernel
def n6z0:List SliceD:=[(0xf0f0,4,[0,1,3],false)]
def n6Z:List SliceD:=n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok:hh0 n6R n6T n6Z :=
  (show hh0 n6R n6T n6z0 from zCons (mkMap (m:=0x6142) n4B n4L (by decide +kernel)) (zNil))
def n6C:=(BC (JC 16 1 0x0))
def n6X:=cutIndex n6Z n6C
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,2,9,10,13,14],[0,3,4,5,6,7,8,11,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg:Cf n6R n6T n6E n6t 1 6 10 n6X:=hh3 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6w:Code:=K 9 0x1c4 512 455 [0xc150d360ee7]
def n6d4:=F Wd 317 (Y n6w 333 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 5:=by
  have f4:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 3) rfl rfl
  have q4:L n6T 4 n6d4:=(f4 n6d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n6B q4 (by decide +kernel)
def n7T:=0x2626262626262626
def n7R:List Nat:=[0,1,2]
def n7E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n7B:Bp n7T n7R n7E:=by decide +kernel
def n7Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok:hh0 n7R n7T n7Z :=
  zNil
def n7C:=(BC [])
def n7X:=cutIndex n7Z n7C
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[]],[1,2,5],[0,3,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp:TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg:Cf n7R n7T n7E n7t 0 3 5 n7X:=hh3 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7w:Code:=K 23 0x7c9868 512 455 [0x73b4d70892b0929ac19ecf9faa1]
def n7d1:=F Wd 317 (Y n7w 333 512 [0x2f707])
def n7x1:=(B n7d1)
def n7d2:=F Wd 317 (Y n7w 333 512 [0x934dcc9bc8b])
def n7x2:=(B n7d2)
def n7d3:=F Wd 317 ((U 256 64 [0xe7c1a1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L:Lo n7R n7T 4:=by
  have f1:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 0) rfl rfl
  have q1:L n7T 1 n7d1:=(f1 n7d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n7d1.length:=by decide +kernel
  have f2:=S n7cfg (nx:=n7x1) q1 e1 rfl
  have q2:L n7T 2 n7d2:=(f2 n7d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = n7d2.length:=by decide +kernel
  have f3:=S n7cfg (nx:=n7x2) q2 e2 rfl
  have q3:L n7T 3 n7d3:=(f3 n7d3 (U 4 256 [0x27]) (by decide +kernel))
  exact hh5 n7B q3 (by decide +kernel)
def n8T:=0x2600260026002600
def n8R:List Nat:=[0,1,2,3]
def n8E:List (Nat × Nat × Nat):=[(0,8,9),(1,8,10),(2,10,14),(3,1,9)]
theorem n8B:Bp n8T n8R n8E:=by decide +kernel
def n8z0:List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n8Z:List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok:hh0 n8R n8T n8Z :=
  (show hh0 n8R n8T n8z0 from zCons (mkMap (m:=0x6042) n4B n4L (by decide +kernel)) (zNil))
def n8C:=(BC (JC 16 5 0x4714414314010))
def n8X:=cutIndex n8Z n8C
def n8t:Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[9,10,13],[0,1,2,3,4,5,6,7,8,11,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp:TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg:Cf n8R n8T n8E n8t 5 3 13 n8X:=hh3 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8w:Code:=K 9 0x1c4 512 455 [0xc150d360ee7]
def n8d4:=F Wd 317 (Y n8w 333 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 5:=by
  have f4:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 3) rfl rfl
  have q4:L n8T 4 n8d4:=(f4 n8d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh5 n8B q4 (by decide +kernel)
def n9T:=0x26002600260026
def n9R:List Nat:=[0,1,2,3]
def n9E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n9B:Bp n9T n9R n9E:=by decide +kernel
def n9z0:List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n9Z:List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:hh0 n9R n9T n9Z :=
  (show hh0 n9R n9T n9z0 from zCons (mkMap (m:=0x6042) n5B n5L (by decide +kernel)) (zNil))
def n9C:=(BC (JC 16 5 0x4614514214110))
def n9X:=cutIndex n9Z n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,2,5],[0,3,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg:Cf n9R n9T n9E n9t 5 3 13 n9X:=hh3 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9w:Code:=K 9 0x1c4 512 455 [0xc150d360ee7]
def n9d4:=F Wd 317 (Y n9w 333 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 5:=by
  have f4:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 3) rfl rfl
  have q4:L n9T 4 n9d4:=(f4 n9d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh5 n9B q4 (by decide +kernel)
def n10T:=0x2626002626260026
def n10R:List Nat:=[0,1,2,3,4]
def n10E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9),(4,9,25)]
theorem n10B:Bp n10T n10R n10E:=by decide +kernel
def n10z0:List SliceD:=[(0xf0f0f0f,5,[0,1,3,4],false)]
def n10Z:List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok:hh0 n10R n10T n10Z :=
  (show hh0 n10R n10T n10z0 from zCons (mkMap (m:=0x86042) n6B n6L (by decide +kernel)) (zNil))
def n10C:=(BC (JC 16 4 0x69168106a1))
def n10X:=cutIndex n10Z n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,2,5,17,18,21,25,26,29],[0,3,4,6,7,9,10,13,16,19,20,22,23,24,27,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp:TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg:Cf n10R n10T n10E n10t 4 9 16 n10X:=hh3 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10w:Code:=K 11 0x724 512 455 [0x20ee760a869b13]
def n10d5:=F Wd 317 (Y n10w 333 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L:Lo n10R n10T 6:=by
  have f5:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 4) rfl rfl
  have q5:L n10T 5 n10d5:=(f5 n10d5 (U 4 256 [0xe555]) (by decide +kernel))
  exact hh5 n10B q5 (by decide +kernel)
def n11T:=0xdcf8dcf8dcf8dcf8
def n11R:List Nat:=[0,1,2,3]
def n11E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
theorem n11B:Bp n11T n11R n11E:=by decide +kernel
def n11Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:hh0 n11R n11T n11Z :=
  zNil
def n11C:=(BC [])
def n11X:=cutIndex n11Z n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[3,4,5,6,7,10,11,12,14,15],[0,1,2,8,9,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 0 10 6 n11X:=hh3 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11w:Code:=K 9 0x1c4 512 455 [0xc150d360ee7]
def n11d4:=F Wd 317 (Y n11w 333 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 5:=by
  have f4:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 3) rfl rfl
  have q4:L n11T 4 n11d4:=(f4 n11d4 (U 2 512 []) (by decide +kernel))
  exact hh5 n11B q4 (by decide +kernel)
def n12T:=0x8c0c8c0c8c0c8c0c
def n12R:List Nat:=[0,1,2,3]
def n12E:List (Nat × Nat × Nat):=[(0,14,15),(1,0,2),(2,2,6),(3,7,15)]
theorem n12B:Bp n12T n12R n12E:=by decide +kernel
theorem n12L:Lo n12R n12T 3:=lowCount n12B (by decide)
def n13T:=0x80c004c080c004c
def n13R:List Nat:=[0,1,2,3,4]
def n13E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,3,7),(3,2,10),(4,6,22)]
theorem n13B:Bp n13T n13R n13E:=by decide +kernel
def n13z0:List SliceD:=[(0xcccccccc,5,[0,2,3,4],true)]
def n13Z:List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok:hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x86412) n11B n11L (by decide +kernel)) (zNil))
def n13C:=(BC (JC 16 1 0x0))
def n13X:=cutIndex n13Z n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[2,3,6,18,19,27],[0,1,4,5,7,8,10,11,14,16,17,22,23,25,26,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 1 6 16 n13X:=hh3 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13w:Code:=K 11 0x724 512 455 [0x20ee760a869b13]
def n13d5:=F Wd 317 (Y n13w 333 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 6:=by
  have f5:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 4) rfl rfl
  have q5:L n13T 5 n13d5:=(f5 n13d5 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n13B q5 (by decide +kernel)
def n14T:=0xd8d8d8d8d8d8d8d8
def n14R:List Nat:=[0,1,2]
def n14E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n14B:Bp n14T n14R n14E:=by decide +kernel
def n14Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok:hh0 n14R n14T n14Z :=
  zNil
def n14C:=(BC [])
def n14X:=cutIndex n14Z n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[3,4,6,7],[0,1,2,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp:TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg:Cf n14R n14T n14E n14t 0 4 4 n14X:=hh3 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14d2:=F Wd 317 ((U 256 64 [0xe7c1a1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L:Lo n14R n14T 3:=by
  have f2:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 1) rfl rfl
  have q2:L n14T 2 n14d2:=(f2 n14d2 (U 2 512 []) (by decide +kernel))
  exact hh5 n14B q2 (by decide +kernel)
def n15T:=0xd8f8d8f8d8f8d8f8
def n15R:List Nat:=[0,1,2,3]
def n15E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem n15B:Bp n15T n15R n15E:=by decide +kernel
def n15Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok:hh0 n15R n15T n15Z :=
  zNil
def n15C:=(BC [])
def n15X:=cutIndex n15Z n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[3,4,5,6,7,11,12,14,15],[0,1,2,8,9,10,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp:TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg:Cf n15R n15T n15E n15t 0 9 7 n15X:=hh3 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15w:Code:=K 9 0x1c4 512 455 [0xc150d360ee7]
def n15d3:=F Wd 317 (Y n15w 333 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L:Lo n15R n15T 4:=by
  have f3:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 2) rfl rfl
  have q3:L n15T 3 n15d3:=(f3 n15d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n15B q3 (by decide +kernel)
def n16T:=0xddc8ff88ddc8ff88
def n16R:List Nat:=[0,1,2,3,4]
def n16E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,18,22),(3,0,8),(4,6,22)]
theorem n16B:Bp n16T n16R n16E:=by decide +kernel
def n16z0:List SliceD:=[(0xf0f0f0f0,5,[0,1,3,4],false)]
def n16Z:List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok:hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x86142) n11B n11L (by decide +kernel)) (zNil))
def n16C:=(BC (JC 16 1 0x0))
def n16X:=cutIndex n16Z n16C
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[3,7,8,9,10,12,13,14,19,22,23,24,26,27,28,31],[0,1,2,4,5,6,16,17,18,20,21,25,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp:TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg:Cf n16R n16T n16E n16t 1 16 13 n16X:=hh3 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16w:Code:=K 11 0x724 512 455 [0x20ee760a869b13]
def n16d5:=F Wd 317 (Y n16w 333 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L:Lo n16R n16T 6:=by
  have f5:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 4) rfl rfl
  have q5:L n16T 5 n16d5:=(f5 n16d5 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n16B q5 (by decide +kernel)
def n17T:=0xf8a8f8a8f8a8f8a8
def n17R:List Nat:=[0,1,2,3]
def n17E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
theorem n17B:Bp n17T n17R n17E:=by decide +kernel
def n17Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:hh0 n17R n17T n17Z :=
  zNil
def n17C:=(BC [])
def n17X:=cutIndex n17Z n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[3,5,7,11,12,13,14,15],[0,1,2,4,6,8,9,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 0 8 8 n17X:=hh3 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17w:Code:=K 9 0x1c4 512 455 [0xc150d360ee7]
def n17d3:=F Wd 317 (Y n17w 333 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 4:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3:L n17T 3 n17d3:=(f3 n17d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n17B q3 (by decide +kernel)
def n18T:=0xfdf8fdf8fdf8fdf8
def n18R:List Nat:=[0,1,2,3]
def n18E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n18B:Bp n18T n18R n18E:=by decide +kernel
def n18Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok:hh0 n18R n18T n18Z :=
  zNil
def n18C:=(BC [])
def n18X:=cutIndex n18Z n18C
def n18t:Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[3,4,5,6,7,8,10,11,12,13,14,15],[0,1,2,9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp:TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg:Cf n18R n18T n18E n18t 0 12 4 n18X:=hh3 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18w:Code:=K 9 0x1c4 512 455 [0xc150d360ee7]
def n18d3:=F Wd 317 (Y n18w 333 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L:Lo n18R n18T 4:=by
  have f3:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 2) rfl rfl
  have q3:L n18T 3 n18d3:=(f3 n18d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n18B q3 (by decide +kernel)
def n19T:=0xfdf8ffa8fdf8ffa8
def n19R:List Nat:=[0,1,2,3,4]
def n19E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,4,20)]
theorem n19B:Bp n19T n19R n19E:=by decide +kernel
def n19z0:List SliceD:=[(0x33333333,5,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
def n19Z:List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok:hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x86402) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n18B n18L (by decide +kernel)) (zNil)))))
def n19C:=(BC (JC 32 4 0x86100))
def n19X:=cutIndex n19Z n19C
def n19t:Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[[]],[3,5,7,8,9,10,12,14,19,20,21,22,24,26,27,29],[0,1,2,4,6,16,17,18,25])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp:TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg:Cf n19R n19T n19E n19t 4 16 9 n19X:=hh3 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19w:Code:=K 61 0x1cf85477264f1324 512 455 [0x41e2616a6d027d0519c3e1ae760bb19c994c178803f0f87435418944620fd7b0ad433d]
def n19d3:=F Wd 317 (Y n19w 333 512 [0x12bd5beb14])
def n19x3:=(B n19d3)
def n19d4:=F Wd 317 (Y n19w 333 512 [0x2eaf56bf549aff62d7cb66b8ae94d05eef88f40f98583e6260f99183cb9943f58107ccf41f32fd])
def n19x4:=(B n19d4)
def n19d5:=F Wd 317 (Y n19w 333 512 [0x5fa96ba9a79775f48f40f9e9583e7a660f99287cf4083e7a060f9e8e83e7a7d])
def n19x5:=(B n19d5)
def n19d6:=F Wd 317 (Y n19w 333 512 [0x17cf4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L:Lo n19R n19T 7:=by
  have f3:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 2) rfl rfl
  have q3:L n19T 3 n19d3:=(f3 n19d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n19d3.length:=by decide +kernel
  have f4:=S n19cfg (nx:=n19x3) q3 e3 rfl
  have q4:L n19T 4 n19d4:=(f4 n19d4 (U 8 170 [0x2c160]) (by decide +kernel))
  have e4:15 = n19d4.length:=by decide +kernel
  have f5:=S n19cfg (nx:=n19x4) q4 e4 rfl
  have q5:L n19T 5 n19d5:=(f5 n19d5 (U 32 102 [0x60864001541889b2480e25a0111b80f21cb0000c501182]) (by decide +kernel))
  have e5:11 = n19d5.length:=by decide +kernel
  have f6:=S n19cfg (nx:=n19x5) q5 e5 rfl
  have q6:L n19T 6 n19d6:=(f6 n19d6 (U 16 128 [0x5323712131d100000000000e00922a34c316b1080000]) (by decide +kernel))
  exact hh5 n19B q6 (by decide +kernel)
def n20T:=0x7c7c7c7c7c7c7c7c
def n20R:List Nat:=[0,1,2]
def n20E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem n20B:Bp n20T n20R n20E:=by decide +kernel
def n20Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok:hh0 n20R n20T n20Z :=
  zNil
def n20C:=(BC [])
def n20X:=cutIndex n20Z n20C
def n20t:Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[[],[1]],[2,3,4,5,6],[0,1,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp:TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg:Cf n20R n20T n20E n20t 0 5 3 n20X:=hh3 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20w:Code:=K 15 0x7914 512 455 [0x50a24fa4b73b069b3d]
def n20d1:=F Wd 317 ((U 256 64 [0xe789]).take 2)
def n20x1:=(B n20d1)
def n20d2:=F Wd 317 (Y n20w 333 512 [0xb5863])
def n20x2:=(B n20d2)
def n20d3:=F Wd 317 ((U 256 64 [0xe7c1a1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L:Lo n20R n20T 4:=by
  have f1:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 0) rfl rfl
  have q1:L n20T 1 n20d1:=(f1 n20d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n20d1.length:=by decide +kernel
  have f2:=S n20cfg (nx:=n20x1) q1 e1 rfl
  have q2:L n20T 2 n20d2:=(f2 n20d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = n20d2.length:=by decide +kernel
  have f3:=S n20cfg (nx:=n20x2) q2 e2 rfl
  have q3:L n20T 3 n20d3:=(f3 n20d3 (U 4 256 [0xb1]) (by decide +kernel))
  exact hh5 n20B q3 (by decide +kernel)
def n21T:=0x2828282828282828
def n21R:List Nat:=[0,1,2]
def n21E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem n21B:Bp n21T n21R n21E:=by decide +kernel
def n21Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok:hh0 n21R n21T n21Z :=
  zNil
def n21C:=(BC [])
def n21X:=cutIndex n21Z n21C
def n21t:Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp:TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg:Cf n21R n21T n21E n21t 0 2 6 n21X:=hh3 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21w:Code:=K 17 0x1d264 512 455 [0xa1488ce7ae7609f43f4d]
def n21d1:=F Wd 317 (Y n21w 333 512 [0x36a9c])
def n21x1:=(B n21d1)
def n21d2:=F Wd 317 (Y n21w 333 512 [0x27abbc])
def n21x2:=(B n21d2)
def n21d3:=F Wd 317 ((U 256 64 [0xe7c1a1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L:Lo n21R n21T 4:=by
  have f1:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 0) rfl rfl
  have q1:L n21T 1 n21d1:=(f1 n21d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n21d1.length:=by decide +kernel
  have f2:=S n21cfg (nx:=n21x1) q1 e1 rfl
  have q2:L n21T 2 n21d2:=(f2 n21d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = n21d2.length:=by decide +kernel
  have f3:=S n21cfg (nx:=n21x2) q2 e2 rfl
  have q3:L n21T 3 n21d3:=(f3 n21d3 (U 4 256 [0x39]) (by decide +kernel))
  exact hh5 n21B q3 (by decide +kernel)
def n22T:=0x287c287c287c287c
def n22R:List Nat:=[0,1,2,3]
def n22E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
theorem n22B:Bp n22T n22R n22E:=by decide +kernel
def n22z0:List SliceD:=[(0xcccc,3,[0,2,3],true),(0xf0f0,3,[0,1,3],true),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],false)]
def n22Z:List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok:hh0 n22R n22T n22Z :=
  (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x6412) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x642) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n21B n21L (by decide +kernel)) (zNil)))))
def n22C:=(BC (JC 32 7 0x11c5990e480104710))
def n22X:=cutIndex n22Z n22C
def n22t:Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[[],[1]],[2,3,4,5,6,11,13],[0,1,7,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp:TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg:Cf n22R n22T n22E n22t 7 7 9 n22X:=hh3 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22w:Code:=K 19 0x764a4 512 455 [0x142b8449f496c19ed360ee7]
def n22d3:=F Wd 317 ((U 512 56 [0x83b9d4289]).take 4)
def n22x3:=(B n22d3)
def n22d4:=F Wd 317 (Y n22w 333 512 [0x3177e62f9cc5e3])
def n22x4:=(B n22d4)
def n22d5:=F Wd 317 (Y n22w 333 512 [0x62f])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L:Lo n22R n22T 6:=by
  have f3:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 2) rfl rfl
  have q3:L n22T 3 n22d3:=(f3 n22d3 (U 8 170 [0x5]) (by decide +kernel))
  have e3:1 = n22d3.length:=by decide +kernel
  have f4:=S n22cfg (nx:=n22x3) q3 e3 rfl
  have q4:L n22T 4 n22d4:=(f4 n22d4 (U 16 128 [0x3201684]) (by decide +kernel))
  have e4:3 = n22d4.length:=by decide +kernel
  have f5:=S n22cfg (nx:=n22x4) q4 e4 rfl
  have q5:L n22T 5 n22d5:=(f5 n22d5 (U 16 128 [0x3439000100a44b7338]) (by decide +kernel))
  exact hh5 n22B q5 (by decide +kernel)
def n23T:=0x287c007c287c007c
def n23R:List Nat:=[0,1,2,3,4]
def n23E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,2,10),(4,11,27)]
theorem n23B:Bp n23T n23R n23E:=by decide +kernel
def n23z0:List SliceD:=[(0xffff0000,6,[0,1,2,3],false)]
def n23Z:List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok:hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x18642) n22B n22L (by decide +kernel)) (zNil))
def n23C:=(IC 16 (BC (JC 16 16 0x4614514416316216116014314214114012312212112010)) (BC (JC 16 9 0x6b16a1691681671661651641471)))
def n23X:=cutIndex n23Z n23C
def n23t:Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[2,3,4,5,6,18,19,20,21,22,27,29],[0,1,7,10,11,12,13,14,16,17,23,25,26,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp:TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg:Cf n23R n23T n23E n23t 25 12 16 n23X:=hh3 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23w:Code:=K 11 0x724 512 455 [0x20ee760a869b13]
def n23d6:=F Wd 317 (Y n23w 333 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L:Lo n23R n23T 7:=by
  have f6:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 5) rfl rfl
  have q6:L n23T 6 n23d6:=(f6 n23d6 (U 32 102 [0x317b5400002939460f734000000062d4941cc520c41]) (by decide +kernel))
  exact hh5 n23B q6 (by decide +kernel)
def n24T:=0xc5c0c5c0c5c0c5c
def n24R:List Nat:=[0,1,2,3]
def n24E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,4,12)]
theorem n24B:Bp n24T n24R n24E:=by decide +kernel
def n24z0:List SliceD:=[(0x5555,3,[1,2,3],false)]
def n24Z:List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok:hh0 n24R n24T n24Z :=
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n24C:=(BC (JC 16 1 0x0))
def n24X:=cutIndex n24Z n24C
def n24t:Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[2,3,4,6,10,11],[0,1,5,7,8,9,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp:TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg:Cf n24R n24T n24E n24t 1 6 10 n24X:=hh3 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24w:Code:=K 9 0x1c4 512 455 [0xc150d360ee7]
def n24d3:=F Wd 317 (Y n24w 333 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L:Lo n24R n24T 4:=by
  have f3:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 2) rfl rfl
  have q3:L n24T 3 n24d3:=(f3 n24d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n24B q3 (by decide +kernel)
def n25T:=0x5c005c005c005c
def n25R:List Nat:=[0,1,2,3]
def n25E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,2,10)]
theorem n25B:Bp n25T n25R n25E:=by decide +kernel
def n25Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok:hh0 n25R n25T n25Z :=
  zNil
def n25C:=(BC [])
def n25X:=cutIndex n25Z n25C
def n25t:Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[2,3,4,6],[0,1,5,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp:TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg:Cf n25R n25T n25E n25t 0 4 12 n25X:=hh3 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25w:Code:=K 9 0x1c4 512 455 [0xc150d360ee7]
def n25d3:=F Wd 317 (Y n25w 333 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L:Lo n25R n25T 4:=by
  have f3:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 2) rfl rfl
  have q3:L n25T 3 n25d3:=(f3 n25d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n25B q3 (by decide +kernel)
def n26T:=0x80c005c080c005c
def n26R:List Nat:=[0,1,2,3,4]
def n26E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,2,10),(4,4,20)]
theorem n26B:Bp n26T n26R n26E:=by decide +kernel
def n26z0:List SliceD:=[(0x55555555,4,[1,2,3,4],false),(0xcccccccc,5,[0,2,3,4],true),(0xff00ff,4,[0,1,2,4],false),(0xffff,4,[0,1,2,3],false)]
def n26Z:List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok:hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x86420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n25B n25L (by decide +kernel)) (zNil)))))
def n26C:=(BC (JC 32 4 0x86008))
def n26X:=cutIndex n26Z n26C
def n26t:Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[[],[3,2,1,0,1,2,3]],[2,3,4,6,18,19,27],[0,1,5,7,10,11,12,14,16,17,20,22,23,25,26,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp:TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg:Cf n26R n26T n26E n26t 4 7 16 n26X:=hh3 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26w:Code:=K 41 0x1dc89d91724 512 455 [0x1077e864241060c4d422407d36813f9eb9e51105e2268312]
def n26d3:=F Wd 317 (Y n26w 333 512 [0xf3d5ae78b])
def n26x3:=(B n26d3)
def n26d4:=F Wd 317 (Y n26w 333 512 [0x6f94157c242a0e35fd9e579e6d7866b5e192d5e7b6])
def n26x4:=(B n26d4)
def n26d5:=F Wd 317 (Y n26w 333 512 [0x1e2c282158f35fdc32af8795f0cb6af8676])
def n26x5:=(B n26d5)
def n26d6:=F Wd 317 (Y n26w 333 512 [0x1be19])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L:Lo n26R n26T 7:=by
  have f3:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 2) rfl rfl
  have q3:L n26T 3 n26d3:=(f3 n26d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n26d3.length:=by decide +kernel
  have f4:=S n26cfg (nx:=n26x3) q3 e3 rfl
  have q4:L n26T 4 n26d4:=(f4 n26d4 (U 8 170 [0x5f2c]) (by decide +kernel))
  have e4:8 = n26d4.length:=by decide +kernel
  have f5:=S n26cfg (nx:=n26x4) q4 e4 rfl
  have q5:L n26T 5 n26d5:=(f5 n26d5 (U 32 102 [0x4c24b825120903a588000eb01240]) (by decide +kernel))
  have e5:7 = n26d5.length:=by decide +kernel
  have f6:=S n26cfg (nx:=n26x5) q5 e5 rfl
  have q6:L n26T 6 n26d6:=(f6 n26d6 (U 16 128 [0x23f324e235930000000006000021a13181b1710000]) (by decide +kernel))
  exact hh5 n26B q6 (by decide +kernel)
def n27T:=0x5c7c5c7c5c7c5c7c
def n27R:List Nat:=[0,1,2,3]
def n27E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,5,13)]
theorem n27B:Bp n27T n27R n27E:=by decide +kernel
def n27z0:List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n27Z:List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok:hh0 n27R n27T n27Z :=
  (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x6421) n7B n7L (by decide +kernel)) (zNil))
def n27C:=(BC (JC 16 5 0x4614414314110))
def n27X:=cutIndex n27Z n27C
def n27t:Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[2,3,4,5,6,10,11,12,14],[0,1,7,8,9,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp:TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg:Cf n27R n27T n27E n27t 5 9 7 n27X:=hh3 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27w:Code:=K 9 0x1c4 512 455 [0xc150d360ee7]
def n27d4:=F Wd 317 (Y n27w 333 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L:Lo n27R n27T 5:=by
  have f4:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 3) rfl rfl
  have q4:L n27T 4 n27d4:=(f4 n27d4 (U 8 170 [0x8d1000]) (by decide +kernel))
  exact hh5 n27B q4 (by decide +kernel)
def n28T:=0xc7c0c7c0c7c0c7c
def n28R:List Nat:=[0,1,2,3]
def n28E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,4,12)]
theorem n28B:Bp n28T n28R n28E:=by decide +kernel
def n28z0:List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n28Z:List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok:hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x6421) n7B n7L (by decide +kernel)) (zNil))
def n28C:=(BC (JC 16 3 0x4614410))
def n28X:=cutIndex n28Z n28C
def n28t:Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[2,3,4,5,6,10,11],[0,1,7,8,9,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp:TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg:Cf n28R n28T n28E n28t 3 7 9 n28X:=hh3 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28w:Code:=K 9 0x1c4 512 455 [0xc150d360ee7]
def n28d4:=F Wd 317 (Y n28w 333 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L:Lo n28R n28T 5:=by
  have f4:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 3) rfl rfl
  have q4:L n28T 4 n28d4:=(f4 n28d4 (U 4 256 [0x9000]) (by decide +kernel))
  exact hh5 n28B q4 (by decide +kernel)
def n29T:=0xc7c5c7c0c7c5c7c
def n29R:List Nat:=[0,1,2,3,4]
def n29E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,5,13),(4,12,28)]
theorem n29B:Bp n29T n29R n29E:=by decide +kernel
def n29z0:List SliceD:=[(0x55555555,4,[1,2,3,4],false),(0xaaaa,4,[1,2,3],false),(0xf0f0f0f0,4,[0,1,3,4],true),(0xff,4,[0,1,2],false),(0xffff,5,[0,1,2,3],false),(0xffff0000,5,[0,1,2,3],false)]
def n29Z:List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok:hh0 n29R n29T n29Z :=
  (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x86420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x642) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n28B n28L (by decide +kernel)) (zNil)))))))
def n29C:=(BC (JC 64 13 0x11896aa58a1040a4801aa1688604385021))
def n29X:=cutIndex n29Z n29C
def n29t:Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[[]],[2,3,4,5,6,10,11,12,14,18,19,20,21,22,26,27],[0,1,7,8,9,13,15,16,17,23,24,25,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp:TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg:Cf n29R n29T n29E n29t 13 16 16 n29X:=hh3 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29w:Code:=K 21 0x1c9b14 512 455 [0x44dcec183a847619a6cf57091]
def n29h:Code:=K 27 0x7f09864 16 1024 [0x31cb9740d2a865]
def n29d5:=F Wd 317 (Y n29w 333 512 [0x3cbb1a72e84e5dda9ddca])
def n29x5:=(B n29d5)
def n29d6:=F Wd 317 (Y n29w 333 512 [0xf2ee])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L:Lo n29R n29T 7:=by
  have f5:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 4) rfl rfl
  have q5:L n29T 5 n29d5:=(f5 n29d5 (U 16 128 [0x7070880715b44bc84b3a]) (by decide +kernel))
  have e5:4 = n29d5.length:=by decide +kernel
  have f6:=S n29cfg (nx:=n29x5) q5 e5 rfl
  have q6:L n29T 6 n29d6:=(f6 n29d6 (Y n29h 13 32 [0x2dd55baaa69e5b2aedb38d281ab75820904798820]) (by decide +kernel))
  exact hh5 n29B q6 (by decide +kernel)
def n30T:=0x828000008280000
def n30R:List Nat:=[0,1,2,3,4]
def n30E:List (Nat × Nat × Nat):=[(0,18,19),(1,17,19),(2,17,21),(3,21,29),(4,3,19)]
theorem n30B:Bp n30T n30R n30E:=by decide +kernel
def n30z0:List SliceD:=[(0xaaaaaaaa,5,[1,2,3,4],false)]
def n30Z:List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok:hh0 n30R n30T n30Z :=
  (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x86421) n8B n8L (by decide +kernel)) (zNil))
def n30C:=(BC (JC 16 11 0x6b16816716414614416316014314110))
def n30X:=cutIndex n30Z n30C
def n30t:Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[],[19,21,27],[0,1,2,3,4,5,6,11,17,18,20,23,25,26,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp:TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg:Cf n30R n30T n30E n30t 11 3 16 n30X:=hh3 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30w:Code:=K 11 0x724 512 455 [0x20ee760a869b13]
def n30d5:=F Wd 317 (Y n30w 333 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L:Lo n30R n30T 6:=by
  have f5:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 4) rfl rfl
  have q5:L n30T 5 n30d5:=(f5 n30d5 (U 16 128 [0xa98765432100000000000]) (by decide +kernel))
  exact hh5 n30B q5 (by decide +kernel)
def n31T:=0x5c7c00005c7c
def n31R:List Nat:=[0,1,2,3,4]
def n31E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,5,13),(4,2,18)]
theorem n31B:Bp n31T n31R n31E:=by decide +kernel
def n31z0:List SliceD:=[(0xaaaaaaaa,5,[1,2,3,4],false)]
def n31Z:List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok:hh0 n31R n31T n31Z :=
  (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0x86421) n9B n9L (by decide +kernel)) (zNil))
def n31C:=(BC (JC 16 11 0x6a16916616514614416216114314110))
def n31X:=cutIndex n31Z n31C
def n31t:Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[2,3,4,5,6,10,11,12,14],[0,1,7,8,9,13,15,18,19,20,21,22,26,27,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp:TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg:Cf n31R n31T n31E n31t 11 9 16 n31X:=hh3 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31w:Code:=K 11 0x724 512 455 [0x20ee760a869b13]
def n31d5:=F Wd 317 (Y n31w 333 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L:Lo n31R n31T 6:=by
  have f5:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 4) rfl rfl
  have q5:L n31T 5 n31d5:=(f5 n31d5 (U 16 128 [0xa987654321000000]) (by decide +kernel))
  exact hh5 n31B q5 (by decide +kernel)
def n32T:=0x8280c7c08280c7c
def n32R:List Nat:=[0,1,2,3,4]
def n32E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,4,12),(4,2,18)]
theorem n32B:Bp n32T n32R n32E:=by decide +kernel
def n32z0:List SliceD:=[(0xff00ff,6,[0,1,2,4],false)]
def n32Z:List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok:hh0 n32R n32T n32Z :=
  (show hh0 n32R n32T n32z0 from zCons (mkMap (m:=0x80642) n22B n22L (by decide +kernel)) (zNil))
def n32C:=(IC 16 (BC (JC 16 16 0x4614514416216014314214114012312212112010631611)) (BC (JC 16 9 0x6b16a1691681671661651641471)))
def n32X:=cutIndex n32Z n32C
def n32t:Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[2,3,4,5,6,10,11,19,21,27],[0,1,7,8,9,12,13,14,15,17,18,20,22,23,25,26])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp:TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg:Cf n32R n32T n32E n32t 25 10 16 n32X:=hh3 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32w:Code:=K 11 0x724 512 455 [0x20ee760a869b13]
def n32h:Code:=K 51 0x7e4c9c993c4c8 32 819 [0x2939460f7358b525073148308338bdaa2]
def n32d6:=F Wd 317 (Y n32w 333 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L:Lo n32R n32T 7:=by
  have f6:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 5) rfl rfl
  have q6:L n32T 6 n32d6:=(f6 n32d6 (Y n32h 25 32 [0x103298840fdfbcf0dd79c76b7bad5b0acbcd38c3f5d]) (by decide +kernel))
  exact hh5 n32B q6 (by decide +kernel)
def n33T:=0x8280c7c00005c7c
def n33R:List Nat:=[0,1,2,3,4,5]
def n33E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,5,13),(4,2,18),(5,12,44)]
theorem n33B:Bp n33T n33R n33E:=by decide +kernel
def n33z0:List SliceD:=[(0x5555555555555555,5,[1,2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4,5],false),(0x3333333333333333,6,[0,2,3,4,5],false),(0xcccccccccccccccc,6,[0,2,3,4,5],true),(0xf000f000f000f,3,[0,1,4,5],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],true),(0xff00ff00ff00ff,7,[0,1,2,4,5],false),(0xff00ff00ff00ff00,7,[0,1,2,4,5],false)]
def n33z1:List SliceD:=[(0xffff0000ffff,7,[0,1,2,3,5],false),(0xffff0000ffff0000,6,[0,1,2,3,5],false),(0xffffffff,6,[0,1,2,3,4],false),(0xffffffff00000000,7,[0,1,2,3,4],false)]
def n33Z:List SliceD:=(n33z0 ++ n33z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok:hh0 n33R n33T n33Z :=
  (zAppend (show hh0 n33R n33T n33z0 from zCons (mkMap (m:=0xa86420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0xa86421) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0xa86402) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0xa86412) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x860042) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0xa86142) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0xa80642) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0xa81642) n26B n26L (by decide +kernel)) (zNil))))))))) (show hh0 n33R n33T n33z1 from zCons (mkMap (m:=0xa08642) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0xa18642) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0xa8642) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x1a8642) n32B n32L (by decide +kernel)) (zNil))))))
def n33C:=(IC 304 (IC 144 (IC 64 (IC 32 (IC 16 (BC (JC 64 16 0x82a606980a58e960a48e922a486920a63a98da5aa969a58a961a68)) (BC (JC 128 16 0x80c0c08211ea6314c3a986530aa6114b3a96652caa5914c1a9))) (IC 16 (BC (JC 128 16 0x20228124050908846a881556a212414c86c90d8a311a920544665c58)) (BC (JC 128 16 0x206240d4a9a48151034aa6a72c4e589890312aa26754c240a985cb0b12061555440caa882d55104a)))) (IC 32 (IC 16 (BC (JC 128 16 0x2322d2404881989203532406a748041699501d104940a28165020a039406241648209039)) (BC (JC 128 16 0x8120b5034606c914161224705a8cb491926932408769950dd21d143b287250e0a1b9))) (IC 16 (BC (JC 128 16 0x6520650b4595c90313a6a9240d569a24b4105a2082b505460acd53132aa6274c446a18595430ba)) (IC 16 (BC (JC 128 16 0x6a828c251998958b452b168b446d2aab51051134aa68a2d165a20904732a1441488259481542905a)) (BC (JC 128 16 0xae208446e5a449139692312416ab621956c43a842310c621cd4905a6a62cc45aa8b559)))))) (IC 80 (IC 32 (IC 16 (BC (JC 128 16 0xb12084411d6a3a8c7592362d42489890414aad208542d429a5cb511a469251a416a368c6d9)) (BC (JC 128 16 0x6921544364860ad10b12a216274c442a886090b9216242816880cd790aa21407443263d8c7b9))) (IC 16 (BC (JC 128 16 0x22625544c8a88985510c75a8d21b51366220d610aaa1645442d569a086d10b4aab321b55e42eabc8595410da)) (IC 16 (BC (JC 128 16 0x62225562876ab50dd20115a40229445248ac91352a2346255444eab089555115a436ab54ec0aabc8955132aa)) (BC (JC 128 16 0x6922555a886910c91435a226a9444ccea1a8b3392282b4c466048ad30912a61328645690c8a556919a))))) (IC 32 (IC 16 (BC (JC 128 16 0x2362748047688e491d9448e1554472aa88ed5511b2b12284451d6a348ad54915a663244d56918cb4115a)) (BC (JC 128 16 0x4340b48681090d01d21a0324043b4808729880a021c2238eb51a476a248ed50b3aa6923544705688daad3411da))) (IC 16 (BC (JC 128 16 0x42b30080c9023ad40204aad80551a26024a0415a83408481070ac989546098140b48505010dd2021b2)) (IC 16 (BC (JC 128 16 0xa820b55a406ab481558a0428d40b481156a2a8d0c3aa839351056aae0ad56c1aaa683954d06aa960e552c1aa)) (BC (JC 128 16 0xa640754c816a99025532032a740b550452a9502d52a03aa5409548816aa082558a05aad40655a80ea8111959102a))))))) (IC 144 (IC 64 (IC 32 (IC 16 (BC (JC 128 16 0xad8755450eaab611520435a40879480ccea1502d4249b240755e80eabd01959a05ab2408564812a8639558204a)) (BC (JC 128 16 0x6220554c876a990e15321ba8d2254d444aa950ed52a1caa543854a86ea950d92046da8a40b4d480e9a901943c9))) (IC 16 (BC (JC 128 16 0x438eb500872a823555540daa981b5451aa906ca1c15a834384870709060d8b12aad43651a40a9a88155321ca)) (BC (JC 128 16 0x4312831c29044b5218e136687088881510112a8d43b50f06348d143c282231a66120c021b2)))) (IC 32 (IC 16 (BC (JC 128 16 0xb2439566876ac90ed5721baae43655e876ab50ed40b12ab04385451caa0481521c70a2069255a86288da4953218a)) (BC (JC 128 16 0x4492c300caa206d40b55a8168b507060a0c1d98082871b6aaa12521c35a43879486ccea150ed5921b2))) (IC 16 (BC (JC 128 16 0xb2626548c4aabc81553b12aaa82b549036a160c3418147b48f060512d224188935d0eaaba11523c9)) (IC 16 (BC (JC 128 16 0x6882b555070a0882d5341c28222b54b070a02cc0c180626504d56a0daa13541c268838504d16a0da2159313a)) (BC (JC 128 16 0x80635500eaaa01554c02ab162254d056a861e123c15a4482b48d26c116522c9a188848f6512cb5415a)))))) (IC 80 (IC 32 (IC 16 (BC (JC 128 16 0x6663430d6a16cd1c2daae8054cac51d8a3b9ad44655a88e9118a239a144b55b00eab60194039)) (BC (JC 128 16 0xa38db566d22aba01957404282731566862ad5931aaa16ab4d300aa0da554034aa82695542d16a3a0194359))) (IC 16 (BC (JC 128 16 0x8169555d06a994cd6c1baad8364d306aa9a0dd5341b2a583754b06ca0d8c131a18eb55d00eab602141b9)) (IC 16 (BC (JC 128 16 0x602340caaa8216d5032b2478eb51a8f691e2ad5123daa2476562caa9123ad46a25ab144b544896a058c0b9)) (BC (JC 128 16 0x6886b50ed52a1d99d10435aa287950966aa1ad51435aa2667544ccaaa216d3211856ab50ad1699611543d9))))) (IC 32 (IC 16 (BC (JC 128 16 0xa187650ec6198c3b986730ed2aa11a554334aaad84755b08c9a6115554232847308c68a11d35435a)) (BC (JC 128 16 0x85630ae5a61d542b4aaad87755b0ec911aad432312aa87750c451482d5143baa28765430f2a048d0c3ba))) (IC 16 (BC (JC 128 16 0xa46954ced2aa99a5551b4aaa56864c0d2aa89a555446daa1695540d2a98da553431a28875451569aa2ad45355a)) (IC 16 (BC (JC 128 16 0x687364d2aac1a215834aa8e695514e69da553234aaa668648ce699a2122b94045754ad2aa95a215022ca)) (BC (JC 128 9 0x44598a83451eeac9aa147352a8a62ced4aaaa3ad30352a))))))))
def n33X:=cutIndex n33Z n33C
def n33t:Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[[]],[2,3,4,5,6,10,11,12,14,36,37,38,42,51,53,59],[0,1,7,8,13,15,18,19,21,27,32,33,39,44,46,49])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp:TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg:Cf n33R n33T n33E n33t 601 16 16 n33X:=hh3 n33B n33tp (hh1 _ _) (by decide +kernel)
def n33w:Code:=K 129 0x1f0df4a71278b2546ab85dc94aa764a70 512 455 [0xa19ec1e674d221fe4f3c8cad0783b82398c7186e12cfcc0961f0dc1107ca1c32f9ac4dcf3e9fd024c570cb35829187389a0b8502c2573272d0a2d142b3c1acb936a2466c63eb69bf41]
def n33h:Code:=K 1203 0x7fc2ba2786d915c992fe4c64e4c9c3d1276593e05ec8b9327c98c98fe25ee4c8992e278f79327264f9327264f264e4c9f9327264f264e4c9f264e4c9e4c9c993f264e4c9e4c9c993e4c9c993c9939323ff264c9c993c9939327c98c9c993c98a9e4d1593782f4592e4c9bc7e4c993931c93cd23c91ef24364fb8898cae4c9f3e4c9c993c9939327c993932793264f92549e992b279314 1024 409 [0x1d874dd1739cc70db86ddb36b5ab6a19765588611815e9795e1755d1735c56e5895e5715b565585553c4e5164550c421033e4f53c8eb3a8e7390dc364c5304bd2f0bb2b4aa27c98228840ce56902338c2228861181e06805fc7ddf2779d76eda76919d6398660d805fd725a1605755252d4450d42505374d9354bd2d4b12b4a528499214791c438ff3f4fc3b8e2380db344cb308b82d8b52c0ab2981f28c96254871d0711bc6c93e197f9f86a5a3685825f97d5c1695953b4e9324c1234811d3dcef398e5348cc31cb41e867158551384d771bd6f19e5f17b5dd4f468e93207c0523d725c8715c46c5e51045a67e2a5310b328a7102208587e1d4156c9122c4a008085204cd5982c07877759b02648e6bda6689765856a59d634b91b408f13c25909c1200cbe2cc8f1e06a1a03c0de426318b4cd103a0a21906317a1e849cd64cd851c801d81016c297a5d0700214e1180a00629426004517a1903b4831b4481182b0743f6598722c310ca559623b8a545424e1358a85349c0600b2322786a0e835fd7b9e377c90189d5751d272dbe6e9b66d59a665986499155d564c52a494f63d0da35cd5318c42dc7d1cc701b85f126347cdea785b46156b5454a4891f44d1141cfa30cc02bcac1604a0e0360c1e6769173f8ae184601321c2914e0f44b3ec4410c2288d464fcdd284570e4692e8b22780e84de054d3d450df65042414c9,0x3b0682f024041940c9164187dcf7294811c2501c34542318b5ae5bc9b0e82a5b56c5690f418f335097070932081905c160461479dc26819b63d5f49d1942901400e36e5ac6fc501509295c941e42404c9a0088d1ac0d891c16a949378593b0531fc1b000a9946388ae171758a8560b7b1c7719a56718d625344910d224885510434cbf03d645004f338cf0d40a2e42d0fa5494e529424e9364c92deb3e0d027491218661153e1ec5c14872020050b82392a499224791a4490e3f8fa3c8ea398de368d6328be2e8b22889a258761b8621083e0c82a09822058120380a007fdfb7e9f97d9f57d1f17c1ef7b5e4789dd76dd9]
def n33j:Code:=K 1271 0x7fa932c9e546e4c9e4c993f131c4dee4c89938d793272647a9939be4c9c993c9939327e4c9c993c9939327c99393279327264fe4c9c993c9939327c99393279327264fc99327264f264e4c9fe4c64e4c9c98e2c793467262f86e88f72647c993927264f264c9ff13263724e1eae24c97264f935c991c5f264e4c9e4c9c993f9327264f264c9e4989f8f1326d1713e16a1f1a638c78f9327264f1327c98c744 2048 372 [0x1462584a8870e81c43786c49e864ff1f835268cd09822fc5f4b81692ca4ec9d13226048c9011d1ee3bc730e51a4330638b40f419c2b05509c134ee1bd378678be17b2ee53c8d0e91901f00a23d392720e29c4363130f285a0830e8cfa2a29842c650a70800491021687a1f80a9b22242c4500851023352cc3e2cc11415c380ee758d809911c1100f96135e698d11762d459cb192e04e46c810f11e02f85988f0f01a83403c06e908c618b266440740a20c818c2f44e43c848e69931b016c231471001d8080293d2740e01382301401400614a09a1b8513d0640768838ab14a2786d87e0841f8480620c92aa584768a621c42880658c388b86b14e281452123846b0a81185344e01801600c1aa27434839069fd3dc78cef82c1201880e82e3aa750e91cb37c6e8db1b5334664cc19232255cab1312544947b0f41b435c6a8c61882dc3e8730e01b82f8494687ccf51e1368614b59512944888f91322241c7d0c31802bc560580940e01b0303cc7688b8fe15c1843004c4382902e83d29c06c0000404410c258fb8ac88ca313f1ba2842b8020a62e859069072278072133c054c9e9143290e4008df018915209050383241d82f03487ce79ca2a11262294804a11e220341360a81023145a6b8b796d2d8568879061e63504b8931040640b816022850f39c234066cc795f24e4648510120038cdc9ac0a86fc210924af1044a079,0x260922a2241342343f86b01a704d51491bd11c760a90b29451c4363148ad0ba154167b0e39c634a670c698926849086889110550820d317e0e807c4d88c590a00ce09f14467c3b0142e41683e4a894d2925049c9352624b3d63e06809d1222183344827c1703d8234949252424748c91121a3f47c8f11d23946e8d91aa320a407804c4b8950f03a87201001c0286545e8b91622844c8950ea1b43084107a0c4148250420540880d012003fe7ecfd1f93ec7d4fa1f13e07bcf69e43c4774ed9d93b074ce89ce39870cdc1b73666b4d59a832e654c41843025e8bc9782ea5d0b99712dc588af15c2b6564ac1552784e48b115218420818f91ea3c8758ea1ce3906e0d918a3045e8bc1762b45509f130228420334ac90119a3044488508a0740c804fe1f73e4778eb9bb34e690ce98e30c60cc017f2e45a0b015d2a452ca21432845049b93626a4bc9692c2564a4941262424788e10e1fe3f47e0ee1c43806d8d11963085c0b616a2c0558a6]
def n33g:Nat × PackedIx:=PX 128 34 16384 146 [0x6ad69d340b2eddcb957453a6e850ebd4f2174ea2443c78e9d850a346fffcd9b244959fa3450a10e1c4898b1420456ad02002041833e7c1023870000]
def n33d3:=F Wd 317 ((U 512 56 [0x13c9aa24f93d92439cf3e89a24f807]).take 13)
def n33x3:=(B n33d3)
def n33d4:=F Wd 317 (Y n33w 333 512 [0xe955c54153e04c8da3d8d428ea092d3e052866e81bdaab812101f5f38dd8695904576d2d73937f538dd105b536dec693a192f0036bcbe1468135fa7cc3a03d,0xc3bebeea05d41257bccfd94e374fd3d38a7be80d30ebeeae864b4f5037ed3d0c3bc1f561181213eea05d42257b72a104a0bd7884fa10235f5615b1421e2ab06d,0x4f62995abeb73dd5856c9d584ec9d5846eaab08c5413eeb15ebb29a69d868f9a692b230f2b57ceefbeea05ec480b20d7d41e05713aa6864af660bbf3debe8e16,0x5c936aca6da05])
def n33x4:=(B n33d4)
def n33d5_0:=F Wd 317 (Y n33w 333 512 [0x1fa1369bce0614fb1a849ea092f0a6213e8406d795ae91f02ebcbc037428135eeabe0402d7baaf8153aafa4003af6761a532564629d0750a674416d33a844a00d,0x1a674536d33a2136992b3b5a6442499930933184840ad7b88aaf81555866be9557c0a53e8bdde14fa7020ed3e9c037a07d7bd8692656463f4dc42714df02a14f4,0x1396c4af65eb1c5333e84da65f8bd69983ac998e542095edf7017d076bdbce38537dc05f41baf65f2c7699c55cb4cbe396d339ca840bd7b2f5d899d8694c95918,0x37560396e884933147bfa667cb3b4e298c2a667c8db4ce845da6213e38da667c6ba84f755f020c6bdd57c082faf67458ed33ab1c50159d26702a14cee2f5a674])
def n33d5_1:=F Wd 317 (Y n33w 333 512 [0x1d3e34d7b2b5df176be75acbc997806ea6617ba1451af6748f89b5ecad77c4baf6748822d7b7aee9f0f6bdd57c0839af755f020debdc5221299d17fb4e2993042,0x19f2a6bd95aef94f5ece9f296bd9d23e4fd79c827c95af6fa7c91af6fa7c8faf6715845d7b7d3f4df4e042d7b8a4aca70589d57899913f4e833876af755f4a705,0x2ce8a4da61801c734060879c533a23369c7f62babec44e41a03043e933919b4299d105b4cd0c9699d0ebb4ce926750386d5d5ea092d33a18b783d9d381575ece,0x1674885dd7b2fa81735ee2bba26504fd3a0ce184f9b6b01c934f635397680c30f81537cdbd932ed5d94df45f6d37d16bb4ce8adda6fa2a769be8a8da])
def n33d5_2:=F Wd 317 (Y n33w 333 512 [0x1d29be8a7da6fa2234e5af02b01d53a824af71ddd3f4e8315d5bce060f741d0d9af674f9af5ece9f356bd9d3833ebd9d38316bde9f30ebdbe9f2febd95ae905dd,0x17d0b4e83b8bd5ee3da03aafa4ce912672094e0ba7dcaf674f9ef5ece9f3d6bdd0743cebf845f4aa0e9c1df5ece9c1db5ece9c1d75ece9f39ebdd062721d01d57,0xc8fa2b5e05741901580ea9ec6a7418aeadf02a65f26b683d9d3e87d7b3904436bdc53a53a53a5757a7d09af9c6b3a54e75989982eefd33a7082d7b2f3840ebd9,0x2df454ed37d151b4ce8a5dfbdbe9f4eebd95ae914ce9112faf674fa575ece9f49ebdd075629d062bab71094ce8a4de1ece4111daf6720fa2f5ece])
def n33d5_3:=F Wd 317 (Y n33w 333 512 [0x34cbef6265efb1398ebd76265e9b132f2d89978ec5757b089bbab748c0b402f9dd224df36764ca01094df45f6d32824c29cc35e266445756564628e41159bf,0x17b3a4499c820eaf67208b2d7ba0e8b1d7ba0e8afd7b3904576bdc53a29b5ecad5f9b274a761a9981ec456b02dd22995ae726d33a4353699d2195b4ce40c9d,0x5f37d722d8aac5f611155844335e4e297aeca71ac0714ec24cbbbb64cbbb77532fadd228bbff742d55843e054eabe666c7baaf8132bd9c562ff5eeabe04bdd,0x4bc035ffba15ecbe85ac3e77aeac4e22ac21f027baaf8132f5eeabe04c8d])
def n33d5:=((n33d5_0 ++ n33d5_1) ++ (n33d5_2 ++ n33d5_3))
def n33x5:=(I 128 (I 64 (B n33d5_0) (B n33d5_1)) (I 64 (B n33d5_2) (B n33d5_3)))
def n33d6_0:=F Wd 317 (Y n33w 333 512 [0xc615338acf2d338acfad32fa76b4ce2b24299cc124ce8cb267498933a70499d06b2674f2c99d3eb26749042056bd97cb094cbe868da65f42768275f55f4e007d,0x3f5933bf20840bd7b2fab14cbe054ce2ac1265f34764cbe1094ce2b196997d2614cbe918a67159314cbe892da65f50a65f5eb4ce2b382997d0614ce2b06b4cbe,0x178acfd37d38a7a7d081daf6fa49be9fe01baf65f02e00cd7b2f961c532fa4cbefb96997c0a4cbce385338afe4cbee24cbee1f5a6715fc997dc4997dc24299df,0x165e71f5a65e7fb5a65e71214cbcf883699609133197f2667e624ccff04999f1ac999ff2c999ffac999f9042095edf4d62])
def n33d6_1:=F Wd 317 (Y n33w 333 512 [0x64cbb4764997918fd32f3e92da65d82265d6124cbc65932f2638a65e7d0bb4cbefdeb4cbe8e5a65e71c14cbcf8c29979c1a369979c0d69979c13b69979c79425,0x7455ec99d2624cce24ce899d28499d3838533a704eda674e3cb4ce9c499d387d699d3fdad33a7c6fb4ce9f1a6d33a712674e1214ce9f106c4af65f41d6997d58,0x1a674fa4b699cc113396124ce8cb267498e299dfa14ce9f42ed33bf7ad33a499d3ee5a674e38299d3e30a674e0d1b4ce9c0d699d3ec2a6702933814933a32c99,0xb2f817e997dfa14cbe05265e71265f50e013d7b3a0eb4ceac499c0a4ce68ec4ce109267498499d231f])
def n33d6_2:=F Wd 317 (Y n33w 333 512 [0xba539964cc987e9c53a4c533a7d3db4ce9f4e6d33a7d35b4ce92674fb969c53a49d29dfe0a667d854e29d3eb4ce9f1a6d38a7490427b3a7c6015d7b3a7d8414d,0x2cbe85f8a35ecbe6c413ebd9d224ce913e25d7b3904f88f5ece913e21d7b8a5f4a741d3f4cbe9e5106bdc53a32d33a0eb4c30033d4071ad0182009d4e8991092,0x274e29d074e120f7c22fa53a0e9c0cb5ece413e31d7b2fa160c35ecbe6c417ebd9d227c5daf65f4f8b75ecbe9f166bd97d3e2ad7b3904f8a75ecbe85a65f42ca,0x1714be94e83a7c6faf65f4f8db5ecbe9f1aebdc52fa53a52fa4e83a267159fa65f4e034d7baafa4cbe6c4997d0b2714e2b29c140730d7d133a444ce413f4e8])
def n33d6_3:=F Wd 317 (Y n33w 333 512 [0x2f755f4e041d7b2fa7c7daf65f4f8f75ee297d29d0744c959fa65e49979fe1dabd9eb10e35b113a97d3f4cbcfb09b57b3a44f8eb5ece413e39d7b7c213e38d,0x165f4f9275ecbe9f236bd97d2997d3e45d7b2f9b1265f42c9c538aca70501d57d133a444ce413f4e83a714e8203aafa49be8a7d932f38932fa870fabd97d3e43d,0x7e53d7b3904f9475ece9f611435ef845f4a74a5f49d074e29979c70276bd97d3e4dd7b2fa7c99af65f42ca70501cc35f44ce91133904fd32fa26b69d074e3caf,0xb2f1978a741899ec44e9621c934be93a0e942997d1cb4e94be93a0e9c14cbe872da65f5038ed33a824b4cbce0d1b4cbe85cda65f42d6f07b3a44])
def n33d6_4:=F Wd 317 (Y n33w 333 512 [0x4be932f8149d040755f465a755f45eed3a0e8abda65f4556d37d1954fb4c3110c10fa7e9d07498a65f44f6d32fa2736997d135b4e8313a5887c22f132eb09c70,0x17b2fa7cb5af65f4f9675ecbe9f2c6bdc52fa53a0e9fa65e70c27ba0e054cbe04cbda61801ca74067a80e87b56100304013ac4420be93a0e05265f333653a5,0x12fa53a0e9c1a35ecbe9fa65f4e0cdaf65f4f9975ecbe9f326bd97d0b29c14072ad7d133a444ce413f4e83a70357b3a7cc5af65f4f9835ecbe9f2e6bd97d3e5bd,0x25f4e0efaf674f9d75ecbe9f3a6bd97d2997d3e72d7b8a5f4a741d3f4cbce060f65f4a65f4fd32fa394d9af674f8c0d3af7c2])
def n33d6_5:=F Wd 317 (Y n33w 333 512 [0x13138b10e47a5f499c5653a0e899c567dcaf65f3624cbe85938a71594e94e2b270501cc35f44ce91133904fd3a52fa4e83a71c0f65f43cebdf08be94e83a7078d,0x9d38486bd9d227d1faf67209f46ebdd52fa997c0a9d52fa53a0efd07b8a5f4a741d3e85d7b3a7d09af65f4fa0f5ece9f416bd97d3e81d7ba0efd32fb8bd5ee8,0x80c10046f622752fa4cbc2c9d073049d072c24cbe6aec9971094e94be93a0e8cb4cbe8b1da6188871cd886087d3f4e83a4c532fa25b6997d129bc3df08be94e8,0x167159f4e6bd9c567d35af65f4fa5b5ecbe9f4a6bdd074fa4b5ecbeac530c00cf501c9740722d01c734071ad])
def n33d6_6:=F Wd 317 (Y n33w 333 512 [0xd3a0e89979ac4c95918a65f4556d33a29b699d149b4cbe8a3da65f4516fdecbe6c4997d0b2714e2b29c14072ad7d133a444ce413f30f65f4fa7f5ece2b3e9ed,0x64cbe616ca74a715938280eabe899d22267208cb4cbe8bfda65f45ded32fa2eb69d07498533d621c6b622752fa16299d222df699c822db6997d167b4cbe8b1d,0x80c1004ea715938280e61afa26748899c81824cbe6c6c997cd7d932f9abb265f34b64e839a3b265f33364cbe63ec9d04072dd7c21265f31764cbe626c997cc3d,0x165dd7b132ee9d8997746e932b50197e6e9126748726c997f680cbe37209339037b64c30033d4071ad])
def n33d6_7:=F Wd 317 (Y n33w 333 512 [0x1938a7158caf65f45febdc52fa4c1ee83a4ce2b0757b2fa2c75ecbe8afd7baa5f455ebd95ae914cbc03742d3a0eac53a0e054cbd76265de7b133b0899777ee9f,0xb2f00dd0af7562754be04f65e03b9b14cbc03742d32fa15829f08be5853aa03aa5f02a714be108f65f3624cbe85])
def n33d6:=(((n33d6_0 ++ n33d6_1) ++ (n33d6_2 ++ n33d6_3)) ++ ((n33d6_4 ++ n33d6_5) ++ (n33d6_6 ++ n33d6_7)))
def n33x6:=(I 256 (I 128 (I 64 (B n33d6_0) (B n33d6_1)) (I 64 (B n33d6_2) (B n33d6_3))) (I 128 (I 64 (B n33d6_4) (B n33d6_5)) (I 64 (B n33d6_6) (B n33d6_7))))
def n33d7_0:=F Wd 317 (Y n33w 333 512 [0x5f4d6267159265f465932fa163f4cbe9314cbe9c532fa70532fa0d6997d38532fa796997d24cbe9ffad32fa4997d3edad32fa48533a499d3e840ad7b2fa7009d,0x17b7d3e0ed7b2fa6b1338acfd32fa7e62997d24cbe9fe2997d3e35a65f4932fa7f8532fbff5a65f7e4299d3e840bd7b2fa6b26715932f982532fa32d32fa16299,0x1f2d33a7feb4ce9f6d699d3f2112bd979ac4cbe609265f465fd32fa7e629979265e7f8a65f4ff0532fa7c6b4cbe9ff2d32fa7feb4cbcfb6b4cbe9f90a667d0825,0x2ce9f4209ebd9d35899cc124ce8cb26742c7e99d3f314ce92674ff14ce9fe0a674f8d699d24ce9fe14ce9f])
def n33d7_1:=F Wd 317 (Y n33w 333 512 [0xcfcc533a7f8299d3e35a674ff9699d3ff5a674fc8213d9c56265f304932fa163f4cbe9265f4ff14cbe9fe0a65f4932fa7f8532fa7fcb4cbe9f6d6997d3f2013d,0x1fcc532fa7c6adabd97d3e37d7b2fa7c69af714be94e83a265f4d6267159fa65f4e2997d38483d97d38196bd97d3e20d7b8a74a74b10e29d133982499d197f4ce,0x1d24cbe9fe09daf741d132fa6b1338acfd32fa71e57b8a5f4a74101c52fa267159fa65f4932fa7f8a65f4932fa7f87d5ecbe9fed5ee297d29d040714be9fa65f4,0x165f0294cbe8cb4cbe8abda6fa29f69d04074a5f4932fa32fe997d2629979c532fa4cbe942997d38383d97])
def n33d7_2:=F Wd 317 (Y n33w 333 512 [0x4be9ac4ce2b3f4cbe9c703d97d383c6bd97d3e307b2fa4997d3fc1a35ee8203a52fa267159265f42c7e997d381abd97d3ec27b2f8153a0c4ea80e9621d52fa70,0x160932f9612997d1969d04074b43d7c22fa265f2c24997d197f4cbe931c3d97d38486bd97dfa0f65f4fa175ecbefdeaf65f4a65f4fb95ee297d29d297d2741d13,0x240714be858a65f48c7dee297d29d04074a5f44ce2b24cbe858fcc3d97d3e9ed7b2fa7d39af65f4fa6f5ecbe9f4d6bd97d3e92d7ba0c4e9621c5887c22fa4cbe,0x1714e2b2741d132fa6b1338ab04997cd1d932f84253a52fa4e82038a5f44ce2b196997d2614e8])
def n33d7_3:=F Wd 317 (Y n33w 333 512 [0x1a65f02a70589cc34061801cab4067a80e35a03aa0304013a97d274101d2d0f5c52fa6b26748932f9c7b265f3624cbe85932f9c1b26720932f9bbb274a7159f,0x2e297d35a65f362997d0b4e29c563dc52fa32bdc52fa161ecbe83abd97d58])
def n33d7:=((n33d7_0 ++ n33d7_1) ++ (n33d7_2 ++ n33d7_3))
def n33x7:=(I 128 (I 64 (B n33d7_0) (B n33d7_1)) (I 64 (B n33d7_2) (B n33d7_3)))
def n33d8:=F Wd 317 (Y n33w 333 512 [0xcff0f65f4ff03d97d3e357b2fa532fa7f83d97d3fe57b2fa7feaf65f4fb6af65f4fc83d9d3e84f65f4f84f5ece9f895ecbe9f095ecbe9f05ebd97d2997d3e0ad,0x1714be8f74189d2c438a5f4997d359338ac997cc12997d196997d0b1f7b2fa7e61ecbe94cbe])
def n33x8:=(B n33d8)
def n33d9:=F Wd 317 (Y n33w 333 512 [0x2cbe9f])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L:Lo n33R n33T 10:=by
  have f3:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 2) rfl rfl
  have q3:L n33T 3 n33d3:=(f3 n33d3 (U 2 512 []) (by decide +kernel))
  have e3:3 = n33d3.length:=by decide +kernel
  have f4:=S n33cfg (nx:=n33x3) q3 e3 rfl
  have q4:L n33T 4 n33d4:=(f4 n33d4 (U 1024 51 [0x96a5b9665b96d6c30e5a964741d16c]) (by decide +kernel))
  have e4:47 = n33d4.length:=by decide +kernel
  have f5:=S n33cfg (nx:=n33x4) q4 e4 rfl
  have q5:L n33T 5 n33d5:=(A (A (f5 n33d5_0 (U 1024 51 [0x9acc083a6d1f66c9b27f9fa6909e8498d485216c9866752266412699a26a5aa625a9485b16a98a635ea603ad4e9716e96d749c0de96827a0c27a0898]) (by decide +kernel)) (f5 n33d5_1 (U 1024 51 [0x1e44409c2597286a1d545fd5e54150541725cd725c5459f27b96e715c27a5c1709e57031d4509826094269c6765fc1e8ec2855154616159682824dc198c6b]) (by decide +kernel))) (A (f5 n33d5_2 (U 1024 51 [0x954450c1e67ca1a65a1d501602b9743f1227844c4210a782542b9de77494485394e9da7a992790a027098250c01e4c1099647c1f2749be734247c9ca7537a43,0x900de37a40]) (by decide +kernel)) (f5 n33d5_3 (U 1024 51 [0x1b59a56b9a66ea066609d6a5e6800ae600fe852fe5f9f4de6d4de97a3ba14de1e5c1745c124cde6d4799f554]) (by decide +kernel))))
  have e5:247 = n33d5.length:=by decide +kernel
  have f6:=S n33cfg (nx:=n33x5) q5 e5 rfl
  have q6:L n33T 6 n33d6:=(A (A (A (f6 n33d6_0 (U 1024 51 [0x2740086ba486b9d402328be115274cc454d0464ba6c148525b15455154551545526d148529b96a5a96b9c1545ad6b5ae719bd6b414ce338ce33954338ce5a8ce,0x370e03a0e4380c4300dda31d5af1da730e8395da79008f01d4691a6af9d827328692f87f2887f1ac7f1ae730083a9e1761ac3a9dc6a0dda51fdb0200f11fc6b,0x27008751a4399ed766b84609c02535505354d0e038188625414e5394e54036070260994f53c62189ac19dac6b062189ac10842109ad6b01cbe5131a4399e868,0x7f04e7c834db04cda6a9aa6a9ab6a81cd391151d4851d472fcbf2fcbf35947521483501c33ccf3584f288750ac2700a7507cbf2f8751a67600a7409c2b9e4e9,0xf9521485404f3512749c4549d64831645916482e0b5927c9fa0b590421096458e0b82d6407d485204f3e9401d67e4ed3b1167f60c519f4ca32c13344ca06e0e,0x7f1ae83a106ba4cdb1fc6b1ae900802bc8ca42c4b12c4a4290721c8761d8b12c4a429282294a407046118a42907e1f8a42c480200a429280294a4a044611a81,0x13b1142e8518507c450b82e1ac7f1f47f1ac7f1ac6ba587d0ee866947f1ae0e]) (by decide +kernel)) (f6 n33d6_1 (U 1024 51 [0x1ae0001c07c2e1142e1152749c4d1142e1142e1304b0b83ba141c44e8382c27892230ac2b1344c12c000bafa0ec1b0c01f4cd321142e418450ba85a1c4d13445,0x14d5349a0f89aa28c80f4265455109abf09826a2825b1059096be1142e09e8d1445226a8809e1409c0432894a10278821f0702ba1c1c4440007c1c000e807c1c,0x2d5ad01e51d4851d4752147268c826a8a0f8df5154a52948a2851148270115f14452096cb57c5114825b20f83e8fe3f8fe2689a26804010034014d5409aa2d4d,0x262501ec0dac2789e279ac6b09aa25e97a1e8251642789e27964591645902709e2488ef488c270100410efb0f8270f804b781e4cc450b9061142ea268c09c04,0x5937d455294a2680407c2b320270131f26827c749a010e86b89a0102e1142e114450b90d1142e09c0410f0d535509649a5354d0f83e2503e0f4265455109826,0x14752d4d54b04071475214b3e0055354e5481cb5db93ddb96e49a09e2087f3887daa399aa6a89aa31e7799475214751cc8320c8]) (by decide +kernel))) (A (f6 n33d6_2 (U 1024 51 [0x2834fa7c3846b1ad3e4fa248922482d3e88c35c0448c00c330cc330e73a506b1ac0d30dbe6f81e07a9a1f87f1ae990069b0042309c2308c230a82909dbc1ddbd,0x1a44159f98e98a446b1ae97024099d69b024c731cc70781e318c61fd388a6298a6281ac6b9d29909c2789e270781e6307f6329400435ccc2b08716a54001a86a,0x13d4f53d858060146b42d8c6318c6310b42dc20ad0b70406694051ada6699a669914451147ac060146b4fc6b1ad3f4fd3f8a9a51ada5415a56990569505415a0,0x63678276759e302456da3d9163d8f63d91e3d8f63d8f646916458f63d8f63d90aa08f493916a08f4038e42b1fc6b3c4f1a11181ac7e46118882224621f01805,0x454a8450bb0f954040af0ccd0020ac6418d330042b93aa500c2b0181e08593019310ac1f535b65354d5359e6799e09ea45359e09c27679b609ea2672a3a8c64,0x2b2f8ca328ca328de37cdf37cdf0a0791e4281f07b1ecde328de0acde1e00300c782d0790f02837cca1d42bc7c0432cca1142ec3c03344ca22c511492a4a91e,0xace70841ea40210781f004be0ac8ba9aa706c2d328ca33ccf978d0328d033ccf338ce14451334cd2fcbf2b01c09c0133c1b]) (by decide +kernel)) (f6 n33d6_3 (U 1024 51 [0xd0144ac0841e2f985ab2a9856a807c2b85214aad858521485276ab21485027aa0276158509c4f09c2d13eaa0b4310c649922347124271702cde9131427308c0,0x791e4de0831e0aef60722d500750aef5ce47f0af1d012f4ce13b500450baf0cd98314452236ea14cd0b3452072e8146cc072e73e2c5536c00714e4e19107e6d,0x1b96edba6e5b96e54009c2750140551924601f1142b09f421442b09f415033b1c8751a47b5007b1ec7b0a14037a2d8b6190a1403782b37a1a00c0386a2c1eef3,0xf33cc281e4791e47c1ec7b1e4ed1e42b1e47a00c031e83c1e4b41e4f50b0bac70053cf1b00ced63c143d293501920841e07c1c0b5b96e9b96e692abdba6edb9,0x263ecf8b180b56852b5c5202c091484f8f2b58ea341130acb3199465093c43c2f2b09dbdb58816f12d3d0450ac4e4b44e1142d0841e3d00209c023b4ed1e4ed,0x5814706592f658c1d1541d162bc140571445201ee7ba14e0894e536c15397553a64ae42609ac354026af429098290a4230996fb956f5bee45bc295bc4f51426,0x8dc254c5314d5354d2343d237061e265b09505302308c4fb4c4fb48260a42308d6dc216d5b7075b54c098235b44f5185508826532d20d822541481614daec50,0x3e2c70b6ce5314c53550099510f43d0f43dae94c1614d]) (by decide +kernel)))) (A (A (f6 n33d6_4 (U 1024 51 [0x2702c51b3ec7c602b06d62b17170ad65076b814051148251402b0742b06c2bc1101404f83e900010fa3e0f83e8fe3f8fe2348d2340300cfa004000b801a04f8,0x104148515214752306144520b4000273d13c5104947b40270273c1605114aa800c53ab45209c02cf01ccf66e09c02ce8ac14567adc501445202c251400714822,0x3464150441104d2f3e410060153f4fec90ac2b1493fb16c0089574115755d05414651955655905415054110441177411775dd05414ce5dd775dd054150541104,0x4fb4006014521490b42d7e5f95d5f97e5690b4290a42806014521490b42c5d1755d5715b5690b4290a428ce550ce339781474c5515433905415775dcced1d04,0x2b607c2b00cfb3ec27b50473ec2e0b82709c00001465194752145528df37cdf37d4851d4751d4851c8d37c8dc183c52547b44270274a018054f53db28524f6c7,0x109771de77ddc772b8b71c07781e7741e77311ad9cc72c1f02d5a0002d02d5a000521484f02c09002950b40b300090002d02c210780700027a50010d434b5021,0x2be74e1ed171ec7b1ec797a9ea7507945c790ac797540300dd50a079378797bc7b083150ac1b7b5ea1d42b6907f0ad171142ebe310771dc77ddc77c9177109,0x13e4f93e09c2b0ac274f82d09c220b41f0ac074f8000b564bdd638942909c290a6e3090234cd324c9311142b4c8450b8007b82107931009177b9105585166c27,0x2bba53e4f94e5381f0ac074f80009c36004350d0330f43db8821b7c1f0ac3c00e66b8427b88310c4300c02f0b42e0b82709c0701c00000310c427b80314f827,0x27bb827481204802dbbd200b44711c4747c8f1208f1208f22c8f23c8f23ebcbb01e07af1b7c21079125394ea22ea4f93e5394e9f422b982b]) (by decide +kernel)) (f6 n33d6_5 (U 1024 51 [0x791e028228892203d24edfc9adec9448124120484e122ec112e200c0347d1f09ef04f93e11d1f0ac2b4f82d496ef490450ad2348830496ee46eed110450bae2,0x27e3762388c691a53e4fa0bbcc6118027004010746418c3712034d0c48cc448120281203d0f4481203d0f4790a0281e47c1ec7b0a0480a02b0a03c00c030f07a,0x113248926b1ac236f822de922dac1284aa26f8a15121084244d134481c0bc2f0bd128922488e23892f5248925916459164b82f00ac2b1a06888e2382e234fa23,0x2199effa1829093009df010a4290ac2b0a42927c9712094bf49725c94bf25abf89725ebebec9625821086debc83f0fc82be821078010dde97a5ac249e87a1ac,0x14e5395008826099695a44f5204f13d685a00901d4e0894d0dc510ad533354c5314d540265443d0f43d0f65b2354c5314d5343d0f48b5308b5348b0f0340d6eb,0x1301152448d224c2dd110450bad48da358d050acf2d0954e53950539505355007036098265354d5355053d4f53d4f53d4f5342253550b93079a305a2b065a569,0x2e00002008000b8452882e1152749ece9a70e09f0f09c2e0b82702409000000b4a511538138450b938b1ec6b16dc110450bad4424034704410c2e0b8a40b930,0x60153f4fc2b0ad3fb15330b9334cd3341505415334d1054cd050b5070b90741d07415054150711d0541905410fe0b8fe3f802004020082e3f82709cf8008f8,0x10b42d0b491244912442c2d118460b82e0b91d4751d0b7484782b09c2d4742d0bc2f019330142e451144d1344d134452c6019070142e4511419465459154501c,0x2b0ad1c0841e0002e0b82e290007a88d07c2b00e8cc42874411144510070060153d4f53db1c060142e0b82e42d0b42c5d1745d1750b428060142e0b82e]) (by decide +kernel))) (A (f6 n33d6_6 (U 1024 51 [0x109759d61e47b1ec7b759d675479b6d091f02b0ac2b425097500300dd40a0de3782874c7bb682b71dc6758750aeb6ca87f0aed5012b4ca5ee078214482b07b27,0x1bd785e178de3785e3275bf6fde10842178ab4c49e1786c8c35d9a59d872c210781f005767390972c1f1158d1846009c011442b190635d98b4247562c34d147b,0x25293dc946000c6c1f0ac8d00ce9c70200726ac68e83a0ea3a0e83a0e83a25c1ca791c8e83a02a1c8720280b0782101c22001d775dbd6f42b0adbd6f678ccdbd,0x2181ee1585479a98790a020ab82baa802a9c1c854931d42baa4031fc2b6494007d3e051f60518f0dc1f0ac8dbc2b10ac2c196b00ad8a0ae3f8fa347223daca51,0x297308c109cc007c2b0242d0001e084b7465910841e2081c0b5546453807d381d4121ed38856150a07b1ec7b0a138868284e0280ac28aae190a00300c0386619,0x32d0791e0af2bc791e8791e4281e4ba0b02bc80af0ac750ac7f2e01e084022dc202e2ce001c307c2b2bc1f0ac8d00c1f0ac090001f0ad1007c2b1e30f00cc4,0x1147adeb7ada2689a268914450060162a8a93f8aa2a8a8691a53f4fda11a59f67c2b68d9f4159f67d9f685a2415a141505288a21e47b1ec7c1e42b1e4a22d003,0x3329364c92e3492b2ea8730a7f400ac049524f94c06016168593d85a168593d4f406015c17042b0adc142dc1705c162d8b62d8b42d0b019a1014697adeb7adeb,0x3902107993019936cd5401821079935da38c882b00e426d241a82d8c4e38c8637]) (by decide +kernel)) (f6 n33d6_7 (U 1024 51 [0x5751d4751cdf37c7815c77749d2749bf6fe9e0ac2b0af286f1bc6f1bc9ef456f1bc210009af240ac2b08c230ab311cc3f08c23977449eb430fc3f08c231cc73,0x24290a4190a42a972e90a3b90a4290aa08f64291241906d9c524290ab5cc99c674273019c6a8e5799e66a91115daa6a9aa237105194651d485154a37cdf37cdf,0x1b9237353c0f087e1f88a1f4621f87e1f1a472461184b92ea3736461189fca50ac2b461183a4e909f3509d18461180ac2b4601c5d8510ad53336416d262cbdb4,0xbe1442b13d47520d051c27a6c0107c2b2f4450ac510ac27009381d469ab0015919a59164a6b3b6699a59164591405916409c27a641c09e208821f87e20ce5b9,0x148341470ac0166f3f0ac02a8caa144270092749cb70ac459bf3e33ccf338ce14451334cd2fcbf3425f3433c341483433a3428e3402733ccf33ccf070ac52148,0xcf33ccf33ccf33ccf33cd0980d0d2947520d0d24d0a3cd009cbf2fcbf2fd485214851d4851c1c35147521475214851d4851ccf33ccf33ccf33ccf33c4f51d47,0x51db451d479874f6d19c51d9c6719c51d9ca8d9e671b4522719c948d2f4ca7427d3427a71485202733ccf33ccf33ccf]) (by decide +kernel)))))
  have e6:476 = n33d6.length:=by decide +kernel
  have f7:=S n33cfg (nx:=n33x6) q6 e6 rfl
  have q7:L n33T 7 n33d7:=(A (A (f7 n33d7_0 (G 1077 n33g (Y n33j 601 2048 [0x19b65ff0d86bf9d6f8e198e7263fe76393c7a5394b74c798fcff2cf5dced2ce9674bda5ecce96ae74b973bcbb912843ef952aa4a793b78f26ec94e37b79c1d39,0x2dc57db8afd45fdf3c78f2fafafaf8cc67be6a766f9e5fdf4c14d49a94c56eebfbf87be78f25fa976a64a9868cd9dffdf64c198cd75540d7d0505057d7ea61ec,0xa3b28e862660ce6274a790d6f238dc68e461b5c7138d0d113129928e4a3efddcd4ddf61e3dbe78f25ea6a4d4a63b77bb9e3dfb8cc6633df19ec99b066335f5f,0x278f1e6a09c5c862559589983399b1a8f35cd7546b8f21996b90cd75b675e8663b78354cb25aa91d4291d1c0f03d2ed4cb54294291da91d1c0f03c2717218947,0x3ab79794bd533dd58b9a9e5e7c5ab4bcbcb2f2862660ce6272a790cd15abdbeade76ecd2edd0cca19966f50db7436df6f6d9d7a1a7f54cb36aa95ab2b565656,0x65c0e0f508a39ca364db0ddf1f0dce8e2b69a456c16d369b05a5fa9a2b05b0584e2e212d3699330673138d3c453255cef77bbeae6993c3c1a05ab9a9a896f79,0x934e7e7eaf3f564cc19cc4df4f1136d6a5e9e2a197e7b057d5e791c358cba2c32bdd7159b1e3c0fb827171349b1e2660ce66c226ead4bd3bd432f6dd5400fac,0x5fcdfcd4d4d592b209c5cd44a9a9b2a6d44cc98d5fb8cdaa626ba79a9a64bb7038f765327b7b3a4b766a6a6abb12d48e4a992a79f9f9fabcfcfcf4c1535596,0xb457f3b1c9e3d29c84e2e09c973b19eb93306733611a90c866a7957225087df2a55423c9dbc793764a98f38dede7074485b263c794dfcc716a6a638b4c35365,0x39c8d4fbaa67132fcac52d2dab96f65fb2e5a5b5613a62a9c2e7934cb4b332c462664c09ff71984f3134d3c13b52190cd44657d5cb11f052312c2c7932c4cb39,0xadcc989aaf71ee29c2f84b16e6d6cf1e993264c4d1532d4ed53658177a92c8181812c2ca937b26d9ee64cf6e09c4e381d2db55b1f899c8d53fc4cbfab15b4204,0x18534fcd4c9f9a9d0b2b74743cd5b0f04e2e6ad2e8e8cba35133067336351e84210a9081e6a66106a17b609f424ce409e7f34cc16acadf713d32632b73364c2c,0x125bf4dbe60ce610f275ad56f825c12c88f88e236f242fb8891a7d1e3abf1f1d584e98ea73ad5ab1778f8bcb569f1f167c5a8998339899a9e6aa8ad59fb57e27e,0xcc993264c99316e64c99b266c4cf7b8f714e77c3e13c7a64c993264c2c2cae2595c4b2a162d9e3c7a64c9930b0b0b0b2dec15dbedf6cad9264a9da905c13936f,0x1bfffcdfee437d725c3c3bf8e50a8470b8b8beac5c5c5f66acf0bec3c7b48b8bb22fa12660ce66c1704e866a43356875753427b42ce8595bf0f71f09e3c78f4c,0x53dd4f94c2b544aa251d42a1ffff538be3e11e24e2444635bf7daab5fdfffffff4f56ff77bfefffffefafddffffd3cdbfa8542a1df50ff96142a140d0506ffa3,0x2df291e5fc4b4f3b77925adbbca7aaa02bcedde5e53f54ff7c62d2f2fe2542a1ffff509541d5430aef316556d148f615e8523b8d1f429c68e9e6a7da8ee34747,0x49b8d2b28bdc0fb8a2ffffffffd3f5373637dc516517ffffb8d81ffd40d375055412e37d19ba8e728ff9bfdc86e21bb4aa40707dca06a7ba6f6cc66bd579b922,0x3fffe9feb8f970e6c2ec2fffffaff3fea06b850b723dee346e1e4ede7fcdfee41ce770ef2b8952a53950353e570c92c6cebdc6789ead8b3e32b6634fe489c3d,0x1ff2c280ae1e1705bffff2c1616cb3c3fffe9f6b87530302e1a370ff9bffd960b1edc82dbd8b3736e0fe235b16142aa23513e2b139d8aec2faee6c2e539ffffff,0x1545229351168ad125065615941af2914945522f5ebd960b4582d166832b0aca0d9291499b78c355bc8bc5f43a1b63c5b1a7f351417b12dd557fffe582c32b658,0x1787878787878787878785f3e59f2d7c2997d7d7d7d7d7d7d7d7d7de3d95dede1e0aca0caca0ca4b44a4a3294944d2b0a4a2ed06a968ad16aa0cac2b0ac2b283,0x16b89889562546d71dda96b6c12c00654b188e354cb15aab7eeff42eea3afd0fa0a4eefafddeeea42fd0fa0a4addeef7751f546d529548d7878787878787878,0x9147d533553d0a53e04ab88cb41a451d76ea62db04b029faaaad49c3b7dbaa659c554ac255ab2b2505656567816025596025e1e2654356099ae6ba26b96089ae,0x153d5e07809eb92f0f0b02c134d2a54a5f28929c92425c92a46a50eb53d4ae7853b4231fb31897689975d62cf52154ddb654d42541554d9fe19d32464465c45,0x9732e6c7e7aff2697b9ee1a4a6ab154958ca065832e50533d2e57d2fe9729e972a54a94e492be7e4b9b9ebb95374b99735457e7e4d2f73dc3494cd52d552d,0x2a8ea32c3132feec47e3f264f0292aa8adb15cf013c0c08d7e202118d32f8eb2e7e4b9fcfb8697b8697b8e4d273ee1a4a629732e6a8ef5fe7e4d2f73dc3494e5,0x8b8b8ba642e2e2f3122fa125e1e132783422eb02c0993c02e2ea56bc1a1574ca6d0e8496048b93a1d0a94ac9212a8aa96c1ac701aaf64988bc0a4ea50b652f42,0x12559589fc802358d6fefe6fda6cc8db3f6d9fb47a0ba0ba0b47474e69cd1d1d56555b602fefe03277a7a9bc947472567d239bec77fed000654b08aa954fb54fb,0xbcbd3d3d3d403cbcbcbcab1aacad86034bcbcb2f33792b3a91cdff55bd2c4ab0ecdf7eb4edfcdf37d49c2cbeb85c3edc3ed594ab56232380565623c9de9ea6f,0x563d80bfbf5a366fbfbf23da5046a142850a3da8f6d3e0be0be0b69b4efd59d80bfbfbfc9de9eafc969b4c959b48effdafec77f29f06797c3c3c3c3c3c3df87b,0x20e6df8ae2fe2b7aadadfabdaaf2dfa850a146d2850464646a142850a142851b810bf040105734d8dbf08d5c5fcbfbf5596fd5adc9de9eaff49b33bafc9fcbf,0x157f482ff4e7e7b39f7e4acca477eb16c05fdfad2b37dfdf9156f5d3e9c33a6e0af4fa7efa7ef71b0206c46464646ac6820082bba6c6c4646aea820085fee3636,0xf19c6718a6a7e9fd3f19c629a9ab5ab0adfc0405fe4ef4f5004a9a992b0691c0785faa600c7ece7afb7b7b7b7bf6f6ebec07b7bcfcfcf7acf7a7a7abfcfcfbf,0x769e3c23232378f1e3c78f1e3c72a3dcfe2bfaa3d47ac8bf3f2ae2fe5ffe11ab3aab6acbab0ae4ef4f59393f24fe5fc04df37c011ed3c2378f1e3c79ede7b53,0x1809be6f8002ade88082fc40f6e90107b20f6f92e4e41edcfca8ff9fc2323724646acaa8f51eb26fcfc9191ac0aa3d47b1f9f9f9fc5717f15a562b2ab178f1e3c,0x17462ae03f08f277a7a80d2e8e8cba4013f90046e8e8477eabedfc06d1664659fb2cfdcb4b3d3d4b3d64f7ef4f4f52d2cae6ac8bd3bfd32d2cccb118957d48f27,0x565dbff0bfbf80bf8358e03db1d8fdd8fdd8ec7e2f4f593c03d3d3d78f8b86034f8f8b3e3004ab0a4701355bd78f8abbab26dfaaeb7f008cb0bf5b61b0fbb0fb,0x1fc7a2317fc23d22e2ec8be849fc7a7ac9e6f809be01eb27171723bf5576ff2789e27da89c8e27f713fbb788577ef4f593db5befedfa6df7e46b42dfaa6df6fbf,0x3bf7741bbec20a0777d8d820f7f62391437dadad07626d8bfe1b0d7f5c770f0d7c7106418e1717177a17])) (by decide +kernel)) (f7 n33d7_1 (G 1077 n33g (Y n33j 601 2048 [0x56b58a1b9adaf58a39ca3626d8377c7c37203b4ba4dca05ab67fb65af56c56b6bb57839196fd48d377cfeef67757b2d0a9159ae21865935548ff110c32c5aaa,0x1d8f9d85ab628396b6b10bc9dbcd89b61c6f6f38cf29ded94e7216ad6bcebe56765eb5654f811c20f80c6ce489976162dc6dacdc6db1b0a0d66e3607d85ab56a5,0x31c8e47238cadc7362391c8e40f53e1d8d88a0b6d6d703b136c7b8e473db827138e0f5ecdcd965bd81a649f4a02d5ecba4ff6cd6c68997e76273f221f9f9d8d8,0x1a954aa5b7ba70d4875487692f496a36dda79b864e4bb56dd4ebfe1e1dfd034141c36fe197f7d74dbbc3053270de1f5dfc0ce3bb548180c061c061cb7e1815b,0x32fd786378729aba5fc25329948e948e414151d6e9050506fe9eae192f55bb6eae90eff77c361975d5fc36fae7b75860a6babaf2082b8aae1b86c35df70f0d86,0x1414141c34c170c04067f0eef8786bb2afe1ef80cc037fc3c361b18830c8c807a70c1d0c1d746e8a8fb2f746e8a5fb872f2f7fc3c3c340d05070f7f0d7f7e5e6,0x47751ea2a46f5dfd6fdd6ea3d4530d5c175b0eff7fc340d0506ffbf7f5fdfeb9bae5f0eeefe63bb75fb18cc6633198c718c73b1b7f318e414109e8213d48501,0xa1d8518391839034141419f9f52567f0d0505053155cd67e7c070eee81afaedabe81efadeb3e818534fcfdff0d86bfbee837ebf5f88d3e417e1d7e1cf96a077e,0x70eed325c31b1bc397c3c3bfe1c1b111bb1c187418720a0a1a1a93a877f414141bfae8b757fbbdfefebbaafdff7d0e6430a08298eaf0a868786b72e1dfd187e,0x228e1ec0aa05537ea61b0f0eff86288a2b9aefd29bebfbf87779393c35b770d705ad0ead0ead6fd410dc6e112c896a528de1a0a0a07bea26afe1e1ddf0c6e61b,0x16e371b9bedca822a371b986414140f7dcabbfff85a309237d230cba2ef873dfbfddd230f0d86b96ddd230cb7eb38733873399ccefb3b47986733b0d050503df,0x6f977cb7ddf75e37384fbb18113b64fb1cf77de67de2188a7cd618a228afefddc51bbafecdfa92727272727bf2726b768a228af0abf8786bf77bbc9c9d69b8dc,0x83ee51ce517735d8d93adf3a97d4b62c12b1bb4e4ecec16dde7719f79c647bf79cef4a72f276f1e2dbbde1bdeeb70340682ababcaa95afbbeefb8d01a19d79d,0x28168169f2ef2738dc77648b3ef4591efde73bd29cbc9dbc78b6ef7a64e1b275c414c9d817816ab2b06a9d8178169eebe272f61f5c64bb27412ec8a0973e6e7c,0x1634fe695418aa9496a4b54aa585d71aa6ed529f6a713952a94cb58654e709b9b70ea6060538b69c2c5bbb9aefdaa553ec6e6fadc102d02d56d60f54b5bb4e,0x30aec9c1f6f20180c8e416a95481984dca65082c82dc68e2c8e8f94ca23a3b06ac1e8b1f9f8b24fd5d41c032001b4a3a3b28e1c25ffd681c831f98c5be11d855,0x3f19d8a59e5cf2d885cfd1f0fbb19f04ed93ec73ddfed9b3b0bb1b61c0891e42888e8e8e461d56dd619642a4288be24747aa154011e341ea707928e8e4886e08,0x1acd8e508d2a7d755706acc7ab188a9cb52672f396abeb17a9c9d9d8c54ee834ae689db27d8e7bddcd7615d8d85d717c7c2aeac4afc1a5b9588df8f88989df8,0x2acac4886e08a92193aceb35692adb3fcda68acd0595b69a0b2b2b3449faba83959a0567a559599560e13b42cd1d953f3f0e35cff2af54eceaf83f835663f5b3,0xf06ac2b23a87c1a97a868686c8ab2086871266ac92b21a86c82a1a1a1cd744ed93ec73dd0e2439828675f9d5bd2b6bb62b2b49ab49c9c9c8411e341ed72f83c9,0x596dbabad64b8dd3f57c65776fb76596e99556535f10cdcd9f1f1b7d077cdca39ca2ea6baf21ac5ef8f8e56b4faf846555e598d636e6c35a955ef8454e529383,0x59755316eaeae843ef709feef640876fb7ba65550dc7cef6f3ccb2b79cbc9dbcba9aebc8085cddcfbdbd08ebc2bbdbccaacfee5dfdcebf7b3aa7d5554b958d,0x2aad9d555f07c0c0b85c2ccaeddc374e181818170501538e170a67accedd5d21b8785389c8194b138b77535d7b70b87df90817515d354e4dc24b369c4e7bd595,0xc1ed1592a9549e7a9c2e1a9330af41e87575750b6dde459e5e5e5e596d65d5182d5240a969797965e4384bf1ad038f55f53abae9e870fe12d3f0e0736efd2af,0x6aeabbc3c25c8e1c647bc8e4929cbc9dbc979a5fac836479c96dde5e5e76ecd6addaccee4b8d217979f190c27bb783c8be0f83f4bcbcb2f3079221b82213593,0x90e89d1f0f067f6aef097f0f0f03a27453459b9797f0f0709b9b9bea606066d6e6cb16df3d979b0a69797f7e1e1efae6c6e6cc9664b56759d553365e5e5ddeef,0x11b94ca5a7615e1e12967b5a83501669d855854a652d3699fb3aa2c7e7e7e93f5751fca502524b4da64be9ad0fcc67f063f77b4d9f577af1a49fdf4508d120cd,0x2a8dc86f761c438ab4ad12a9ab2f2f2ee1a2d5a5ad2e5e5c388714b55a351a58d2e5da1d719dc38c8f7b872e2539793b792f34bf5b81b70d0ee7719e20a5c6c2,0x26ea3ae6eb97209092f76b48bcbdd645eeda9baf37bbbf3bf356b5a85d6bf3bf3376a3759412e37dc6e0fb9428375f738dd475cdd72e4e3afbb13dbdbac9d64,0xb56a135ed6d62090909092ffa5eedeaffa5e5e0984d797bac9d6edadd9048495b56a775994d121237fa376ab7e97826135ed6d6504b8df71b83ee50a0dd7dce,0x39dacdce4f25f92d7864be52f0cac96e4b725d92d7af5e14cb52897d09097d04d7826bc1356f579abd09af6b6b6b6b6b6b6b34ea24246ff46ed52fd34dabc13,0x2bc8c49f22f78adf75ab5dca9ddc772a738360383603815c5d81ae5383606555dc771ac5a9d40d6b76a7d80e0383606995dc7733d4f9dad5a9f60380e0d81a1d,0x48a896cc6dcd8ab20a1358a4621486fe2fdeb1a22401a4506b25d4cba65ab9ad82cfcfcfcf8090d9400edca83a8372850a05f73940a27e69f377c7c3761ac604,0x538a8fc68d01f71fa714e2d82f3b9c6c6db4d1ae5da3f3f60d4fda8549faba8fd7c80bed26ccee3f2768fdda5163f3f83b4387e7ed08f846bf5add7c6a35f35,0x9d1d1d1d1d1d1d1d1d1d32ba916916d8ef731e63cfb99d1d1d1d6e36d66e36ee63cf70f3ee6747474746c6c448b48b27731e63cfb99d10e97af5fbb66ee76e,0x1436b14ddb4d37236ba4504ba5d2cb965abaad96cfcfcfcf8090d9400edce83a8372850a05f73940a27e69f377c7c37d64b88be10d24f917eb1f71e7dcc79f73,0xd18b85ca32727106d7c2db0b292ec86fd6eda9baf5f2e5775b454343434337d64b8ddb55ba373637376e941cdf728e72864350cdc2990d0c286b1b1d3f1f9b3d,0x30fc3eaf2b6ca9cf92e506e077cdca39ca2ee6bb7c87e1f6d37054157cc1])) (by decide +kernel))) (A (f7 n33d7_2 (G 1077 n33g (Y n33j 601 2048 [0xeb1b6d500383ee5bee2545f285f280183ee0603ee018302d816c3c78f3e1bbe1bee0707dd086add6e4dc75b8d89b886c0c0180c192b611dbd76b57c32b0b2af,0x3b818030180c060cd84d8bd7c33b0b6917be4b941bb52b37ff5f285f28360b46168d2121f1b55dc1cf71b9b1f99f9a4364a47c21b33b81f46d6eb55af80f2e07,0x769ae5da6af5a9d3f6ed5b653f0797259ab7d62ddb856e34060c01830060c01830f1e3c78f1e3ccb2add6ed9eb27a0e0ed9a8300603061e3c45badd6eb726e3a,0x57e0af86761955f83462e1728d764bb76d7ac9cee773b71b2713651f8a1a3468d1a3468d196d4e29c5b45e773b7039b1b3468d96eb2f5967fcee76e36360736,0xa02d9a3876d1ecf9a886229f9a7c27df58b5ac3f830fc3f825ca31728c5c57b68cdda9728c9c9c9c9c9c9c9cf90fc3edd6e0a86af983462e1728c9c9c487e1f,0x40404055e328c80493e4f95ef36ca239793b7803300bacae17bd3bbcbd8c1a12e57d5bc59fd62debb153f3f3ec72cfcb934d6f367e7dbbd9fcf3f30093b64fb,0xb85b1974c07a7d3e9c0c0c0cda6ab3602033f37e19b9b81b4b26d6c06601f7d3e9fb709b4e4db190299cff9ee12ba3efac688900293dfd4043d415fd70354dd,0x30c7076f95f28cb3fababa8ff3f3cfdc0dbf1fc310219a73f3d9cf3f25ea5687eeb68b1f9fc1ea1c3f3fc2afa981acf7b548a896cc6818168b8168be9f4fa7d3,0xac0ae2e8080a9ca02020391eff7e425bae3280b4cb3f91f39129e759590e5e4ede00cc02e37b79c31821f7e434ca2134e5e0508058c098c864333f3fab3fa7d3,0x2e2769d960d725676eb53b7af5b5b5a29da764d75c9de3b71db59c8debcfd0695cd13b64fb405b5470edc6deb8baf5a6eb97eb9bac2bb7cf7b2221646e9774b,0x5c8deb7014dad2e4bb7014dac54b2a5b173358f5eb6b572ae59dcd5ca5e52faf3b870e33b98b90e043ef70e3e5c3879f653872f1e3814cedc3c7237adc4bb8bb,0x66fa98181705b702c5beb9bac77eded06afb387b979bbb70d65ac961573954f5ebd6d65ac9c39dbadc7bb5dbdbdbac8e1c38cf91ef70e5c4a72f1e3814cedc3c,0x1318b0e403198c9535325c95682d293f030b7014dd056370339181e2e27c0cd4506ec4d45a8fb7b3a1b76f6ebf67074575bdbd9a8b514d95d1dd6f6f69b7070,0x2453539c5ce2da8d73b502a269c5a62673399d12423c46331a9d81edec6373f52492b02c016531653534924ac0b00c66353536a15ce53f16163f49faba859cbd,0x1229fb7b29a991d2d5c15d1d80a80a90917a9a9cb296408f1a428f21254d4c91022435a6e4844393b272169938ea7815129a9a9eb2e2d716b7eba2b815814418,0x5c7563b1dcddcf1c781c7e3ac3ae9eae1ae9af1d41d55c7e39df3baaa77ae0fe3fd71a9563b1f3c7118e3beec67009db27d8e7bb8fb3679757ebf855c75380a,0x35c1feb83fac4b5c75747fae31f80c7e031d4fd639dd8eb8a8fec77516b9c7e3f1ceea12c71183bd707f1feb8a98ec78e3c7e39dd9cecba9a77ae0fe3fd71c85,0x2eb6bfdd7307c060f80c1aa0ac1e81837f983ebb8fc7e3e8136d22fd075cff3fdd72f60d8375949c7e3e83a341175cff44ff75d1306c1c44e071f8e77e39dc7f,0x109c4135ed6d6889adac316316b1abb2aa86f5eb6b0c58c5e77674b965cbd61834ae689db24779c72067f7d7375cbcdd776ab8fa0e3e81feeb9feeb9fe58b7ae,0x2ddecfe438dede70fb8856bd12fa1212fa09af04d7826b1eaf3b4a135ed6d6d6d6d6d6d620909090913e937522ffa5e5e0984d797b5b5b5a212128beba3ea25e,0x1c872f1e640a67790f1bbd9fc89a7e7dc6f6f38c857109188d3e40983ee14f853fef62eeab19f9f9fc810fbf3bbbb3f9c0723e72253d0b2b21cbc7990299de43c,0x1b6634a2052a940aa0529cb5ab4a32e6a287ae5acd97086c2decf2eab3b97835ac52672388b3c04b164087de14b0a5ac8aefacfcfaa2b3f3f3e024f9c894f46ca,0x5cfd179f9b4d1cb494e5c0dfa3f45df59dcefe7e5ae5da3fda68ceab07af22b9ca93f57524e294014e9f967ae4ed1f8b070382cd09bc4ced6eef39dae2a8c67,0x6a9754b1b1bdebb4b961751b6b35c4bb8de719fdeb26bc3a8686a8ea1a1a1b810fbdc3c4b74e3e5c387a5653872f276f10e6430a0213f1f90dac5719de35713b,0x2f22aa5a3636364f7e439515652ff923c9dbc1b986ff17f8b25de23888daf97e86a5b52d65578f55251b1b1bdef7e439511656f6f7cef3c9dbc1b986d42dde,0x1c873a3e56c14bc14bc6e5d772dc8224aa81540aa4a73524e4f79c6f38ebb8cba3f47bbbae69472cf5dcfca85b726e4a1751ad568d582d85d5cd5025812d65d,0x10e6e5c7c80500524389bbdbd9fe59ebe8dadd68b7789efc8735159360a5e0a5e7c84be4c2a8e6a49ef2f7008f18117a34a12e6a1221b822a124307c1f2195ef,0x1da68d1975fa3f45e1d9dcefaff3f2d1a38bb0cb865bbab3b9dfcfcb3d7f9da6b9769a256095e3d73377bdf90e562b71fe29782979f2168c248729091bcf12b9,0xc43114b33efba021ba0b32bd4a022154d404040443ef226fabc04802020334f93b64fb1cf70124431104c6084066019dcee76e7e7e8fcbcfc78d1a3468d1a39,0x597a2f45e89d1d1a57354a4c743bce39033fb3a98ea21888f3363fa2ec7d8f5c75ebde8be8bb1f63ff97fcb6bb73b3bb9c97dd8c2694b1f63cebd8e7bb7db367,0x13a1de71c819fdb7ab36797d3d68ea91e2ab1e5a3a38f2d7257b17b97dcb47476bd73f41a57354a23a39d7b1cf76f766ce4dd8d92a713d1021de8bd13a3a3a3a,0x19f1d901041ca41d4fb704e271c1f7814ce59eed747e14b3cce23500ec4a78b4a6a7317316b96bd9ba55a9cc5cc5e2d62d29a9d72eb96d7ee71834ae6a945353,0xb32c4625bc568938b070382d795f5185bfd18356d98672a8ba98181819f9f202020207bd48c413e404041370303029c2bdfb3f3e0337e1ea4b20752cea56e7e6,0x1d32d2d9296c9122040235a6e02221bcd930464307c1f21bf5fa5a5baa588083a927bf3dcb6a6d491a58ffababaa5a59b0577d6187ee02df9271c817ebf699696,0x5f3d2465e5e234ae689db27d8e7bcb925e6ebce79cd38d212248925c92f2f12f1b0a5c297088af929696e34b1258d966cb9696c902247c357357bf73c963ed2b,0x1639f33ccdd28ab2cff1a34167416da6893f5750b6668199e9747465d0589da1668e8e8d0fd8bd3f1667357c56d08118c5248739e7359b5f4d977d1553d979797,0x1990d0fdd86c3ec2840a73b0a2a1a1cdb11b36e099a66b3abf1b7499ae7bcb575757499ed56aaeaea643276c9f639ef74a82f21741272b09add5d11893391cdd,0x45896475a0b0d57d5e3e2da2bc3a7ec4a9f8b328abe2b63f118a5248606050d0ec3617f14fd6143b0b840c0c0b83f9b61b0dd38785c1c207d2c705b64550dc02,0x7c4c2814dcb6e5ae8afe6bcc5514655e9f13092ce672478f8b6aaf12b13b123119e3d561b0f524e8c7ed6a7d4f16eaeaea16f116f1f1a90b2310119a7c7c59f1,0x925c21b086c2238e0ae0a59f5ffd5d3442aed38d2b9ad2c66b3b6ffa93ec73deec62ed386eec2bb4e093a5857539e2dbbce15d857611bf59b9babf89862f1f1,0x7a95b5174b26e6fc3363730dfbb1d8fdd8ec737769dacd8d8dcdcbcdcdb84da12d096b42c02aaa28d8d8d9a57344ed93ec73dc6c8a86eec21b093ad5e3641b1b,0x5d93b23feaea49e0c8106b6b79fdbf4dbcfda402a2d6f3f035bede7ef229fca4fcfc58ffd2b7c09ac0d28ca2e45fb486b09784bb1d8e055c46c637639b8181,0x19b8181ea56f919bd81540aa08f623d8810cad88a821393736e02044df23c8bdfab74a2d962dcdf864e4c40810226d8659b74760d06b7f05763b1c1a045])) (by decide +kernel)) (f7 n33d7_3 (G 1077 n33g (Y n33j 601 2048 [0x1f639efb0caa63448ec68c0303636099c99d390303d4add956e1fe168c2d1a4663de63de6330cade6347984e3f9ab61cd6dc3c29198cc4da726decdf0a4271d15,0xc6f7eb6ef77232363557e58255f65705637c6f7b76ef77bb919191b48abd6c11aee2b3cac22c07ae7a980601808ec60180606c23b181b1b1b1b1345009af602,0x52ab565656ffffff34ae682d1ff85ec73dffe2ffffff882ffffffff09c82b2b7fff933933efdde37ddff08c8f7c8c8d81d8df1be085fcdad8b2323f7f8cbec6f,0x123a5bb91036d9b8f1e34ae682d95361e0bd8e7becdbdcaa25f358d07eaa89c35441107c1776c3644611845113c79e4dd99c2d811e3c16e3a681586d85f5d2556,0x2e8ab46901cf46168d20274744826726772e3dcfcd49334ae682d9502f639ef508a98d111c7b8f7c37e6a3974ad2b49d2254249c9b9a52a05524c2a8111875,0x3e168d18dd5ef57b584160ad7db5c1d0de1bdee5f0f87c2d1a3469357a58295dcd67b584d8115cfd740aadd1d346e89090695cd05a3ffd1a405ec73df46abcab,0xb43f5e54fd2760685d7fd18356c814c660685d7f55e6ad811d09179d2022b7e10dfe168d1a2ded3468c0286f0df04eb4fcfe4d1a341db4cc286f0defdaadb3e1,0x1cfcfcfcfcfc4f10c43136dd50f141479573a1f9d0fcf81e062e2e2fd42f13fe6d756d34682ed1a6068181e91717645f424ed757524fa1170e0b0705ba9271717,0xbbfbe1631e179f9f9ece7e7e2189e2189e219f89e7e21898a1a1434299e299e28baae202902ee2668d1a359f9f9f9f89e2188626c768a0a3eeb9f9f9e2ecfcf,0x1e9e89f4f44fa7a279c7f671fd9c6738ce7175de9f9c8195137f3f9fcfe7f3f9fcf289f4fe9e89aace673c2dfcfe7f3fb6f6f6d13e9fd3d136df5b0dce671e65,0x582df6c060c01830060c01830f1e3c78f1e3ccc6add6efdeeded8300603061e3c45badd6eb721e3c6c0c0180c0603061e3c788c3eaf5efe1f3cb5bf9fdd3d13,0xb4f93da7c9ed3bd356f4d5bd197a32f45d9727bd206d69c5c2edbdb69f27e4f69d8f57a3d1f7d170b85c4170b85d9ed3e4fc9ed3af7a3d1e6d22f5ecabb2b7,0x167c6cf8d76d243c703ae3fc6e36dede3e481218fb1fbe3f1bf0bc6e371a5b25c6e363e481218fb72b7078fc6f46e7b833dc19f563ecfcf6bd5b3abc9ed3e4f,0x29090909090909113f27e513a68d2127c4f89e93d2121c257e4fc9eeddbdb49f13e27a4f484848e8e8c90fa59af8c4863e4863e48338fb24863fe3c978f25e3,0xb4ffa40fa51984c26130f8984c26128da7b4f28e2fa7d2230984c261dbdb28da7b4f28dba56c57e9f47a55e0de8e86583f260fc9989e93e27a4f89e93e27a4f,0x88f11f23dadadadaeacab2acab0d559b7b723c4788f91ed6d6d6d6d6d6cfab0ab026ba0a611f78b5984c2d3ca369e51b4f28da7947f430fd0c3f467e8cfd1775,0x3b7b6d1a385b87c3bdebb7b6d1a3467f585d8155d0d6b1f0b8bb5b5b5b588f91e23e4788f91e23e47b5b5b5b5b5b5b5b5b5b5b5b5b5b5d5956559566dedc8f,0xd18b8b46d1a0ed2e51939393939393939543f0faac118c1a3170b9464e4e243f0f93053bd22fc1a3170b9464e4e4e4e4e544dbc3e1f6da3468d1995c3e1dfc5,0x7e29155369147e91a4291ccbe3e3e3e11f1847f32a4290cc9552348aaf8f8f8f847d3c522f47f32a4290cc97d2348bd3a4f8f8f822d8b0fe0c3f0fe09728c5c,0x5deef302f2d5182b151d475855bedf2f2ddeef77bbcc0c917982b151d47585fbedf422a477bbdde4f8f847fe3e11fa4332a4332a41695cca0f5a4332a47e291,0xc9c9c86a49823c690c20be43a5d1d1974909221b822a4864ddeef303bdde60a8eb151d62a35a76b1096d4758df3bf7cefdf2aabbe306f977da8f7d092d61deef,0x30a2964dcd96787c32726204081020478e48fde3e3e392044fd0aaaf0b0a2c8725c6f1f179909f97c874f8f8b3e3212443704324b2721a8ac93a3a57086c7474,0xa2088429a6c6c88c2308a2278f315f757d586961856337c8f2258b7e1e47c259b16e4e4e4e4e4e4e4c40810204081020408102195b1020454115199de4791,0xd466b5c7b8f8557e7e5d2b4ad274a4e4d8af8b0c6b1dc6c881b42288c2288c23b911dd08a23b0f1edc78f1e3c798154411063b2a6ed8791184611447633b19a5,0x32727a15fa1d22e2ec8be84910dc11538c08c1f2183e42e7e5c7fcda4e95a4e95a4e5d273693a5524e4dcc9c9c9c9c9b01ae3dc7b1a9b1cd49374ad2b49d2a84,0x725a1171717c90be8760b8bd4c949c98bd4])) (by decide +kernel))))
  have e7:221 = n33d7.length:=by decide +kernel
  have f8:=S n33cfg (nx:=n33x7) q7 e7 rfl
  have q8:L n33T 8 n33d8:=(f8 n33d8 (G 1077 n33g (Y n33j 601 2048 [0x14cd73e9b62484e999306633993131521e3c996e74c348972e74db48992e76494d6db0d5abb3abdb2484fb983bf71dfbfb98c76b216c0b66dc4caa655331324e9,0x3b7ab6756cdb1330673199d64f6deded93a757a7f799fbcc199330919ccd9abd89aa9e24f13b12d5fdf6269b312fd17268b6da74cc19cc4bb4f267a98e905c2e,0x8e508e50fb2c31cb105fe17ff413a58258891122e8274eaf4fef33f799fb93309fde66cd5ec4df7613b09d896efefb1375989828b9365d3a660ce625ea7935d,0x53cd2c272b13f9fdd04e9889d25850a8542a12c45ffffffff1275afe7f278a4db13a7496142a12c274a9ceffffa77a9dac49c6f4741a8983f983fba09889f658,0x53260996d8537b2b9019781cf03b64ae0890a265532a9989960776c9b64676f6c9d2fed2a12c284b0a150925864950a84b1fefeff4f57fd927ff4ffa70aa1ff,0x95c4bc15d34ca22cd34c4cc9f2bc4d34c9fea6499286b6da7495cf0f05727ea14d3281a99264a16e9d3a4ae78782b829a6509425074250153ed50f541534cb0,0x2a5efe13f84a8baf4f4a56e9d2a2a91a94aa3ebd3d293ba74e951d546d23525548d519544d52d54851d8ec70ed8ddf6463b1d8ec763b274a65a5e0ae782b9e09,0x67fd3a74c708320e38a76a9cbb1b0a82a9faa6ea99aa8aa9ea4e9604b027dc7071063883f71c635590b602d8db89954caa66265815648c919db274bd69fc7afc,0x2a92aabaaa28e40404065002f612020202069d2c09d241c70838e1064c70920e39b0c36186c13b04ec298a41ec2a3b1c5757d3a638419071c5357636150d5757,0x928fed52380c380ded52c4eaa0aec2bb1822f8ba14c541df4141df0a6993e59a654b50505555df4e1556ddf9a654f5050554ddf4b752d555d5565df9a699535,0xa3ddaa4a06bb567552abe3e3e3e22474e3621847548180ca9549c9d113e3e33a3a5cb9d5b5223aa40c0654ab1a44e56573c4bd7f41a54c3e187c0c128e30caa,0x669a68862234a98706c383182558619544ab7b6cc75663ab3f6d98514d32f1aa88a88a8614cdf847f8f847032a40ca903289aa956b40ca9bbf8bb5696ed3edbb,0x1e0d5b83e0d5ab36ceb36ceb35155b35796b36cc29a64fd669a69a655c1f0712b31959b3aceb36cc29a6882573783e0d5d5564bd52ed57b55dd566ceb3acdb3,0xa5fab1aac4af2e1a9549c2b02abfb7574b0aac1b10c44c2261a553c8c325ac8c12f3edc23aa43aa5edc2c3aaa0ae82ba1860aebbeaeea30454cbe9060614d5,0x4814b852ebe222f5eaef2aef35270d49c3525175c2b16d49c374c2e985d27fb74f374a96d4ae961d70b057578983ca72b10c3cb86a55270aababa895d5de5305,0x2ef89a7d0d3f094ca65329f08a5e5e223bddeef7791a6986917b4fc3c25329f0f05f2f2eb1e9225ebd79a23077b077af25a6bd9212d3f7e03a523a53efc185d,0xb26acaf2777b50397c397ded404409795897af65b552f5e14ca6ebbda6ef77b4e53e129f094a8cbe0b2aca7c25ddf2eb26cba80b2ed39754d6532eb22f844ef,0xa85a957ca269a69a69a657f65cb4aee4e7569ddca39ca26997cba5cb4690d931522f3650a39dce50a029a65a142204bd58d22f59b48688c358c358bf49372f,0x542dcabe5134d34d34d32c0b2e5af77274ab6aee51ce5134cb5acb88b56ee648cadbab66ee51ce5012d0a12cfab3a916ed5b148a72eb374bb72f942f942f946d,0x48bf3fa70c8674d78080adfa45ebd811869267af64f595e4e7fbe98e860e867be9b01a408042015ebc2c4bd7b2eaa97af60aea76eb374bb72f942f942f9475,0x245eaba182be7e7abe7e7c33a70ce9c3147de9ae3b0ce980b0016002a0680e780aa7b0c015c37a6aeaf9e9d6ae2b9fd386433a6ae68080ae0ac15d5c8c33d31d,0x1f63198fda2d6d6889c7e3e7534c973aeda453f6f63198fdbd966d26b2e8b9d7c5d0bcd44c380c381d04a9f433112a63b8bd8718d02231fbf65cd620bac2ebe8,0x5e0e148e14fb7811028965d559d52f6b1670a653d780a7c75331fb18fd8c6a42fb2eba63f6ebe075aeabd6a0af5a9f5aa8a63eb5d37da2e3f1e253e85d96253,0xaf5ae53b55f15cbc9dbc9a65bf49eff7af4b9fe532dcebfa93e5e3c9dcede3c5a14224d34cb1e91595cebf291745ce6972560216021359c972ce7657bd25cfb,0x57d5729deaffae5e4ede4d32e5bef5e75cb2966b2bf6b9793b7812d0a12ccaac2afbab9ea9fa2173ef7229782978295235e2f9a297814d3283b34d34d32c1bef,0x4d4b326994564d1a265876688075f900d5fbd902dea6829f0a7cd1a88d2a34a8d453fabaa0a2173ef7229782978295255e300a297814d3284b34d34d32c2bef,0x1209f579f9fe7d42d9f969f5536fd3ec1e902babcb278ac22cb105fafc40aeacfcfb06a4575757964cd73b0aa49620bf5f88168d24fcfaf4b9c99c99d811869,0x3d04ba7b2cc76663b33f6598514d32e0a99a66c1aba26ba99eb30ac32ba16799e6659cd34dd1d04895c58891741a5796575796bf10105f88082fca4e90309b7e,0x1e8e8244adec448ba150d4cdd1334cdd3332cf332cf335294b361b7332ce69a69a69a689334ce274e8742cf33cccb38a69a6351304cd8267d1a6274e865359,0x18bc6c28c465862434389844c34c5e3d0caab3d04f8fbb08e460e467bb0abeb10486121f430575757f14d953456635885f1b0a3119615af569543435f557ad,0x3e97a44b7a6da45f6fb1c1a0d635e3636bf2af5ebd7c4bd5fc55fc519614658518a56d8588d465850d5d0e7f4350d50fc50d5554621b0fb61895d5d5fc7a1895,0x11b50f46ede36aaec186d8adb1af61e930f48d109b7a7bacaf5fa496ff7631d061d06f7635e10d8436c529157a5e9456f635bec7068341a0d6354363711152f,0xb0fab69e6b19ab734c3b1d8ed70d818160f56d3754d3599563156e69a61d8ed64556758ad5d35515f4adfe97a56f8358e0d6383296b6362f60d631bf486d8b5,0x6234a8d44695d5e7f174df535566b590d1789f03c0e279a69886957d3443468d2c9aad2b16abaaaa3b02b70302b734d34c3b1d8ec76cb2b3ec7617b0961d8181,0x22f81c4f81c4f81a97b13b23b81c4f3300a6994450a69a69a69b49a1764d32bac9a3448bfb89c76063b03f71384c0257579fc5d3d564545e27c0f0389e69951a,0x3509a84d45596b5518c510b12f198855445ebe2269d221b8215dd9361957f1b8cc2a934e9b6249a748810dc6e0810be4e4d7f522f56d48bd76d2305717175717,0x122a60b5569d3a730ce676616d55a75217fd5f158c30bb2c4bd86498648d109d392d24d35a115a103ab5ec40ead7b115a244135a1153255190d0aa2f0aa31ea4,0x8e677bcc3389cc12cecc68cc3a364542d18c05a363f552412904e8d56d6768d8cdcc0c184c2c4ac44e9d3169d398673399ccecc2a4848897153098584522a18,0xb425a12b16f575311a80816da74abcad186d5c77aba984d4040d3a74adcab52b460157cd59555ad62f575d186061606134a89d261d3169676619d981ccef798,0x6b422b448826b422a64aa335b51925466959a84d426a2aeb5aa8cca8858d78ccc6b2bd9d3a4437042bdb26cc2a0202013a7ab4fb1ded756d323bb481b4c828e,0x938cc93a7244db69ad08ad08ad08])) (by decide +kernel))
  have e8:27 = n33d8.length:=by decide +kernel
  have f9:=S n33cfg (nx:=n33x8) q8 e8 rfl
  have q9:L n33T 9 n33d9:=(f9 n33d9 (Y n33h 601 1024 [0x18672c9433c6737e9cb9a659cbf929cdda198b638cd98b2de9c71614928661d39cd7a66d8e33562cb5a59d39e9c31614928665d3269ce69d34698f4c1a6dd33e,0x197b625c712a50a50a52ee]) (by decide +kernel))
  exact hh5 n33B q9 (by decide +kernel)

def raw:Nat:=17859010595622200195
def wit:Circuit:=⟨[⟨.or,[2,1]⟩,⟨.or,[5,0]⟩,⟨.and,[5,0]⟩,⟨.not,[8]⟩,⟨.and,[1,0]⟩,⟨.and,[9,4]⟩,⟨.not,[6]⟩,⟨.or,[12,11]⟩,⟨.or,[10,3]⟩,⟨.and,[7,2]⟩,⟨.and,[15,14]⟩,⟨.or,[16,13]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit,legal,by decide,hh6e legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):12 ≤ t:=by
  by_contra! hlt
  exact hh39 (T:=raw) (Tp:=n33T) (V:=12) (p0:=0) (p1:=2) (p2:=18) (p3:=51)
    (by decide +kernel) (by decide +kernel) n33B n33L h hlt
end PEqualNP.Outside.V_meta_128837__k12

theorem PEqualNP.Outside.V_meta_128837__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17859010595622200195 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17859010595622200195 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128837__k12.upper, PEqualNP.Outside.V_meta_128837__k12.lower⟩
