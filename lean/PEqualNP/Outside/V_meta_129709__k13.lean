import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129709__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig:=BitVec 64
abbrev Row:=Fin 64
def zero : Sig:=0
def one : Sig:=BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop:=a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop:=d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem AI {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a:=by
  rcases AI h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bin,flipOp,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem CT {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d:=by
  rcases AI h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S=>S = {target} ∧ proper target
  | k + 1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat),allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target}:=⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig),Live u target k S → Prop}
    (stop : ∀ (hp : proper target),motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma BJ {u target k S} (h : Live u target k S) : ∀ a ∈ S,proper a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma CX {u target k S} (h : Live u target k S) : S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i : Row) (a : Sig) : Bool:=a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false:=by simp only [bit,zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true:=by simp only [bit,one,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a):=by simp only [bit,neg,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bin
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i,bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig:=if u && bit 0 a then neg a else a
theorem CZ (a : Sig) : nrm false a = a:=rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false:=by
  cases h : bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a:=by
  cases h : bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem CL {a : Sig} (h : proper (neg a)) : proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem CM {u} {a : Sig} (h : proper (nrm u a)) : proper a:=by
  unfold nrm at h
  split at h
  · exact CL h
  · exact h
def prime (d : Bool) (a b : Sig):=if d then a ||| b else a &&& b
theorem Ah (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem Ca (d : Bool) (a b : Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,Ah,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (prime false) one
  | .or=>xs.foldr (prime true) zero
  | .not=>neg (xs.headD zero)
  | _=>zero
def execute : List Gate → List Sig → List Sig
  | [],w=>w
  | g :: gs,w=>execute gs (w ++ [gv w g])
def AK (w : List Sig) (v : Sig) : Prop:=v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop:=AK w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin,bit_zero,bit_one,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero:=by decide
private lemma Aq {w : List Sig} {a : Sig} (h : AK w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a:=by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b,allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : AK w a) (hb : AK w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    AK w (bin d a b) ∨ witness u w (bin d a b):=by
  have rz : AK w zero:=Or.inr (fun h=>h.1 rfl)
  have ro : AK w one:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases AI hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases Aq ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases Aq hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem BL (a : Sig) : nrm true a ≠ one:=by
  intro h
  have:=nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem Bu {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)):=by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold Repr
    simp only [CZ] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=Ca d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨BL a,BL b⟩)
theorem Ae {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=CM hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none=>exact Ae (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a):=by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i=>w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i=>w.getD i zero)).foldr (prime d) (if d then zero else one))):=by
    have unit (v : Sig) : prime d v (if d then zero else one) = v:=by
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
          exact Bu d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact Ae (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l=>exact repr_neg (get_rep w i)
private lemma Bv {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : AK w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=BJ h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U):=by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,fun v hv=>by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z:=fun hh=>hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h=>hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs,isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S,k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S,a ∈ w.map (nrm u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{target},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : AK (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=Bv ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (bit_zero _).symm
  | some a=>rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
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
private lemma Bm (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type):=R → Bool
def inv {R} (a : Wire R) : Wire R:=fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool,a = fun _=>b
noncomputable def cost {R} (a : Wire R) : Nat:=by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat:=(xs.map cost).sum
def AC {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs,AC u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b=>b = roots
  | p + 1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R),Reach u roots p bank ∧ AC u bank a ∧
      AC u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : AC u bank a) (hb : AC u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank,Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : AC u bank a)
      (hb : AC u bank b),motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h:=by
  induction p generalizing bank with
  | zero=>obtain rfl:=h; exact start
  | succ p ih=>obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩:=h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α):=if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs=>List.Perm [goal] zs
  | s + 1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)),allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩:=h; exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws,Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs),motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩:=h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem Am {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem Bs {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem AZ {R} {a : Wire R} (h : Constant a) : Constant (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a:=by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a:=by
  have : Constant (inv a) ↔ Constant a:=⟨fun h=>inv_inv' a ▸ AZ h,AZ⟩
  by_cases h : Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x=>h (this.mp x),ite_false]
theorem AY {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : AC u bank a) : AC u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (AZ h))
  · exact Or.inl h
theorem BY {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem Ba {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : AC u bank a) (hb : AC u bank b) : AC u bank (combine op a b):=by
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
theorem AP {R u} {bank v} (w : Wire R) (h : AC u bank v) : AC u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem CG {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : AC u bank a) (hb : AC u bank b) :
    ∃ q next,Reach u roots q next ∧ AC u next (combine op a b) ∧
      (∀ v,AC u bank v → AC u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,Ba op c ha hb,fun _ h=>h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost,ca,cb,BY op ca cb,ite_true]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a:=fun h=>c (Or.inl h)
    have cb : ¬Constant b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>AP _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem BZ {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : AC u bank a) (hb : AC u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ AC u bank x ∧ AC u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases AI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,AY hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,AY hu ha,hb,cost_inv a,rfl⟩
theorem Bz {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : AC u bank a) (hb : AC u bank b) :
    ∃ q next,Reach u roots q next ∧ AC u next (comb d a b) ∧
      (∀ v,AC u bank v → AC u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=BZ hd ha hb
  rw [e,← cx,← cy]
  exact CG roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem BI {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ AC u next goal ∧ q + mass ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p bank with
  | stop=>exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,nc,ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=Bz roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=Bs a (kept kb b rest) ka
    have hlen' := Bs b rest kb
    rw [Am] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [Am,Am]
    omega
def observe (a : Sig) : Wire Row:=fun r=>bit r a
def table (f : Wire Row) : Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem AT (f : Wire Row) (r : Row) : bit r (table f) = f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem Af (v : Sig) : table (observe v) = v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact AT (observe v) ⟨j,hj⟩
theorem Bf (f : Wire Row) : observe (table f) = f:=by funext r; exact AT f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a):=by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b):=by
  funext r; simp only [observe,bit_bin,comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f):=by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup:=by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k; rfl; exact List.toFinset_cons ..
private lemma Ab (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U:=by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa,decide_eq_true bb,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2)),
           fun hj=>if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb,ha,hj⟩)⟩
  · simp only [decide_eq_true aa,decide_eq_false bb,ite_true,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.2.2),
           fun hj=>if ha : j = a then Or.inl ha else Or.inr ⟨fun hb=>bb (hb ▸ hj),ha,hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_true bb,Bool.false_eq_true,ite_false,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2),
           fun hj=>if hb : j = b then Or.inl hb else Or.inr ⟨hb,fun ha=>aa (ha ▸ hj),hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_false bb,Bool.false_eq_true,ite_false,Finset.mem_erase]
    exact ⟨fun ⟨_,_,hj⟩=>hj,fun hj=>⟨fun hb=>bb (hb ▸ hj),fun ha=>aa (ha ▸ hj),hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe):=by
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
    have er : rest.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar : a ∉ rest:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup:=Finset.nodup_toList _
    have bm:=kept_nd kb b rest hr br
    have am : a ∉ mid:=by
      cases h : kb
      · dsimp only [mid,kept]; rw [h]; exact ar
      · dsimp only [mid,kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd:=kept_nd ka a mid bm am
    have ht : tail.toFinset = U:=by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      exact Ab a b U
    have hf : bin d a b ∉ tail:=fun hz =>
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
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem Cc (f : Wire Row) : table (inv f) = neg (table f):=by
  rw [← Af (neg (table f)),obs_neg,Bf]
theorem CD (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [AT,Ah,AT,AT]; cases d <;> rfl
theorem Ac {u} {bank : List (Wire Row)} {a} (h : AC u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply Ae
    cases b
    · exact Or.inl (bit_ext fun i=>(AT _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(AT _ i).trans (bit_one i).symm)
  · have:=Cc a
    refine Or.inl ?_
    rw [← nrm_neg,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem BV {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (bank.map table).map (nrm u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (roots.map table).map (nrm u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,CD] at sub
    have rep:=Bu d (Ac ha) (Ac hb)
    obtain ⟨k',S',hk,run',sub'⟩:=Bv (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def AM (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all AM = true) : w.map (nrm u) = w:=by
  have e : w.map (nrm u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw:=List.all_eq_true.mp h a ha; simp only [AM,Bool.not_eq_true'] at hw; exact hw)
  rw [e,List.map_id]
theorem CN {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : AM T = true) (nR : roots.all AM = true)
    (h : Reach u (roots.map observe) p bank) (hit : AC u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots:=by
  have hm:=Ac hit
  rw [Af] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [AM,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=BV h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots:=by simp only [List.map_map,Function.comp_def,Af,List.map_id']
  rw [e,nrm_map nR] at hs
  exact hs
theorem AU {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem BA {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S,v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots,v ≠ a → bit r v = bit s v) : a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=AU h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem An {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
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
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank,Reach u (roots.map observe) p bank → AC u bank (observe T) → L ≤ p
def AG (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k,k ≤ cap → ¬Live u T k S
def BP (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem Ax {u roots T L} (hp : proper T) (nT : AM T = true) (nR : roots.all AM = true)
    (essential : ∀ a ∈ roots,BP T roots a)
    (noRun : AG u T L roots.toFinset) : Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=CN hp nT nR h ha
  have he : roots.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact BA run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem Aa {v : Sig} (hv : proper v) : ¬Constant (observe v):=by
  rintro ⟨b,h⟩
  have hr : Repr false [] v:=by
    apply Ae
    cases b
    · exact Or.inl (bit_ext fun i=>(congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig:=BitVec.ofNat 64 a
def full : Nat:=18446744073709551615
def tbF (w p : Nat) : Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p:=by
  unfold tbF
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0=>12297829382473034410
  | 1=>14757395258967641292
  | 2=>17361641481138401520
  | 3=>18374966859414961920
  | 4=>18446462603027742720
  | _=>18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val:=by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt,decide_true,Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false:=by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem Aj (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p:=by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [tb_land,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [tb_land,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b):=by
  apply bit_ext; intro r; rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0,nbeq h1,nbeq h2]; simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [tb_xor,tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e,allowed u e ∧ ∀ a b,bin o a b = bin e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩; simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0:=by omega
      have h1 : o ≠ 1:=by omega
      have h2 : o ≠ 2:=by omega
      simp only [bin,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem W_full : W full = one:=by
  apply bit_ext; intro r; rw [bit_W,bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig:=R.map fun i=>W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop:=Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ AM (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all AM = true ∧
  (∀ a ∈ rootsW R,BP (W T) (rootsW R) a) ∧ proper (W T)
theorem Ag {T R E} (h : baseOK T R E = true) : BaseP T R:=by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ rootsW R,BP (W T) (rootsW R) a:=by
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
  · have : bit 0 (W T) = false:=(bit_W 0 T).trans h0; simp only [AM,this,Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false:=(bit_W 0 _).trans (by have hp:=pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [AM,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh,bit_zero,bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh,bit_one,bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : AG u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1):=by
  have b:=Ag hB
  exact Ax b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem Bq {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem CS {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,allowed u d → ∀ ka kb,a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      AG u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    AG u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=BJ tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let rest:=(ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show rest = (ws.erase a).erase b by rfl,Bq (hn.erase _) b,Bq hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j; simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U:=by
      rw [kept_fin,kept_fin,er,he,her]
      exact Ab a b U
    have rn : rest.Nodup:=(hn.erase _).erase _
    have ar : a ∉ rest:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest:=(hn.erase a).not_mem_erase
    have nk:=kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest:=by cases hkb : kb; exact ar; simp only [kept,ite_true,List.mem_cons,not_or]; exact ⟨hab,ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U:=by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons,ke]
    have sc:=CX tail
    have len : (childTwo ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool:=u || Nat.blt o 2
def bl (b : Bool) : Nat:=bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig:=W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool:=l.any fun x=>Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem Bb (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset:=by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem CI (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem CJ {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem CW {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length:=by
    rw [Bb,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,CI]
def nth : List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α},nth l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h; exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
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
theorem CQ {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd : l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws,AG u (W T) k (s.map W).toFinset
theorem CF (u T k) : LevelN u T k []:=fun _ h=>by cases h
theorem BX {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2):=by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma AQ {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false:=by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem AE {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def AF {R S : Type} (rows : S → R) (a : Wire R) : Wire S:=fun r=>a (rows r)
theorem Bg {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (AF rows) = kept k (AF rows a) (ws.map (AF rows)):=by cases k <;> rfl
theorem Ar {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    AF rows (comb d a b) = comb d (AF rows a) (AF rows b):=by unfold comb; split_ifs <;> rfl
theorem Bn {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (AF rows goal) s (ws.map (AF rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,Bg,Ar] at ih ⊢; exact Run.two op hd ka kb ih
theorem BH {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (AF rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (AF rows)))
    (hl : ∀ q bs,Reach u roots q bs → AC u bs (AF rows goal) → L ≤ q) :
    L + mass (ws.map (AF rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=BI nc (Bn rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def As (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,AC u (roots.map observe) (AF f (observe a))) ∧
    ¬Constant (AF f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → AC u bank (AF f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row:=AF f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P,AC u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val:=bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v:=by
  funext r; have h:=dom r; rw [bit_W] at h; rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _=>false:=by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) : RF f d = fun _=>true:=by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m):=by
  funext r; have h:=dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v):=by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact ⟨true,rfl⟩
    simp only [cost,c,↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : AC u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := AY hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : AC u bank (RF f a)) (hb : AC u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ AC u next (RF f (nb o a b)) ∧ ∀ v,AC u bank v → AC u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,Ar]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=BZ (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>AP _ (hP v hv),?_,fun v hv=>AP _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : AC u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem CY {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next,Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs):=by
  induction cs generalizing bank p P with
  | nil=>exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho : opOK u c.1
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
def cutNorm (u : Bool) (d v : Nat) : Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  P.contains (cutNorm u d m)
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat:=bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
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
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    AC u bank (RF f v):=by
  have hp : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact av_ok dom hP (by unfold av; dsimp only; rw [hc,Bool.true_or])
  · have hm : cutNorm u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← rf_land dom v]
    unfold cutNorm at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [rf_xor dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=AY hn.1 got
      rwa [inv_inv'] at out
    · exact got
theorem Av {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat),cutRest u d P l acc = some s0 →
      (∀ v ∈ l,AC u bank (RF f v)) ∧ acc + sumc d l = s0
  | [],acc,s0,h=>by
    simp only [cutRest,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [sumc,Nat.add_zero]; exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h; cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=Av dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add]; exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=Av dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,Am]; exact Nat.add_le_add (cn_ok dom v) ih
theorem Br {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l):=by
  cases ka
  · simp only [keepC,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (AF f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (AF f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → AC u bank (AF f (observe (W T))) → c.2.1 ≤ p
theorem CR {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    AG u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none=>rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1,hs0⟩:=Av dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma:=Nat.land a c.1
    set ca:=Nat.beq ma 0 || Nat.beq ma c.1
    set mb:=Nat.land b c.1
    set cb:=Nat.beq mb 0 || Nat.beq mb c.1
    set mz:=Nat.land (nb o a b) c.1
    set cz:=Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true:=by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and,hka rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true:=by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and,hkb rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b):=by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a:=by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3]; omega
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ AC u bank' (RF f (nb o a b)) ∧
        (∀ v,AC u bank v → AC u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)):=by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨next,n1,n2,n3,n4⟩:=pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_,next,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,bank,hr,hP,avD_ok dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (AF f)):=by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)),AC u bank' v:=by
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
    have bound:=BH f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map,Am] at bound
    have m1:=Br dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=Br dom kb b (rest.map (RF f))
    have m3:=sumc_ok dom rest
    have m4:=cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(mkPool u (initPool s.1 s.2.2.1) c.2).map (cutNorm u s.1))
theorem Bl {u d} {f : Row → Row} {bank P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP : PS u f bank P) : PS u f bank (P.map (cutNorm u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cutNorm
  dsimp only
  split
  · rename_i hn
    rw [rf_xor dom]
    simp only [Bool.and_eq_true] at hn
    exact AY hn.1 (hP x hx)
  · exact hP x hx
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,As u R T s)
    (hC : C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z),CutP u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi : q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩:=CY q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using Bl dom b2,lo⟩
def rename (f : Row → Row) (a : Sig):=table fun r=>bit (f r) a
theorem AO (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a:=AT _ _
theorem CO (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [AO,bit_bin]
theorem CP (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [AO,AO,hr] at he
  exact he
theorem BB (f : Row → Row) : rename f zero = zero ∧ rename f one = one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (AO f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (AO f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem CA {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=CP f onto
  obtain ⟨fz,fo⟩:=BB f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,CO] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def loM : Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def keM : Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def shM : Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def By (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem BD : ∀ (i : Fin 5) (r : Row),By i.val r ∧ sig i.val (sig i.val r) = r:=by
  unfold By; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v):=by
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
  rcases (BD ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1,h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3]; simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1,h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3]; simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat:=l.foldl (fun v i=>swapN i v) v
theorem Bt : ∀ (l : List Nat) (_hl : ∀ i ∈ l,i < 5) {a b : Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi : i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b):=Bt l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [AO,AO,(BD ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem CK {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : AG u (W T) k ((s.map (permN l)).map W).toFinset) : AG u (W T) k (s.map W).toFinset:=by
  simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l,i < 5) (T : Nat) (s : List Nat)
      (h : AG u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      AG u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : AG u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset:=by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)):=by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T:=rfl
        rw [e1,e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i):=fun r=>⟨sig i r,(BD ⟨i,hi⟩ r).2⟩
      have r2:=CA run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)):=by
        ext v; simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
theorem Ak (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y:=by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add,Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false:=by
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
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1:=Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1:=Nat.mod_two_eq_zero_or_one y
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
theorem BQ (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b:=by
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
theorem Ai {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem AW (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=BQ b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem BN {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem Bi {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0 : v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem BO {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← Bi hv]
  rw [AW,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem AR {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K,m.testBit idx = false:=by
  by_contra h
  have hm_eq : m = 2 ^ K - 1:=by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt,decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx,hlt,hb⟩)
      · rfl
    · simp only [hlt,decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq,Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem Ay (N : Nat) : ∀ (m x : Nat),x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [mkRep,Nat.zero_mul,Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=Ay N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (mkRep N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem Az (N : Nat) : ∀ (m x : Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x:=by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x,Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N):=by
        have h1 : N ≤ Nat.succ i' * N:=Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge,↓reduceIte]
      rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j,← Nat.add_assoc,Nat.add_sub_cancel]
      exact Az N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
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
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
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
      have hge : i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j:=by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem Ao (w : Nat) : ∀ Q : List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=Ao w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,Aj]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem BM (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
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
      exact BM w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj)
theorem BS {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    AG uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=AR hlt hne
  have hQpos : 0 < Q.length:=by
    by_contra hq0
    have he0 : Q.length = 0:=by omega
    rw [he0,Nat.mul_zero] at hidx; omega
  let i:=idx / Q.length
  let j:=idx % Q.length
  have hi : i < P.length:=Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length:=Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx:=by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l,if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw=>hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v,hv,hvp,hvq⟩:=An run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=AU run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W,bit_W,hpi.2,hqj.2]; decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W,bit_W]; exact hw0 x hx
abbrev Index (α : Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs : List α) : Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid : Nat) (left right : Index α) : Index α := .node (.inr mid) left right
def BU : Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (BU fuel mid (xs.take mid)) (BU fuel (Nat.sub n mid) (xs.drop mid))
def toC16 (l : List α) : Index α:=BU 16 l.length l
def get16 : Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>nth xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then get16 l i else get16 r (Nat.sub i mid)
def Index.flatten : Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem Ap {tree : Index α} {i : Nat} {x : α} (h : get16 tree i = some x) :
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
abbrev Tabs:=List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV:=t.1
def Tabs.kws (t : Tabs) : List KwD:=t.2.1
def Tabs.perms (t : Tabs) : List (List Nat):=t.2.2.1
def Tabs.mts (t : Tabs) : List Nat:=t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat:=t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : Index CutV) (_kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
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
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match suffOr ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | []=>none
def AL (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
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
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else AL true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else AL true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else AL true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else AL true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else AL false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else AL false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,kbM) :: bs,_ :: bsWs,_ :: sfs,prefK,hs =>
    let sfAfter:=match sfs with | x :: _=>x | []=>0
    let kRest:=Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none=>none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _,_,_,_,hs=>some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,kaM) :: as,_ :: asWs,_ :: sfs,prefK,hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none=>none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _,_,_,_,hs=>some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw:=packU blkM pow2N w PM
  let vw:=Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo:=s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def Al (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : Index CutV) (kwms : Index KwM) (perms : List (List Nat)) (nx : Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs' => Al u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts,CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def Bh (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p=>Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts,CutP u R T c) (h : Bh T t = true) : TabsP u R T t:=by
  simp only [Bh,tbF_eq,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem CH {u R T t k next o rest a b ja jb i} {ct : Index CutV} {nx : Index (List Nat)} (ht : TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn : ∀ s ∈ next,AG u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx rest a b (nb o a b) ja jb i = true) :
    AG u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
    | none=>rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none=>rw [hp1,hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen,hall0⟩:=hi
        have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb,mem1 (permN l x) s = true:=by
          cases hel : l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0; exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0 : l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0; exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym; exact hsym.1
        rw [← Bb]
        apply CK l hsym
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
          have hgen : ∀ kr : List Nat,(kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _; exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,Bt l hlt5 he⟩
          exact hgen _ (CW nk)
        have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le hsub hcard]
        exact hn s (hnx ▸ Ap hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg : get16 ct i with
    | none=>rw [hg] at hi; exact Bool.noConfusion hi
    | some q=>rw [hg] at hi; exact CR (ht.1 q (hct ▸ Ap hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem Bc (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem AJ {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem AS {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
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
  have huw : uw < 2 ^ (M * N):=packU_lt N w P
  have hvw : vw < 2 ^ (M * N):=Ay N M (packVraw w (Q.map (Nat.pow 2))) (Ao w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu : u
    · simp only [vw',hu,Bool.cond_false,hall]; exact BN
    · simp only [vw',hu,Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [Az N M (packVraw w (Q.map (Nat.pow 2))) (Ao w Q) i j hi hj,BM w Q j hj]
  have hlt_idx : i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu : u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,BO hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte]; exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,tb_land,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,tb_xor,etu,etv']
    simp only [↓reduceIte]
theorem Bx (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_=>Bc u P Q
  | x :: xs,hxs=>by
    have ih:=Bx u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=AS (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [tb_lor,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact AJ hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using AJ hx ih
theorem Bd {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ BN
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [tb_land,BO hv_lt hlt_idx,eu,ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
  · rw [tb_xor,eu,ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
theorem AN (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset:=by
  ext v; cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn : ∀ sx ∈ next,AG u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    AG u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact CH ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact BS ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem Bj {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn : ∀ sx ∈ next,AG u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : AL u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    AG u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk : opOK u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup:=by
    have n1:=kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [kept,ite_true,List.mem_cons,not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W:=by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases CJ hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold AL at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length:=by
    have hp:=hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=next.length
  set cuts:=ct
  set kwms:=toC16 (t.kws.map mkKwM)
  set m0:=Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none=>rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none=>rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none=>rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (AJ hkR hkz) (AN (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) hkb; rwa [List.append_assoc] at h) (AN (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) hka; rwa [List.append_assoc] at h) (AN (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) (AJ hka hkb); rwa [List.append_assoc] at h) (AN (prefWs ++ bsWs) a b z true true) h1
theorem CB {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn : ∀ sx ∈ next,AG u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a,ua,va,kaM)) (hb : WInv u t.mts t.xts (b,ub,vb,kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    AG u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    Bj ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (AS ha) (AS hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else AL false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01 : o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=AQ hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=Bd (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_land,tb_lor,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land,tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=AQ hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=Bd (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_lor,tb_land,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor,tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else AL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else AL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none=>rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else AL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none=>rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=AQ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=kz_cov (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only; rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land,tb_land]; exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=AQ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=kz_cov (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only; rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor,tb_lor]; exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=AQ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@Ai ua ub _ ha.1) (@Ai va vb _ ha.2.1) (fun i j hi hj=>by
              rw [AW,AW,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=AQ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@Ai ub ua _ hb.1) (@Ai vb va _ hb.2.1) (fun i j hi hj=>by
              rw [AW,AW,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : Index CutV} {kwms : Index KwM}
    {perms : List (List Nat)} {nx : Index (List Nat)} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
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
      have htlWs : tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,WInv u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=Bx u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat),suffOr l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf; exact hsuf
        have hkR:=AJ hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none=>rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs,tlWs,Nat.lor prefK sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=AJ (AS hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out:=by
              rw [hst]; exact hgo
            obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,kRest,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : Index CutV} {kwms : Index KwM}
    {perms : List (List Nat)} {nx : Index (List Nat)} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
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
      have htlWs : tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,WInv u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat),suffOr l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none=>rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1:=by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=AJ (AS hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out:=by rw [hst]; exact hgo
            have res:=ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} {ct : Index CutV} {nx : Index (List Nat)} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn : ∀ sx ∈ next,AG u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs = some hs_out) :
    AG u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=Ag hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=CQ ha
    have lt:=(asc_ok ha).2
    have hTm : W T ∉ s.map W:=by
      intro hm; obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo:=s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s:=by
      rw [List.map_map]; exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo,WInv u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply CS ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac : a ≠ c:=fun h=>hab (by rw [h])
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
    have hne_xc : xa.1 ≠ xc.1:=by rw [exa,exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
        s [] winfo s (suffOr winfo) 0 hs = some hs_out:=by rw [← allM_eq]; exact h
    have hpairs:=goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (Bc u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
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
      exact CB ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
      have hfl:=CT hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem Aw {u R T E t k next} {ct : Index CutV} {nx : Index (List Nat)} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn : ∀ sx ∈ next,AG u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    Al u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold Al at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs with
    | none=>rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hct hnx hn h1
      · exact Aw hB ht hct hnx hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : Index CutV) (kwms : Index KwM) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem AD {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hf : Index.flatten cuts = t.cuts)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts (toC16 (t.kws.map mkKwM)):=by
  simp only [cfgChk,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem BG {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms} {nx : Index (List Nat)}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : (Index.flatten nx) = next)
    (h : Al u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact Aw hB ht ecuts hnx hI Wpart hs h
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat:=if T.testBit 0 then T ^^^ full else T
def AH : List Sig:=rootsW [0,1,2,3,4,5]
def sample (r : Row) (i : Fin 6) : Bool:=bit r (AH.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6=>AH.getD i.val zero) = AH:=rfl
theorem sampled (r : Row) : List.ofFn (sample r) = AH.map (bit r):=by rw [← theList,List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6=>(p : Nat).testBit i) = p:=by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp:=p.isLt
  have hb : ∀ (k : Nat),(if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k:=by
    intro k; rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem Bw (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩=>exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩=>exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩=>exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩=>exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩=>exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem Cb (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he : sample r = fun i : Fin 6=>r.val.testBit i.val:=funext (Bw r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,Cb]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates AH).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false:=by
  rw [← b_read,Bm _ _ _ (fun g hg=>(h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem Bo (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [Bw]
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
  have c0 : a0 ≤ 1:=by cases b0 <;> decide
  have c1 : a1 ≤ 1:=by cases b1 <;> decide
  have c2 : a2 ≤ 1:=by cases b2 <;> decide
  have c3 : a3 ≤ 1:=by cases b3 <;> decide
  have c4 : a4 ≤ 1:=by cases b4 <;> decide
  have c5 : a5 ≤ 1:=by cases b5 <;> decide
  rw [h1,h2,h3,h4,h5,Nat.mod_eq_of_lt (by omega),Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  match i with
  | ⟨0,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem CC (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i; rw [Bo]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem CE {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates AH).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x:=by
  have heq' : (execute C.gates AH).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← CC x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates,isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k AH.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b:=Ag hB
  have goalEq : (execute C.gates AH).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row:=⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp:=by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw : bit 0 (W T_raw) = false:=(bit_W 0 T_raw).trans hb0
      rw [ht,nrm_id hbw]
    · have hu : u = true:=h0.resolve_left (by rw [hb0]; exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full:=by simp only [Tp,hb0,ite_true]
      have hbw : bit 0 (W T_raw) = true:=(bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw,Bool.true_and,ite_true]
      apply bit_ext; intro r; rw [bit_neg,bit_W,bit_W]
      have hfr : full.testBit r.val = true:=by have:=r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor,hfr]; cases T_raw.testBit r.val <;> rfl
  have out:=get_rep (u:=u) (execute C.gates AH) C.output
  unfold Repr at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=extract (u:=u) C.gates AH legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold AH at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = AH.toFinset:=by
    ext a; constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact BA run AH a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0,1,2,3,4,5] E = true) (low : LowN u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k AH.toFinset:=by
  intro k small run
  have nd : AH.Nodup:=(Ag hB).2.2.1
  have steps:=list_run run AH nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=BI (Aa (Ag hB).2.2.2.2.2) steps (AH.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem CU (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem AX (gs : List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length:=hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length:=by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact CU g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,isNot g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [isNot,h,Bool.true_eq_false] at this
private lemma BF (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre,isNot x = false) ∧ (∀ x ∈ post,isNot x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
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
      have hz0 : gs.countP isNot = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma Au (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
private lemma At (p q : Nat) (hle : p &&& q = p) :
    ∀ i,(List.ofFn fun j : Fin 6=>p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6=>q.testBit j).getD i false = true:=by
  intro i hi
  have hi6 : i < 6:=by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i:=congrArg (fun z=>z.testBit i) hle
  rw [Nat.testBit_and,hi,Bool.true_and] at he
  exact he
private lemma Be {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length:=hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma Ad (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j=>wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j=>wa.getD j false) = true:=by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil=>simp only [List.map_nil,List.headD_nil,GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin,List.map_cons,List.headD_cons,GateOp.eval,Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true:=by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma Bk (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem BE {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0,1,2,3,4,5] E = true)
    (hf : LowN true [0,1,2,3,4,5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False:=by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [nm2OK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01 : p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot:=by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1:=by omega
    let x:=fun p : Nat=>List.ofFn fun i : Fin 6=>p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct]; unfold fOf; have:=ti_row ⟨p,hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,isNot g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        AX C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (At p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=BF C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not:=by cases hgo : g.op <;> simp only [isNot,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w : List Bool) (q : Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p : Nat=>pre.foldl stepW (x p)
      let gval:=fun p : Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit : ∀ p : Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p; unfold Circuit.wires; rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        AX pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (At p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        AX pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (At p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        AX pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (At p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW]; rw [Au,Au]; simp only [x,List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW]; rw [Au,Au]; simp only [x,List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false:=by
          by_contra hv2t
          have h2t : gval p2 = true:=by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have:=Ad g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false:=by
          by_contra hv3t
          have h3t : gval p3 = true:=by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have:=Ad g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23:=Be l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply AX post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true:=Ad g hgop hpre01 hv1
        have hstep01:=Be l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply AX post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum:=Bk C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=physical hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: hintWord base n (Nat.div w base)
def CV (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)
def mapCode (m i : Nat) : Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def mapValue (c r : Nat) : Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else tbF (xN (Nat.sub (Nat.div c 2) 1)) r ^^ tbF c 0
def mapRow (m r : Nat) : Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if mapValue (mapCode m i) r then Nat.pow 2 i else 0)) 0) 64

def BK (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat)
    (vs : List Nat) (m : Nat) (fl : Bool) : Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=mapCode m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>tbF (xN i) (mapRow m r) == mapValue c r)) &&
  (List.range 64).all (fun r=>let q:=mapRow m r; tbF d q && ((tbF T q ^^ fl) == tbF G r))
theorem mkMap {R T R' E' G d k vs m fl} (b : baseOK G R' E' = true) (lo : LowN true R' G k)
    (h : BK R T R' G d vs m fl = true) : As true R T (d,k,vs,fl):=by
  have bp:=Ag b
  simp only [BK,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,tbF_eq] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f : Row → Row:=fun r=>⟨mapRow m r,Nat.mod_lt _ (by decide)⟩
  have hd (r : Row) : bit (f r) (W d) = true:=(bit_W _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ rootsW R,AC true ((rootsW R').map observe) (AF f (observe a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=mapCode m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = mapValue c r at he
    cases hc : Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [bit_W]
      exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad; cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av : AC true ((rootsW R').map observe) (observe (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e : AF f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ tbF c 0)
        rw [bit_W,bit_W]
        exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_false,j,tbF_eq])
      rw [e]
      cases hp : tbF c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact AY rfl av
  have e : AF f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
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
      have hh:=AY rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
def U (b n : Nat) (ws : List Nat) : List Nat:=CV b n ws
def WX (len b n : Nat) (ws : List Nat) : Index Nat :=
  toC16 ((U b n ws).take len)
def AV (w : Nat) : Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def C (stride len b n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) :=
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
def JC (base : Nat) : Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let rest:=Nat.div w base
    let gates:=(hintWord 256 count rest).map AV
    (Nat.div head 8,gates) :: JC base fuel (Nat.div rest (Nat.pow 256 count))
def wireRows (dict : Index Nat) (bound : Nat) : List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x bound then wireRows dict bound xs ((get16 dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: wireRows dict bound xs ((row.take (Nat.sub x bound)).reverse)
def F (dict : Index Nat) (bound : Nat) (ws : List Nat) : List (List Nat) :=
  wireRows dict bound ws []
abbrev L:=LevelN true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=CF true
theorem A {T k d e} (hd : L T k d) (he : L T k e) : L T k (d ++ e):=BX hd he
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx : Index (List Nat)}
    (hc : DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp : L T k prev) (hn : nl = prev.length) (hx : Index.flatten nx = prev)
    (d : List (List Nat)) (hs : List Nat)
    (h : Al true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx d hs = true) :
    L T (k + 1) d :=
  BG hs hc hp hn hx h
abbrev Code:=BinaryTree (Option Nat)
abbrev V (value : Nat) : Code := .node (some value) .nil .nil
abbrev J (left right : Code) : Code := .node none left right
def BR : Nat → Nat → List Nat → List Code → Code
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let rest:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>BR fuel rest more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>BR fuel rest xs (J l r :: more)
      | _ => .nil
def K (len shape b n : Nat) (ws : List Nat) : Code :=
  BR len shape (U b n ws) []
def readCode : Code → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then readCode l (Nat.div w 2) else readCode r (Nat.div w 2)
def BW (tree : Code) (escape b : Nat) : Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,rest):=readCode tree w
      if Nat.beq v escape then Nat.mod rest b :: BW tree escape b fuel (Nat.div rest b)
      else v :: BW tree escape b fuel rest
def Y (tree : Code) (escape b : Nat) (ws : List Nat) : List Nat :=
  ws.flatMap (BW tree escape b 512)
def G (base : Nat) (pairs : Index (Nat × Nat)) (tokens : List Nat) : List Nat :=
  tokens.flatMap fun h =>
    if Nat.blt h base then [h]
    else match get16 pairs (Nat.sub h base) with
      | some (a,b)=>[a,b]
      | none=>[]
def BT (stop : Nat) : List Nat → List Nat → List (List Nat)
  | [],_=>[]
  | x :: xs,acc =>
    if Nat.beq x stop then acc.reverse :: BT stop xs []
    else BT stop xs (x :: acc)
def MX (stop len b n : Nat) (ws : List Nat) : Index (List Nat) :=
  toC16 (BT stop ((U b n ws).take len) [])
def GX (base : Nat) (macros : Index (List Nat)) (tokens : List Nat) : List Nat :=
  tokens.flatMap fun h =>
    if Nat.blt h base then [h] else (get16 macros (Nat.sub h base)).getD []
abbrev AA R T (ss : List SliceD) := ∀ s ∈ ss,As true R T s
theorem zNil {R T} : AA R T []:=fun _ h=>by cases h
theorem zCons {R T s ss} (h : As true R T s) (hs : AA R T ss) :
    AA R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem zAppend {R T a b} (ha : AA R T a) (hb : AA R T b) :
    AA R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=baseOK T R E = true
abbrev Lo R T k:=LowN true R T k
abbrev Cf R T E (t : Tabs) q p n ct :=
  DagCfg true R T E t q q (2 ^ n - 1) p n (2 ^ n) (mkRep n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def cutIndex (z : List SliceD) : Index (Nat × List (Nat × Nat × Nat)) → Index CutV
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (mkCut true z))
  | .node (.inr k) l r=>Index.branch k (cutIndex z l) (cutIndex z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem AB (z b) : Index.flatten (cutIndex z b) = (Index.flatten b).map (mkCut true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [cutIndex,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd : Index Nat:=WX 284 18446744073709551616 32 [0xfff00000fff00000ff000000ff000000f0f00000f0f00000eeee0000eeee0000eeaa0000eeaa0000ccccf000fccc0000cccccc00cccc0000ccccc0c0cccc0000cccc0f00cfcc0000cccc0c0ccccc0000cccc0000cccc0000aeee0000aeee0000aeae0000aeae0000aaaacccceeee0000aaaa0000aaaa000022220000222200000000ffffcccc00000000ff00ff0000000000fcfcfcfc00000000f0f0fff000000000f0f0f0f000000000f000f00000000000cccceeee00000000cccccccc00000000cccc000000000000cc00cc0000000000c0c0c0c000000000aaaaaaaa00000000a0a0aaaa000000000f000f00000000000c0c0c0c000000000000aaaa,0xcccaeee0cccaeee0ccc0ccc0ccc0ccc0ccc00cc0ccc00cc0ccc00000ccc00000c0cffff0c0caeae0c0cfcfc0c0cfcfc0c0ceeee0c0ceeee0c0ccccc0c0ccccc0c0caeae0c0caeae0c0caaaa0c0caaaa0c0c22220c0c22220c0c0c0ccccc0c0c0c0c0c0c0c0ccccc0c0c0c0c0c0c0c0c0c0c00000c0c00000c00cccc0c00cccc0c00aeaa0c00aeaa0c000f000c000f000c000c000c000c000a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0808aaaa0808aaaa00ffffff00cccccc00ffffff00aaaaaa00f0f0f000f0f0f000f000f000f000f000eeeeee00eeeeee00cccccc00cccccc00cc0ccc00cc0ccc00aaaaaa00aaaaaa0000ffff0000aeae0000ffff0000aaaa,0x33ffcccc33ffcccc33ff000033ff00003333ffff2222aaaa3300ff003300ff003300330033003300323232323232323230f0f0f030f0f0f030f030f030f030f03030f0f03030f0f030303030303030302e2e2e2e2e2e2e2e2a2a2a2a2a2a2a2a2222aaaa2222aaaa22222222222222220fff0ccc0fff0ccc0fff00000fff00000fcccfcc0fcccfcc0f0fffff0a0aaaaa0f0faaaa0f0faaaa0f0f0f0f0c0c0c0c0f0f0c0c0f0f0c0c0f0f00000f0f00000f00ffff0c00cccc0f00ff000f00ff000f00aaaa0f00aaaa0f000f00cf00cf000f000f00cf000f000f000f000f000f000f0000000f0000000e0eeeee0e0eeeee0e00eeee0e00eeee0ccccccc0ccccccc,0xc0c00000c0c00000c000e0a0c000e0a0c000ccccc000ccccc000c000c000c000b0b0b0b0b0b0b0b0afaaafaaafaaafaaaeeeaeeeaeeeaeeeaeaeeeeeaeaeeeeeaeaeaeaeaeaeaeaeaaeeeeeeaaeeeeeeaaaafffaaaaafffaaaaaaaaaaaaaaaaaaaaaaaaa22222222aaaaaaaa0000aaaaaaaa000aaaaa000aaa222222aa222222aa00aa00aa00aa00a8a8a8a8a8a8a8a8a2a2a2a2a2a2a2a2a2a22222a2a22222a222a222a222a222a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a000aaaaa000aaaa8888aaaa8888aaaa888888888888888850505050505050504c4c4c4c4c4c4c4c44444444444444443f3fcccc3f3fcccc3f3f00003f3f00003f003f003f003f00,0xccccccccc0c0c0c0cccccccc0ccc0ccccccccccc0c0ccccccccccccc0c0c0c0ccccccccc00cccccccccccccc00cc00cccccccccc0000ccccccccc0c0ccccc0c0ccccc000ccccc000cccc0c0ccccc0c0ccccc00cccccc00cccccc0000cccc0000ccc0c0c0ccc0c0c0cc00ffffcc00eeaacc00ff00cc00ff00cc00fcf0cc00fcf0cc00eeaacc00eeaacc00cc00cc00cc00cc00aaaacc00aaaacc000000cc000000c0f0c0f0c0f0c0f0c0cceaeec0cceaeec0ccccccc0ccccccc0ccc0ccc0ccc0ccc0c0ffffc0c0eaeac0c0ffc0c0c0ffc0c0c0f0f0c0c0f0f0c0c0eeeec0c0eeeec0c0eaeac0c0eaeac0c0ccccc0c0ccccc0c0ccc0c0c0ccc0c0c0c0c0c0c0c0c0,0xf0f0f0f000f000f0f0f0f0f00000f0f0f0f0c0c0f0f0c0c0f0f05050f0f05050f0f03030f0f03030f0f00000f0f00000f0303030f0303030f000ff00f000ff00f000fcccf000fcccf000f000f000f000eeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaeeaaeeaaeeaaeeaaececececececececeaeaeeeeeaeaeeeeeaeaeaeaeaeaeaeae2e2e2e2e2e2e2e2e0e0eeeee0e0eeeee000eeeee000eeeed0d0d0d0d0d0d0d0cfcfcccccfcfcccccf00cf00cf00cf00cf000f00cf000f00cccceeeecccceeeecccceeeec0c0eaeacccceeee0c0caeaecccceeee00ccaaeeccccccccececeeeecccccccccccccccccccccccccccc0000ccccccccc0ccc0ccccccccccc0c0cccc,0xff000000ff000000fcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcf0fcf0fcf0fcf0fcf0f0f0fcf0f0f0fcf0cc00fcf0cc00fcccfcccfcccfcccfcccf000fcccf000fc00fc00fc00fc00fafafafafafafafafafaaaaafafaaaaaf3f3f3f300000000f3f3ccccf3f3ccccf3f30000f3f30000f333f000f333f000f333c000f333c000f3330000f3330000f300f300f300f300f2f2f2f2f2f2f2f2f0ff0000f0ff0000f0f0ffffc0c0ccccf0f0ffffa0a0aaaaf0f0ffff00000000f0f0fff0f0f0fff0f0f0fcfcf0f0fcfcf0f0fafaf0f0fafaf0f0f0f0fff0fff0f0f0f0f0fcfcfcfcf0f0f0f0fcfcf0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f03030f0f0,0xffffffff0000ccccffffffff0000aaaaffffffff00002222ffffffff00000000fffff0f0fffff0f0fffff000fffff000ffffccccffffccccffffccccf0ffc0ccffffcccc3333ccccffffcccc0fff0cccffffcc00ffffcc00ffffc0c0ffffc0c0ffffaaaaffffaaaaffff2222ffff2222ffff0cccffff0cccffff0c0cffff0c0cffff00f0ffff00f0ffff0000ffff0000ffff0000f0f00000ffff00000f0f0000ffff000000ff0000fff0fff0fff0fff0fff0f0f0fff0f0f0ffc0c0c0ffc0c0c0ffaaaaaaffaaaaaaff00ff00ff00ff00ff00ff00f000f000ff00ff00cc00cc00ff00ff000f000f00ff00ff000000ff00ff00cc00ff00cc00ff003300ff003300,0xffffffffffff0000fffffffff0f0f0f0fffffffff0f00000fffffffff000f000ffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0ccccffffffffc0c0c0c0ffffffffc0c00000ffffffffaeaeaeaeffffffffaaaaaaaaffffffffa0a0aaaaffffffff2222aaaaffffffff22222222ffffffff0f0f0c0cffffffff0f0f0000ffffffff0f000f00ffffffff0c0c0c0cffffffff0c0c0000ffffffff0c000c00ffffffff0a0aaaaaffffffff0a0a0a0affffffff00ccccccffffffff00aaaaaaffffffff0000ff00ffffffff0000f0f0]
def n0T:=0x2828282828282828
def n0R : List Nat:=[0,1,2]
def n0E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem n0B : Bp n0T n0R n0E:=by decide +kernel
def n0Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : AA n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t : Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 2 6 n0X:=AD n0B n0tp (AB _ _) (by decide +kernel)
def n0w : Code:=K 17 0x1d264 512 455 [0x743494a38c251998572c]
def n0d1:=F Wd 284 (Y n0w 300 512 [0x36a9c])
def n0x1:=(B n0d1)
def n0d2:=F Wd 284 (Y n0w 300 512 [0x27abbc])
def n0x2:=(B n0d2)
def n0d3:=F Wd 284 ((U 256 64 [0xc2a374]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 4:=by
  have f1:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 0) rfl rfl
  have q1 : L n0T 1 n0d1:=(f1 n0d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n0d1.length:=by decide +kernel
  have f2:=S n0cfg (nx:=n0x1) q1 e1 rfl
  have q2 : L n0T 2 n0d2:=(f2 n0d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n0d2.length:=by decide +kernel
  have f3:=S n0cfg (nx:=n0x2) q2 e2 rfl
  have q3 : L n0T 3 n0d3:=(f3 n0d3 (U 4 256 [0x39]) (by decide +kernel))
  exact AE n0B q3 (by decide +kernel)
def n1T:=0x880088008800880
def n1R : List Nat:=[0,1,2,3]
def n1E : List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem n1B : Bp n1T n1R n1E:=by decide +kernel
def n1z0 : List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n1Z : List SliceD:=n1z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : AA n1R n1T n1Z :=
  (show AA n1R n1T n1z0 from zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zNil))
def n1C:=(BC (JC 16 5 0x4214012212010))
def n1X:=cutIndex n1Z n1C
def n1t : Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[],[7,11],[0,1,2,3,4,5,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 5 2 14 n1X:=AD n1B n1tp (AB _ _) (by decide +kernel)
def n1w : Code:=K 9 0x1c4 512 455 [0xa33a4b1ccc2]
def n1d4:=F Wd 284 (Y n1w 300 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 5:=by
  have f4:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 3) rfl rfl
  have q4 : L n1T 4 n1d4:=(f4 n1d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact AE n1B q4 (by decide +kernel)
def n2T:=0x8282828282828282
def n2R : List Nat:=[0,1,2]
def n2E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5)]
theorem n2B : Bp n2T n2R n2E:=by decide +kernel
def n2Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : AA n2R n2T n2Z :=
  zNil
def n2C:=(BC [])
def n2X:=cutIndex n2Z n2C
def n2t : Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 0 2 6 n2X:=AD n2B n2tp (AB _ _) (by decide +kernel)
def n2w : Code:=K 13 0x1c94 512 455 [0x3094666159d2591c]
def n2d1:=F Wd 284 ((U 128 73 [0x332b]).take 2)
def n2x1:=(B n2d1)
def n2d2:=F Wd 284 (Y n2w 300 512 [0xfa871])
def n2x2:=(B n2d2)
def n2d3:=F Wd 284 ((U 256 64 [0xc2a374]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 4:=by
  have f1:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 0) rfl rfl
  have q1 : L n2T 1 n2d1:=(f1 n2d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n2d1.length:=by decide +kernel
  have f2:=S n2cfg (nx:=n2x1) q1 e1 rfl
  have q2 : L n2T 2 n2d2:=(f2 n2d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 2 = n2d2.length:=by decide +kernel
  have f3:=S n2cfg (nx:=n2x2) q2 e2 rfl
  have q3 : L n2T 3 n2d3:=(f3 n2d3 (U 4 256 [0x39]) (by decide +kernel))
  exact AE n2B q3 (by decide +kernel)
def n3T:=0x606060606060606
def n3R : List Nat:=[0,1,2]
def n3E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n3B : Bp n3T n3R n3E:=by decide +kernel
def n3Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : AA n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t : Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 0 2 6 n3X:=AD n3B n3tp (AB _ _) (by decide +kernel)
def n3w : Code:=K 17 0x1d264 512 455 [0xc26b0ca38de519d0572c]
def n3d1:=F Wd 284 (Y n3w 300 512 [0x26e9c])
def n3x1:=(B n3d1)
def n3d2:=F Wd 284 (Y n3w 300 512 [0x27abf4])
def n3x2:=(B n3d2)
def n3d3:=F Wd 284 ((U 256 64 [0xc2a374]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 4:=by
  have f1:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 0) rfl rfl
  have q1 : L n3T 1 n3d1:=(f1 n3d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n3d1.length:=by decide +kernel
  have f2:=S n3cfg (nx:=n3x1) q1 e1 rfl
  have q2 : L n3T 2 n3d2:=(f2 n3d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n3d2.length:=by decide +kernel
  have f3:=S n3cfg (nx:=n3x2) q2 e2 rfl
  have q3 : L n3T 3 n3d3:=(f3 n3d3 (U 4 256 [0x93]) (by decide +kernel))
  exact AE n3B q3 (by decide +kernel)
def n4T:=0xeaaeeaaeeaaeeaae
def n4R : List Nat:=[0,1,2,3]
def n4E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4z0 : List SliceD:=[(0xcccc,4,[2,3,0],true)]
def n4Z : List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : AA n4R n4T n4Z :=
  (show AA n4R n4T n4z0 from zCons (mkMap (m:=0x4216) n3B n3L (by decide +kernel)) (zNil))
def n4C:=(BC (JC 16 5 0x4614514214110))
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,2,3,5,7,9,11,13,14,15],[0,4,6,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 5 10 6 n4X:=AD n4B n4tp (AB _ _) (by decide +kernel)
def n4w : Code:=K 9 0x1c4 512 455 [0xa33a4b1ccc2]
def n4d4:=F Wd 284 (Y n4w 300 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 5:=by
  have f4:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 3) rfl rfl
  have q4 : L n4T 4 n4d4:=(f4 n4d4 (U 8 170 [0x23440]) (by decide +kernel))
  exact AE n4B q4 (by decide +kernel)
def n5T:=0xbcbcbcbcbcbcbcbc
def n5R : List Nat:=[0,1,2]
def n5E : List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : AA n5R n5T n5Z :=
  zNil
def n5C:=(BC [])
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 0 5 3 n5X:=AD n5B n5tp (AB _ _) (by decide +kernel)
def n5w : Code:=K 15 0x7914 512 455 [0x3a198c8636128e591c]
def n5d1:=F Wd 284 ((U 256 64 [0xc264]).take 2)
def n5x1:=(B n5d1)
def n5d2:=F Wd 284 (Y n5w 300 512 [0xb3863])
def n5x2:=(B n5d2)
def n5d3:=F Wd 284 ((U 256 64 [0xc2a374]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 4:=by
  have f1:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 0) rfl rfl
  have q1 : L n5T 1 n5d1:=(f1 n5d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n5d1.length:=by decide +kernel
  have f2:=S n5cfg (nx:=n5x1) q1 e1 rfl
  have q2 : L n5T 2 n5d2:=(f2 n5d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 2 = n5d2.length:=by decide +kernel
  have f3:=S n5cfg (nx:=n5x2) q2 e2 rfl
  have q3 : L n5T 3 n5d3:=(f3 n5d3 (U 4 256 [0xb1]) (by decide +kernel))
  exact AE n5B q3 (by decide +kernel)
def n6T:=0xacacacacacacacac
def n6R : List Nat:=[0,1,2]
def n6E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : AA n6R n6T n6Z :=
  zNil
def n6C:=(BC [])
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 0 4 4 n6X:=AD n6B n6tp (AB _ _) (by decide +kernel)
def n6d2:=F Wd 284 ((U 256 64 [0xc2a374]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 3:=by
  have f2:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 1) rfl rfl
  have q2 : L n6T 2 n6d2:=(f2 n6d2 (U 2 512 []) (by decide +kernel))
  exact AE n6B q2 (by decide +kernel)
def n7T:=0xace0ace0ace0ace0
def n7R : List Nat:=[0,1,2,3]
def n7E : List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
def n7Z : List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : AA n7R n7T n7Z :=
  (show AA n7R n7T n7z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n6B n6L (by decide +kernel)) (zNil))))
def n7C:=(BC (JC 32 5 0x8208d2409))
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[]],[5,6,7,10,11,13,15],[0,1,2,3,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 5 7 9 n7X:=AD n7B n7tp (AB _ _) (by decide +kernel)
def n7w : Code:=K 21 0x1e8e44 512 455 [0x47258b6519e8ca441f1d1ccc2]
def n7d3:=F Wd 284 (Y n7w 300 512 [0x187df825])
def n7x3:=(B n7d3)
def n7d4:=F Wd 284 (Y n7w 300 512 [0x60ecfc36fc335])
def n7x4:=(B n7d4)
def n7d5:=F Wd 284 (Y n7w 300 256 [0x619])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 6:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3 : L n7T 3 n7d3:=(f3 n7d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n7d3.length:=by decide +kernel
  have f4:=S n7cfg (nx:=n7x3) q3 e3 rfl
  have q4 : L n7T 4 n7d4:=(f4 n7d4 (U 8 170 [0xa89126]) (by decide +kernel))
  have e4 : 3 = n7d4.length:=by decide +kernel
  have f5:=S n7cfg (nx:=n7x4) q4 e4 rfl
  have q5 : L n7T 5 n7d5:=(f5 n7d5 (U 8 170 [0xadf49b4924a3734924492]) (by decide +kernel))
  exact AE n7B q5 (by decide +kernel)
def n8T:=0x9898989898989898
def n8R : List Nat:=[0,1,2]
def n8E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : AA n8R n8T n8Z :=
  zNil
def n8C:=(BC [])
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 0 3 5 n8X:=AD n8B n8tp (AB _ _) (by decide +kernel)
def n8w : Code:=K 15 0x7914 512 455 [0x6b308b4563a28e591c]
def n8d1:=F Wd 284 ((U 128 73 [0x3a5a]).take 2)
def n8x1:=(B n8d1)
def n8d2:=F Wd 284 (Y n8w 300 512 [0xfc893])
def n8x2:=(B n8d2)
def n8d3:=F Wd 284 ((U 256 64 [0xc2a374]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 4:=by
  have f1:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 0) rfl rfl
  have q1 : L n8T 1 n8d1:=(f1 n8d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n8d1.length:=by decide +kernel
  have f2:=S n8cfg (nx:=n8x1) q1 e1 rfl
  have q2 : L n8T 2 n8d2:=(f2 n8d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 2 = n8d2.length:=by decide +kernel
  have f3:=S n8cfg (nx:=n8x2) q2 e2 rfl
  have q3 : L n8T 3 n8d3:=(f3 n8d3 (U 4 256 [0x39]) (by decide +kernel))
  exact AE n8B q3 (by decide +kernel)
def n9T:=0x8280828082808280
def n9R : List Nat:=[0,1,2,3]
def n9E : List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9z0 : List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n9Z : List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : AA n9R n9T n9Z :=
  (show AA n9R n9T n9z0 from zCons (mkMap (m:=0x6421) n8B n8L (by decide +kernel)) (zNil))
def n9C:=(BC (JC 16 5 0x4714514314110))
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[7,9,15],[0,1,2,3,4,5,6,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 5 3 13 n9X:=AD n9B n9tp (AB _ _) (by decide +kernel)
def n9w : Code:=K 9 0x1c4 512 455 [0xa33a4b1ccc2]
def n9d4:=F Wd 284 (Y n9w 300 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 5:=by
  have f4:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 3) rfl rfl
  have q4 : L n9T 4 n9d4:=(f4 n9d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact AE n9B q4 (by decide +kernel)
def n10T:=0xaac2aac2aac2aac2
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,3,11)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10z0 : List SliceD:=[(0xaaaa,4,[1,2,3],true),(0xcccc,3,[0,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff,4,[1,2,0],false)]
def n10Z : List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : AA n10R n10T n10Z :=
  (show AA n10R n10T n10z0 from zCons (mkMap (m:=0x6421) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x426) n8B n8L (by decide +kernel)) (zNil)))))
def n10C:=(BC (JC 32 4 0xc0208))
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[[]],[1,6,7,9,11,13,15],[0,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 4 7 9 n10X:=AD n10B n10tp (AB _ _) (by decide +kernel)
def n10w : Code:=K 11 0x724 512 455 [0x1467496201ccc2]
def n10d4:=F Wd 284 (Y n10w 300 256 [0x31cb])
def n10x4:=(B n10d4)
def n10d5:=F Wd 284 ((U 256 64 [0xe6c2a374]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 6:=by
  have f4:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 3) rfl rfl
  have q4 : L n10T 4 n10d4:=(f4 n10d4 (U 2 512 [0x0]) (by decide +kernel))
  have e4 : 1 = n10d4.length:=by decide +kernel
  have f5:=S n10cfg (nx:=n10x4) q4 e4 rfl
  have q5 : L n10T 5 n10d5:=(f5 n10d5 (U 8 170 [0x2db2c36c304449244a402]) (by decide +kernel))
  exact AE n10B q5 (by decide +kernel)
def n11T:=0x1990199019901990
def n11R : List Nat:=[0,1,2,3]
def n11E : List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11z0 : List SliceD:=[(0xaaaa,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false),(0xf0f0,4,[3,0,1],true),(0xff,4,[2,0,1],false),(0xff00,4,[2,0,1],true)]
def n11Z : List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : AA n11R n11T n11Z :=
  (show AA n11R n11T n11z0 from zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2164) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x264) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x1264) n5B n5L (by decide +kernel)) (zNil)))))))
def n11C:=(BC (JC 64 6 0x810228600))
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[]],[4,7,8,11,12],[0,1,2,3,5,6,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 6 5 11 n11X:=AD n11B n11tp (AB _ _) (by decide +kernel)
def n11w : Code:=K 11 0x724 512 455 [0x1467496199ccc2]
def n11d5:=F Wd 284 (Y n11w 300 256 [0x31d9])
def n11x5:=(B n11d5)
def n11d6:=F Wd 284 ((U 256 64 [0xe6c2a374]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 7:=by
  have f5:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 4) rfl rfl
  have q5 : L n11T 5 n11d5:=(f5 n11d5 (U 8 170 [0x600a9584c003]) (by decide +kernel))
  have e5 : 1 = n11d5.length:=by decide +kernel
  have f6:=S n11cfg (nx:=n11x5) q5 e5 rfl
  have q6 : L n11T 6 n11d6:=(f6 n11d6 (U 8 170 [0x28ca9584ca9584c0c6]) (by decide +kernel))
  exact AE n11B q6 (by decide +kernel)
def n12T:=0x88fa88fa88fa88fa
def n12R : List Nat:=[0,1,2,3]
def n12E : List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : AA n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 0 8 8 n12X:=AD n12B n12tp (AB _ _) (by decide +kernel)
def n12d3:=F Wd 284 ((U 256 64 [0xe6c2a374]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 4:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  exact AE n12B q3 (by decide +kernel)
def n13T:=0xbc00bc00bc00bc
def n13R : List Nat:=[0,1,2,3]
def n13E : List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n13Z : List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : AA n13R n13T n13Z :=
  (show AA n13R n13T n13z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zNil))
def n13C:=(BC (JC 16 5 0x4614514214110))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[2,3,4,5,7],[0,1,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 5 5 11 n13X:=AD n13B n13tp (AB _ _) (by decide +kernel)
def n13d4:=F Wd 284 ((U 256 64 [0xe6c2a374]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 5:=by
  have f4:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 3) rfl rfl
  have q4 : L n13T 4 n13d4:=(f4 n13d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact AE n13B q4 (by decide +kernel)
def n14T:=0xa88aa88aa88aa88a
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : AA n14R n14T n14Z :=
  (show AA n14R n14T n14z0 from zCons (mkMap (m:=0x4261) n3B n3L (by decide +kernel)) (zNil))
def n14C:=(BC (JC 16 5 0x4614514214110))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[1,3,7,11,13,15],[0,2,4,5,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 5 6 10 n14X:=AD n14B n14tp (AB _ _) (by decide +kernel)
def n14d4:=F Wd 284 ((U 256 64 [0xe6c2a374]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 5:=by
  have f4:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 3) rfl rfl
  have q4 : L n14T 4 n14d4:=(f4 n14d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact AE n14B q4 (by decide +kernel)
def n15T:=0x6e606e606e606e6
def n15R : List Nat:=[0,1,2,3]
def n15E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,5,13)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0xaaaa,3,[3,1,2],true),(0xcccc,3,[3,0,2],true),(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
def n15Z : List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : AA n15R n15T n15Z :=
  (show AA n15R n15T n15z0 from zCons (mkMap (m:=0x2641) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x2614) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x264) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n3B n3L (by decide +kernel)) (zNil)))))
def n15C:=(BC (JC 32 7 0x11c60411664092018))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[],[0]],[1,2,5,6,7,9,10],[0,3,4,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 7 7 9 n15X:=AD n15B n15tp (AB _ _) (by decide +kernel)
def n15w : Code:=K 19 0x764a4 512 455 [0x146693315056748e4b1ccc2]
def n15d3:=F Wd 284 ((U 256 64 [0xe6c2a354]).take 4)
def n15x3:=(B n15d3)
def n15d4:=F Wd 284 (Y n15w 300 512 [0x31eee63d5cc7a3])
def n15x4:=(B n15d4)
def n15d5:=F Wd 284 ((U 256 64 [0xe6c2a374]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 6:=by
  have f3:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 2) rfl rfl
  have q3 : L n15T 3 n15d3:=(f3 n15d3 (U 4 256 [0x3]) (by decide +kernel))
  have e3 : 1 = n15d3.length:=by decide +kernel
  have f4:=S n15cfg (nx:=n15x3) q3 e3 rfl
  have q4 : L n15T 4 n15d4:=(f4 n15d4 (U 16 128 [0x4821650]) (by decide +kernel))
  have e4 : 3 = n15d4.length:=by decide +kernel
  have f5:=S n15cfg (nx:=n15x4) q4 e4 rfl
  have q5 : L n15T 5 n15d5:=(f5 n15d5 (U 16 128 [0x5020202a2c101017191218]) (by decide +kernel))
  exact AE n15B q5 (by decide +kernel)
def n16T:=0x9998999899989998
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : AA n16R n16T n16Z :=
  (show AA n16R n16T n16z0 from zCons (mkMap (m:=0x6042) n8B n8L (by decide +kernel)) (zNil))
def n16C:=(BC (JC 16 5 0x4714514314110))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[3,4,7,8,11,12,15],[0,1,2,5,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 5 7 9 n16X:=AD n16B n16tp (AB _ _) (by decide +kernel)
def n16d4:=F Wd 284 ((U 256 64 [0xe6c2a374]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 5:=by
  have f4:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 3) rfl rfl
  have q4 : L n16T 4 n16d4:=(f4 n16d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact AE n16B q4 (by decide +kernel)
def n17T:=0x8282828082828280
def n17R : List Nat:=[0,1,2,3,4]
def n17E : List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,1,17)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17z0 : List SliceD:=[(0xff00ff,5,[0,1,2,4],false)]
def n17Z : List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : AA n17R n17T n17Z :=
  (show AA n17R n17T n17z0 from zCons (mkMap (m:=0x80642) n9B n9L (by decide +kernel)) (zNil))
def n17C:=(BC (JC 16 11 0x6b16916716516216014214012212010))
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[7,9,15,17,23,25,31],[0,1,2,3,4,5,6,8,10,11,12,13,14,16,18,19,20,21,22,24,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 11 7 25 n17X:=AD n17B n17tp (AB _ _) (by decide +kernel)
def n17w : Code:=K 11 0x724 512 455 [0x1ccc2519d258ee]
def n17d5:=F Wd 284 (Y n17w 300 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 6:=by
  have f5:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 4) rfl rfl
  have q5 : L n17T 5 n17d5:=(f5 n17d5 (U 16 128 [0xa900870065004321]) (by decide +kernel))
  exact AE n17B q5 (by decide +kernel)
def n18T:=0x2c202c202c202c2
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18z0 : List SliceD:=[(0xff,4,[1,2,0],false)]
def n18Z : List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : AA n18R n18T n18Z :=
  (show AA n18R n18T n18z0 from zCons (mkMap (m:=0x426) n8B n8L (by decide +kernel)) (zNil))
def n18C:=(BC (JC 16 5 0x471451431411))
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,6,7,9],[0,2,3,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 5 4 12 n18X:=AD n18B n18tp (AB _ _) (by decide +kernel)
def n18d4:=F Wd 284 ((U 256 64 [0xe6c2a374]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 5:=by
  have f4:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 3) rfl rfl
  have q4 : L n18T 4 n18d4:=(f4 n18d4 (U 8 170 [0x924688]) (by decide +kernel))
  exact AE n18B q4 (by decide +kernel)
def n19T:=0xebeaebeaebeaebea
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0xff00,4,[1,2,0],true)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : AA n19R n19T n19Z :=
  (show AA n19R n19T n19z0 from zCons (mkMap (m:=0x1426) n3B n3L (by decide +kernel)) (zNil))
def n19C:=(BC (JC 16 5 0x461451421411))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,3,5,6,7,8,9,11,13,14,15],[0,2,4,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 5 11 5 n19X:=AD n19B n19tp (AB _ _) (by decide +kernel)
def n19d4:=F Wd 284 ((U 256 64 [0xe6c2a374]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 5:=by
  have f4:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 3) rfl rfl
  have q4 : L n19T 4 n19d4:=(f4 n19d4 (U 8 170 [0x24924688]) (by decide +kernel))
  exact AE n19B q4 (by decide +kernel)
def n20T:=0xaaaefaaeaaaefaae
def n20R : List Nat:=[0,1,2,3,4]
def n20E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10),(4,12,28)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false)]
def n20Z : List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : AA n20R n20T n20Z :=
  (show AA n20R n20T n20z0 from zCons (mkMap (m:=0x86420) n18B n18L (by decide +kernel)) (zNil))
def n20C:=(BC (JC 16 9 0x6a16816616414214112212110))
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[1,2,3,5,7,9,11,12,13,14,15,17,18,19,21,23,25,27,29,31],[0,4,6,8,10,16,20,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 9 20 12 n20X:=AD n20B n20tp (AB _ _) (by decide +kernel)
def n20w : Code:=K 11 0x724 512 455 [0x1ccc2519d258ee]
def n20d5:=F Wd 284 (Y n20w 300 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 6:=by
  have f5:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 4) rfl rfl
  have q5 : L n20T 5 n20d5:=(f5 n20d5 (U 16 128 [0x8765432100000000]) (by decide +kernel))
  exact AE n20B q5 (by decide +kernel)
def n21T:=0xa88aa888a88aa888
def n21R : List Nat:=[0,1,2,3,4]
def n21E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,1,17)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0xaaaaaaaa,5,[1,2,3,4],false)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : AA n21R n21T n21Z :=
  (show AA n21R n21T n21z0 from zCons (mkMap (m:=0x86421) n19B n19L (by decide +kernel)) (zNil))
def n21C:=(BC (JC 16 11 0x6b16916716516316114314112312110))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[3,7,11,13,15,17,19,23,27,29,31],[0,1,2,4,5,6,8,9,10,12,14,16,18,20,21,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 11 11 21 n21X:=AD n21B n21tp (AB _ _) (by decide +kernel)
def n21w : Code:=K 11 0x724 512 455 [0x1ccc2519d258ee]
def n21d5:=F Wd 284 (Y n21w 300 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 6:=by
  have f5:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 4) rfl rfl
  have q5 : L n21T 5 n21d5:=(f5 n21d5 (U 16 128 [0xa98765432100000000]) (by decide +kernel))
  exact AE n21B q5 (by decide +kernel)
def n22T:=0xaaaef00eaaaef00e
def n22R : List Nat:=[0,1,2,3,4]
def n22E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,5,21)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0x22222222,4,[2,3,4],true),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,6,[2,3,4,0],true),(0xf0f0f0f,4,[0,4,1,3],false),(0x30303030,3,[0,3,4],false),(0xff00ff,4,[0,4,1,2],false),(0x33003300,3,[0,2,4],false)]
def n22z1 : List SliceD:=[(0xffff,5,[2,3,0,1],false)]
def n22Z : List SliceD:=(n22z0 ++ n22z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : AA n22R n22T n22Z :=
  (zAppend (show AA n22R n22T n22z0 from zCons (mkMap (m:=0x86420) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x64201) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x64218) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x48062) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x64102) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x40862) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x61402) n6B n6L (by decide +kernel)) (zNil))))))))) (show AA n22R n22T n22z1 from zCons (mkMap (m:=0x4286) n16B n16L (by decide +kernel)) (zNil)))
def n22C:=(IC 16 (BC (JC 128 16 0x8b21348c84290849099212034884480c908020c386081400)) (BC (JC 32 9 0xd4cd26a0b3059a2859658a0a5072459)))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[[],[2]],[1,2,3,12,13,14,15,17,18,19,21,23,25,27,29,31],[0,4,5,6,7,8,9,10,11,16,20,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 25 16 16 n22X:=AD n22B n22tp (AB _ _) (by decide +kernel)
def n22w : Code:=K 43 0x7e4c9626564 512 455 [0x2431e8ebedf4b61307e381e9607546ee731d184ea903bcea71]
def n22h : Code:=K 51 0x79b4c9711cb88 32 819 [0x3261a2728398b22938a4447281f7b55a1]
def n22d4:=F Wd 284 (Y n22w 300 512 [0x773155e960bf4a00f715663])
def n22x4:=(B n22d4)
def n22d5:=F Wd 284 (Y n22w 300 512 [0x1dff40e8f985eab3ceaa7b3fe950f663557e95663])
def n22x5:=(B n22d5)
def n22d6:=F Wd 284 (Y n22w 300 512 [0x13ce06347ce8bd5674aa7b3a543])
def n22x6:=(B n22d6)
def n22d7:=F Wd 284 (Y n22w 300 256 [0x9d2a])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 8:=by
  have f4:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 3) rfl rfl
  have q4 : L n22T 4 n22d4:=(f4 n22d4 (U 16 128 [0xe]) (by decide +kernel))
  have e4 : 4 = n22d4.length:=by decide +kernel
  have f5:=S n22cfg (nx:=n22x4) q4 e4 rfl
  have q5 : L n22T 5 n22d5:=(f5 n22d5 (U 32 102 [0x38108b81104221056109406090210bc2fd6cf968b38c5ae1]) (by decide +kernel))
  have e5 : 8 = n22d5.length:=by decide +kernel
  have f6:=S n22cfg (nx:=n22x5) q5 e5 rfl
  have q6 : L n22T 6 n22d6:=(f6 n22d6 (Y n22h 25 64 [0xc5f356bcdef6bdfb47060098385116af7ede60f76aef6aba32cb4ef1b1aefed59cd6797cbfe8ab8ad35a5d67fb955af8a1c484a924851431db355c5665aa5775,0xacf66c07977c0001d580385158031bf73c3b8]) (by decide +kernel))
  have e6 : 5 = n22d6.length:=by decide +kernel
  have f7:=S n22cfg (nx:=n22x6) q6 e6 rfl
  have q7 : L n22T 7 n22d7:=(f7 n22d7 (U 64 85 [0x1de8871d97477da71b1c61471481851461481851461c0180180180180180206005180]) (by decide +kernel))
  exact AE n22B q7 (by decide +kernel)
def n23T:=0x2c2c20002c2c200
def n23R : List Nat:=[0,1,2,3,4]
def n23E : List (Nat × Nat × Nat):=[(0,8,9),(1,9,11),(2,9,13),(3,1,9),(4,1,17)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,7,[1,2,3,4],false),(0x44444444,4,[2,3,4],false),(0x50505050,4,[1,3,4],false),(0xff00ff,5,[4,1,2,0],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,5,[3,1,2,0],false),(0xffff0000,5,[0,1,2,3],false)]
def n23Z : List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : AA n23R n23T n23Z :=
  (show AA n23R n23T n23z0 from zCons (mkMap (m:=0x86420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64120) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x20648) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x2648) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n18B n18L (by decide +kernel)) (zNil)))))))))
def n23C:=(BC (JC 64 9 0x809c20238a18400))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[9,14,15,17,22,23,25],[0,1,2,3,4,5,6,7,8,10,11,12,13,16,18,19,20,21,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 9 7 25 n23X:=AD n23B n23tp (AB _ _) (by decide +kernel)
def n23w : Code:=K 11 0x724 512 455 [0x1ccc2519d258ee]
def n23h : Code:=K 19 0x72744 16 1024 [0x3647298510]
def n23d7:=F Wd 284 (Y n23w 300 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 8:=by
  have f7:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 6) rfl rfl
  have q7 : L n23T 7 n23d7:=(f7 n23d7 (Y n23h 9 16 [0x3ef66d2ff66d2ff73a18da5fef905c220a0]) (by decide +kernel))
  exact AE n23B q7 (by decide +kernel)
def n24T:=0x1818181818181818
def n24R : List Nat:=[0,1,2]
def n24E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : AA n24R n24T n24Z :=
  zNil
def n24C:=(BC [])
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 0 2 6 n24X:=AD n24B n24tp (AB _ _) (by decide +kernel)
def n24w : Code:=K 41 0x1cb9327c4c8 512 455 [0xa38e1d19ab23d9b8d2652d158a8528ead4cc2b96479acc2]
def n24d2:=F Wd 284 (Y n24w 300 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n24x2:=(B n24d2)
def n24d3:=F Wd 284 (Y n24w 300 512 [0x11122deb3dc59e999e82cf5e67ba])
def n24x3:=(B n24d3)
def n24d4:=F Wd 284 ((U 256 64 [0xc2a374]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 5:=by
  have f2:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 1) rfl rfl
  have q2 : L n24T 2 n24d2:=(f2 n24d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n24d2.length:=by decide +kernel
  have f3:=S n24cfg (nx:=n24x2) q2 e2 rfl
  have q3 : L n24T 3 n24d3:=(f3 n24d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n24d3.length:=by decide +kernel
  have f4:=S n24cfg (nx:=n24x3) q3 e3 rfl
  have q4 : L n24T 4 n24d4:=(f4 n24d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact AE n24B q4 (by decide +kernel)
def n25T:=0x2c002c002c002c0
def n25R : List Nat:=[0,1,2,3]
def n25E : List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0xaaaa,5,[1,2,3],false)]
def n25Z : List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : AA n25R n25T n25Z :=
  (show AA n25R n25T n25z0 from zCons (mkMap (m:=0x6421) n24B n24L (by decide +kernel)) (zNil))
def n25C:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[6,7,9],[0,1,2,3,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 13 3 13 n25X:=AD n25B n25tp (AB _ _) (by decide +kernel)
def n25h : Code:=K 27 0x5e4c9c4 16 1024 [0xa987654321dcb]
def n25d5:=F Wd 284 ((U 256 64 [0xe6c2a374]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 6:=by
  have f5:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 4) rfl rfl
  have q5 : L n25T 5 n25d5:=(f5 n25d5 (Y n25h 13 16 [0x180f3ac6d2a42e33ffff]) (by decide +kernel))
  exact AE n25B q5 (by decide +kernel)
def n26T:=0x2e2e2e2e2e2e2e2e
def n26R : List Nat:=[0,1,2]
def n26E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : AA n26R n26T n26Z :=
  zNil
def n26C:=(BC [])
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 0 4 4 n26X:=AD n26B n26tp (AB _ _) (by decide +kernel)
def n26d2:=F Wd 284 ((U 256 64 [0xc2a374]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 3:=by
  have f2:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 1) rfl rfl
  have q2 : L n26T 2 n26d2:=(f2 n26d2 (U 2 512 []) (by decide +kernel))
  exact AE n26B q2 (by decide +kernel)
def n27T:=0x88ba88ba88ba88ba
def n27R : List Nat:=[0,1,2,3]
def n27E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : AA n27R n27T n27Z :=
  zNil
def n27C:=(BC [])
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 0 7 9 n27X:=AD n27B n27tp (AB _ _) (by decide +kernel)
def n27d3:=F Wd 284 ((U 256 64 [0xe6c2a374]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 4:=by
  have f3:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 2) rfl rfl
  have q3 : L n27T 3 n27d3:=(f3 n27d3 (U 2 512 []) (by decide +kernel))
  exact AE n27B q3 (by decide +kernel)
def n28T:=0xaac8aac8aac8aac8
def n28R : List Nat:=[0,1,2,3]
def n28E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : AA n28R n28T n28Z :=
  zNil
def n28C:=(BC [])
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 0 7 9 n28X:=AD n28B n28tp (AB _ _) (by decide +kernel)
def n28d3:=F Wd 284 ((U 256 64 [0xe6c2a374]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 4:=by
  have f3:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 2) rfl rfl
  have q3 : L n28T 3 n28d3:=(f3 n28d3 (U 2 512 []) (by decide +kernel))
  exact AE n28B q3 (by decide +kernel)
def n29T:=0x88aadc8888aadc88
def n29R : List Nat:=[0,1,2,3,4]
def n29E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,2,10),(4,1,17)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0x33333333,6,[2,0,4,3],false),(0xff00ff00,4,[1,0,2,4],false),(0xffff,4,[1,3,2,0],false)]
def n29Z : List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : AA n29R n29T n29Z :=
  (show AA n29R n29T n29z0 from zCons (mkMap (m:=0x68204) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x81624) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x4628) n28B n28L (by decide +kernel)) (zNil))))
def n29C:=(BC (JC 32 16 0x6b0a105042c61600a305142ce164091848030400882421))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[3,7,10,11,12,14,15,17,19,21,23,27,31],[0,1,2,4,5,6,8,9,13,16,18,20,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 16 13 19 n29X:=AD n29B n29tp (AB _ _) (by decide +kernel)
def n29w : Code:=K 11 0x724 512 455 [0x1ccc2519d258ee]
def n29d6:=F Wd 284 (Y n29w 300 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 7:=by
  have f6:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 5) rfl rfl
  have q6 : L n29T 6 n29d6:=(f6 n29d6 (U 16 128 [0x3f344eedd4cc33bb422423322222224a9483371160052222]) (by decide +kernel))
  exact AE n29B q6 (by decide +kernel)
def n30T:=0x6e6e6e6e6e6e6e6e
def n30R : List Nat:=[0,1,2]
def n30E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : AA n30R n30T n30Z :=
  zNil
def n30C:=(BC [])
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 0 5 3 n30X:=AD n30B n30tp (AB _ _) (by decide +kernel)
def n30w : Code:=K 15 0x7914 512 455 [0x611b4d22b519d2591c]
def n30d1:=F Wd 284 ((U 256 64 [0xa36d]).take 2)
def n30x1:=(B n30d1)
def n30d2:=F Wd 284 (Y n30w 300 512 [0xb5863])
def n30x2:=(B n30d2)
def n30d3:=F Wd 284 ((U 256 64 [0xc2a374]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 4:=by
  have f1:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 0) rfl rfl
  have q1 : L n30T 1 n30d1:=(f1 n30d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n30d1.length:=by decide +kernel
  have f2:=S n30cfg (nx:=n30x1) q1 e1 rfl
  have q2 : L n30T 2 n30d2:=(f2 n30d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 2 = n30d2.length:=by decide +kernel
  have f3:=S n30cfg (nx:=n30x2) q2 e2 rfl
  have q3 : L n30T 3 n30d3:=(f3 n30d3 (U 4 256 [0xb1]) (by decide +kernel))
  exact AE n30B q3 (by decide +kernel)
def n31T:=0x2ee02ee02ee02ee0
def n31R : List Nat:=[0,1,2,3]
def n31E : List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
def n31Z : List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : AA n31R n31T n31Z :=
  (show AA n31R n31T n31z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4261) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n26B n26L (by decide +kernel)) (zNil)))))
def n31C:=(BC (JC 32 7 0x212589194809c4008))
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[[],[2]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 7 7 9 n31X:=AD n31B n31tp (AB _ _) (by decide +kernel)
def n31w : Code:=K 21 0x1f22c4 512 455 [0x47638b645b08e8802b4b1cca3]
def n31d3:=F Wd 284 ((U 256 64 [0xe6a38b74]).take 4)
def n31x3:=(B n31d3)
def n31d4:=F Wd 284 (Y n31w 300 512 [0x19dcfcccd7cca9])
def n31x4:=(B n31d4)
def n31d5:=F Wd 284 ((U 256 64 [0xe6c2a374]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 6:=by
  have f3:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 2) rfl rfl
  have q3 : L n31T 3 n31d3:=(f3 n31d3 (U 8 170 [0x5]) (by decide +kernel))
  have e3 : 1 = n31d3.length:=by decide +kernel
  have f4:=S n31cfg (nx:=n31x3) q3 e3 rfl
  have q4 : L n31T 4 n31d4:=(f4 n31d4 (U 16 128 [0x2410683]) (by decide +kernel))
  have e4 : 3 = n31d4.length:=by decide +kernel
  have f5:=S n31cfg (nx:=n31x4) q4 e4 rfl
  have q5 : L n31T 5 n31d5:=(f5 n31d5 (U 16 128 [0x2329a33b722803300220010000]) (by decide +kernel))
  exact AE n31B q5 (by decide +kernel)
def n32T:=0xaee0aee0aee0aee0
def n32R : List Nat:=[0,1,2,3]
def n32E : List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem n32B : Bp n32T n32R n32E:=by decide +kernel
def n32z0 : List SliceD:=[(0xcccc,4,[0,2,3],false)]
def n32Z : List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : AA n32R n32T n32Z :=
  (show AA n32R n32T n32z0 from zCons (mkMap (m:=0x6412) n5B n5L (by decide +kernel)) (zNil))
def n32C:=(BC (JC 16 1 0x0))
def n32X:=cutIndex n32Z n32C
def n32t : Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[5,6,7,9,10,11,13,15],[0,1,2,3,4,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 1 8 8 n32X:=AD n32B n32tp (AB _ _) (by decide +kernel)
def n32d4:=F Wd 284 ((U 256 64 [0xe6c2a374]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 5:=by
  have f4:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 3) rfl rfl
  have q4 : L n32T 4 n32d4:=(f4 n32d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n32B q4 (by decide +kernel)
def n33T:=0xbcfcbcfcbcfcbcfc
def n33R : List Nat:=[0,1,2,3]
def n33E : List (Nat × Nat × Nat):=[(0,14,15),(1,0,2),(2,0,4),(3,6,14)]
theorem n33B : Bp n33T n33R n33E:=by decide +kernel
def n33z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n33Z : List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : AA n33R n33T n33Z :=
  (show AA n33R n33T n33z0 from zCons (mkMap (m:=0x6420) n30B n30L (by decide +kernel)) (zNil))
def n33C:=(BC (JC 16 5 0x4614414214010))
def n33X:=cutIndex n33Z n33C
def n33t : Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[],[2,3,4,5,6,7,10,11,12,13,15],[0,1,8,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 5 11 5 n33X:=AD n33B n33tp (AB _ _) (by decide +kernel)
def n33d4:=F Wd 284 ((U 256 64 [0xe6c2a374]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 5:=by
  have f4:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 3) rfl rfl
  have q4 : L n33T 4 n33d4:=(f4 n33d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact AE n33B q4 (by decide +kernel)
def n34T:=0xaefeaefeaefeaefe
def n34R : List Nat:=[0,1,2,3]
def n34E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n34B : Bp n34T n34R n34E:=by decide +kernel
def n34Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : AA n34R n34T n34Z :=
  zNil
def n34C:=(BC [])
def n34X:=cutIndex n34Z n34C
def n34t : Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 0 12 4 n34X:=AD n34B n34tp (AB _ _) (by decide +kernel)
def n34d3:=F Wd 284 ((U 256 64 [0xe6c2a374]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 4:=by
  have f3:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 2) rfl rfl
  have q3 : L n34T 3 n34d3:=(f3 n34d3 (U 2 512 []) (by decide +kernel))
  exact AE n34B q3 (by decide +kernel)
def n35T:=0xaefefe00aefefe00
def n35R : List Nat:=[0,1,2,3,4]
def n35E : List (Nat × Nat × Nat):=[(0,8,9),(1,8,10),(2,8,12),(3,1,9),(4,1,17)]
theorem n35B : Bp n35T n35R n35E:=by decide +kernel
def n35z0 : List SliceD:=[(0x55555555,6,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,3,4,2],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
def n35Z : List SliceD:=n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : AA n35R n35T n35Z :=
  (show AA n35R n35T n35z0 from zCons (mkMap (m:=0x86420) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x64812) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n34B n34L (by decide +kernel)) (zNil))))))
def n35C:=(BC (JC 64 10 0x68059c164051c144060600408))
def n35X:=cutIndex n35Z n35C
def n35t : Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[],[9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27,29,31],[0,1,2,3,4,5,6,7,8,16,24,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 10 19 13 n35X:=AD n35B n35tp (AB _ _) (by decide +kernel)
def n35w : Code:=K 11 0x724 512 455 [0x1ccc2519d258ee]
def n35h : Code:=K 21 0x1c5c98 16 1024 [0x3402a987651]
def n35d6:=F Wd 284 (Y n35w 300 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 7:=by
  have f6:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 5) rfl rfl
  have q6 : L n35T 6 n35d6:=(f6 n35d6 (Y n35h 10 16 [0x7beca364c7e85b5fd54166ebfaaa9505]) (by decide +kernel))
  exact AE n35B q6 (by decide +kernel)
def n36T:=0xa8a8dc88a8a8dc88
def n36R : List Nat:=[0,1,2,3,4]
def n36E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,2,10),(4,5,21)]
theorem n36B : Bp n36T n36R n36E:=by decide +kernel
def n36z0 : List SliceD:=[(0x33333333,5,[2,0,4,3],false)]
def n36Z : List SliceD:=n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : AA n36R n36T n36Z :=
  (show AA n36R n36T n36z0 from zCons (mkMap (m:=0x68204) n9B n9L (by decide +kernel)) (zNil))
def n36C:=(BC (JC 16 5 0x6b16910671651))
def n36X:=cutIndex n36Z n36C
def n36t : Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[],[3,7,10,11,12,14,15,19,21,23,27,29,31],[0,1,2,4,5,6,8,9,13,16,17,18,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 5 13 19 n36X:=AD n36B n36tp (AB _ _) (by decide +kernel)
def n36w : Code:=K 11 0x724 512 455 [0x1ccc2519d258ee]
def n36d5:=F Wd 284 (Y n36w 300 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 6:=by
  have f5:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 4) rfl rfl
  have q5 : L n36T 5 n36d5:=(f5 n36d5 (U 8 170 [0x23488]) (by decide +kernel))
  exact AE n36B q5 (by decide +kernel)
def n37T:=0xfcf0f3f00cc02220
def n37R : List Nat:=[0,1,2,3,4,5]
def n37E : List (Nat × Nat × Nat):=[(0,4,5),(1,5,7),(2,1,5),(3,1,9),(4,5,21),(5,4,36)]
theorem n37B : Bp n37T n37R n37E:=by decide +kernel
def n37z0 : List SliceD:=[(0x4444444444444444,6,[5,4,2,3],false),(0xf0f0f0f0f0f0f0f,6,[3,1,4,0,5],false),(0xf0f0f0f0f0f0f0f0,6,[5,0,1,4,3],false),(0xff00ff00ff00ff,6,[2,5,1,4,0],false),(0xff00ff00ff00ff00,8,[5,0,1,4,2],false),(0x5555000055550000,6,[5,1,2,3],false),(0xffffffff,8,[0,1,4,2,3],false),(0x5555555500000000,5,[2,3,1,4],false)]
def n37z1 : List SliceD:=[(0x2222222222222222,4,[2,5,3,4],false),(0x8888888888888888,6,[5,4,2,3],false),(0x505050505050505,5,[3,1,4,5],false),(0xa0a0a0a,4,[3,1,4],false),(0xa0a0a0a0a0a0a0a0,5,[3,1,4,5],true),(0xaa00aa00aa00aa,5,[2,5,1,4],false),(0x5500550055005500,6,[5,1,4,2],false),(0xaa00aa00aa00aa00,6,[1,4,2,5],true)]
def n37z2 : List SliceD:=[(0xaaaa0000aaaa,4,[2,5,3,1],false),(0xaaaa0000aaaa0000,6,[5,1,2,3],false),(0x55555555,5,[1,4,2,3],false),(0xaaaaaaaa,7,[1,4,2,3],false),(0xaaaaaaaa00000000,5,[2,3,1,4],false),(0xc3c3c3c3c3c3c3c3,7,[1,5,0,3,4],false),(0x3300330033003300,4,[5,2,0,4],false),(0x4400440044004400,3,[5,4,2],false)]
def n37z3 : List SliceD:=[(0xcccc3333cccc3333,7,[5,0,1,2,3],false),(0x4444000044440000,4,[5,2,3],false),(0xcccccccc33333333,6,[1,2,3,0,4],false),(0x44444444,4,[4,2,3],false),(0xf000f000f000f0,5,[5,1,4,0],false),(0xf000f000f000f00,5,[1,4,0,5],false),(0xf0f00f0ff0f00f0f,7,[2,5,0,3,1],false),(0xf0f0f0f,5,[3,1,4,0],false)]
def n37z4 : List SliceD:=[(0xf0f0f0f0,5,[0,1,4,3],false),(0x505050500000000,4,[3,1,4],false),(0xff000000ff00,4,[5,2,0,1],false),(0x5500000055000000,3,[5,1,2],false),(0xff00ff,5,[2,1,4,0],false),(0xff00ff00,5,[0,1,4,2],false),(0x5500550000000000,4,[1,4,2],true),(0x55550000,4,[1,2,3],false)]
def n37Z : List SliceD:=((n37z0 ++ n37z1) ++ (n37z2 ++ (n37z3 ++ n37z4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : AA n37R n37T n37Z :=
  (zAppend (zAppend (show AA n37R n37T n37z0 from zCons (mkMap (m:=0x248610) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0xa62048) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x28a164) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x48026a) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x281a64) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x218640) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6a842) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x184260) n4B n4L (by decide +kernel)) (zNil))))))))) (show AA n37R n37T n37z1 from zCons (mkMap (m:=0x486201) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x248611) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x862040) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x62041) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x862141) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x480261) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x261840) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x841621) n15B n15L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n37R n37T n37z2 from zCons (mkMap (m:=0x406281) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x218641) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x48620) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x48621) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x184261) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4a8226) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x281406) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x241610) n6B n6L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n37R n37T n37z3 from zCons (mkMap (m:=0x26a864) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x216410) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x2a6428) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x26410) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x260148) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x841026) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x4282a6) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x62048) n9B n9L (by decide +kernel)) (zNil))))))))) (show AA n37R n37T n37z4 from zCons (mkMap (m:=0x68142) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x162040) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x201486) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x211640) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x60248) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x61842) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x141620) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x16420) n0B n0L (by decide +kernel)) (zNil))))))))))))
def n37C:=(IC 144 (IC 64 (IC 32 (IC 16 (BC (JC 512 16 0x18210c50462102218908c431108c0216038302e10040)) (BC (JC 512 16 0x7016050cc2198140e000641e1310060228c5106328))) (IC 16 (BC (JC 512 16 0x8d0cb2844d0ca094280b5b859822d2092018921a04240791011b261412f8)) (BC (JC 512 16 0x6704c48659dc316cafaab2119201e480c240594034a28451142a0657cc590c0abe24348301)))) (IC 32 (IC 16 (BC (JC 512 16 0x4774b01a62d964552cc22604cc13226ab518448c21424cc123269a5c316cae2af450942195c24301)) (BC (JC 512 16 0x644ca326518f286614698ce110d6016b14a0ba5a002d029204c90a20c9108464cb21))) (IC 16 (BC (JC 512 16 0x6990c786508f286294234b4be500c2c8394574b5a65ad1304d69a8668154334009a1124661)) (IC 16 (BC (JC 512 16 0x431cb5c850a52d6f96b04a42ac8865448a32a7411954910caae34348531a92119362950864e8)) (BC (JC 512 16 0x6638903259ca240514300c6a3ba99e4245292280918e6c5ac14848832464219220e482128491)))))) (IC 64 (IC 32 (IC 16 (BC (JC 256 16 0x8e662269516b51461168716a7164714051239963396b49684944423265518a6622668a22)) (BC (JC 512 16 0x6480b2226c5a41440692234911e585c3571a0a4444b1b86348014d2e9850c90846341320))) (IC 16 (BC (JC 256 16 0x871923118e0923214389816b8a8769ea816b2a4349816b4a816b02a78d0aad850aa2443247314631)) (BC (JC 512 16 0x427ca11450812c019400c903e48012a8677cc508484f2cd0168231145118888e2844d4e9)))) (IC 32 (IC 16 (BC (JC 512 16 0x8904c708584731411414cb31848dc283314308a08e624428109400491265a1828509)) (BC (JC 512 16 0x6a10a0ca588d280f978310650dc282e1610890b8594c282116a60d0b530881b31609))) (IC 16 (BC (JC 512 16 0x2284b1a651cd28c39674cb30e594324419470ca286514d310c18808d54604aba2024d621)) (IC 16 (BC (JC 256 16 0x43c983c163c161c120219a8fc18cc144453268692269682243c18ac145443221209a224432a14432)) (BC (JC 256 15 0x6299b16b22d061e98311b16a2240d98e239aa24732b36922698a226921219982096261)))))))
def n37X:=cutIndex n37Z n37C
def n37t : Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[[],[3,2,1,2,3]],[5,9,13,22,23,26,27,36,37,38,39,40,41,44,45,46,47,52,53,54,55,58,59,60,61,62,63],[0,1,2,3,4,6,7,8,10,11,12,14,15,16,17,18,19,20,21,24,25,28,29,30,31,32,33,34,35,42,43,48,49,50,51,56,57])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 287 27 37 n37X:=AD n37B n37tp (AB _ _) (by decide +kernel)
def n37w : Code:=K 129 0x1fdc43f0e2564f9319437819fb0e19c90 512 455 [0xf90745dfc320ac7a38f22820a1e208c429503e904220ee571b71a8c55f974941e84bcc4811058f128fc9637d6ab68f9d1ccee6120060045d4891053919111d21461f4bc388d34a3aa3]
def n37h : Code:=K 575 0x7dd7b093d6495c993f26327263930bf18ac8de495683de64b647e4c9c98e48fc85298f7b64630b96e4c827f3de4c990de4c9c9916f931939327c99389c47e1a9c4897fa1b2711e20 512 455 [0x60ac44501ac7632c04621dac2611916250b71b61c8713f8edaad1682b94e9e4da612e8d349247a3a72b71b4c45ca952c6830970a5067532ccc63300c9de078fa15e703140717ea1163498cbc588801e843a1747f1a8893c14371c47231160b0005ab23e291167d21a885f0982bb5bc546a33994bb5b2d5249132178b64d24119e0d3578c0164b200d04a24238ccaa6e0aaf960a00f0743608019c062278bc11fefe8019cc5131c8b9ae11083e1563e273ede2ee70b6d82b85a334f614048081c2a64acd3a9c401e0ee7528c7a2b0f83aa4b05780be5e8e973b89c0dd63b0d84ba56ab1549f1b060249a48220e66b2546e290e86c3215087ebe9eaf2763add0df67a3d14833b1bcca3c882551c6a2b398f24402b65047e2d28d50fc62a0498592988432290d05c020406c0990f709a4d6e99449b4d85f7b33128723d1057a86531083e06]
def n37m:=MX 287 1178 512 227 [0x47c0005000163e140a47c00030047c120904824131f028000a008f85c2e170bc7c06038f824120904c7c120904c7c00058f804031f048263e170b85e3e00028000a008f830180c06030180c0647c08008f800091f028023e170047c00178f85c2f1f0000000008f830180c06030180c8f80008008f8180c06030180c060347c180c06030180c8f8002e008f8000a008f8180c06030180c068f830180c060323e06030180c060347c0c06030180d1f0301a3e0c0647c180c060323e06030180d1f06030191f0201008040201008048f8180c068f81008040201008048f80000008f810080402010091f000023e040201008048f810091f0201008048f8100804,0x5c2e178f80000000b8023e00030023e1b0dc7c000c8f81c0f1f04824120904824131f00008011f0b8002f1f02000091f0000e3e14020123e000000c011f0000c00000047c08018f85c00000047c02048f80402018f80000170047c00000bc7c000c0047c0000020023e04000023e000000008008f8000003000023e0002000011f008023e140a0523e1a0d47c0003000023e00008023e000000c00000047c3e1f0f87e3e000b8002f1f0180c071f0005c00000047c2e000b8023e060047c0a0002c7c2e000047c000002000011f000000004000023e00000123e020147c3e1f0fc7c18008f87c3f1f048241209048263e000b800011f0005c00170047c0600,0xa3e0000c7c00000000c011f000002e000047c001a8f87c3e1f0f87c3f1f0b85c2e170b85e3e00028000a000347c10088f80008048f83000008f80000000bc7c0004000123e0006000011f010023e000200000008f8040f1f00050011f00000071f000523e040201068040247c2e170b85c2e170bc7c28140a0523e0c000323e000200002008f80c00000047c0800020023e00000000800000023e00000000600000023e1a0d06a3e010bc7c28048f800051f0b8063e1f0f87c3e1f8f80034008f81400008f800000001800011f0000000000047c0000000123e030180c071f0001a3e03000023e04020523e140047c5a2d8f85008040a47c020400c7c2e17,0x5e3e050001400178f810180c8f818191f0001c011f0180c00030047c2e000b800011f00000291f0d0023e0c00030011f028000a000347c08340247c2e1700c7c020800c7c080100c7c40208f80000040247c0800000023e000b85e3e0804c7c0a098f8240b1f168023e0504814131f0000028008f80400050047c2800020023e000200008008f8000a000047c0a058f81c031f0180c011f0085c2e018f800080000c7c08040201068048f8100834020123e1b0d86e3e0400004011f020523e0401c7c0804020d0091f0180c060301c7c000000050011f06030011f0287c0a1f8f85c000500014011f0601a3e06030023e04020023e000001000000047c0402,0x47c40201047c3e050fc7c0a000bc7c180c0347c10018f80c031f02010691f0001400178f87c0d1f030000d1f028240b1f0a01008048f810020400c7c0204008063e000b85c011f0006800008f81800008f80400008f8b45a2d8f81818068f8040201040063e00008000a008f8002800020023e0402010691f0d86c361b8f80000000a47c08041a0123e0301800071f0287e3e180bc7c04098f8100804020d23e170001400058f8100004000123e030000e3e0100820031f0001400170047c001700014011f0003000000047c021a8f804111f0287c0b1f02004091f0085c031f010063e070047c080c060323e0000000071f0b8000a008f83000000047c0217,0x47c34048f8005a008f88040201047c001f8f868341a0d47c32048f81068040247c04020100a3e050005c011f018000600]
def n37a : Code:=K 513 0x1ff29916c99c993f9318783e4958ac9fc43a19ac6c4bb64e4c5d0fa2a3e2587e3e4961b52c9f11a63739322f92929eac9e158d964f93261f42e4d327c386a99c4 2048 372 [0x48a806f5c414a49591ee1287e0040002d4227dcf38540a38af2aa4dc8c89f0d613bf47e6f507e0c510213006c4a0b214e58bb404307244bd5052f99de8f71271fe3140e02710c91c7c0e4fa2133f07bc1e820c5593e2f4430420060d2180a60560500082d0400886b026766f5811c9e80b0cddc11f012f024ac7a88d0b2063d87a63903883b0fe06a0ac001deefc0c3f910b23defbda20722df00061e60a2078bf0582840e4637780300781903f1260891a22305c27c2301528c5901b02d0ec3e41d7e2fdde40a41161f42182f945199e4bb6145186213c60a91380bc1079b23a2f45484107e04bf57a401c0204b080094124029291b22c3ba0dc1545f0a002a2c1f0bc508e0ce123db7980780ebb2063269df0707caf41dac998ad1160a40a7e4fa5f13c12260e4173cf7870fc084161af1c80880800b182168f81560fa4bc738e2ff4668c9834f465707b7962a64000e0541602bcaf1cc0d80907908917ddd8d9]
def n37d5:=F Wd 284 (Y n37w 300 512 [0x133e281cef7fd0e522ebda1ca5fd38f7fd14e04ef78a7b8d75ef29b9c53bcce501fb77e2824b627])
def n37x5:=(B n37d5)
def n37d6_0:=F Wd 284 (Y n37w 300 512 [0xbdff4394e77ef86ebc5fe280e919fca1ca98a073a6280a351df1414e8501dfc50d9dba7f2872f7f13bdff287282b5ef141988f14027478a1be2f8f7fca1ca02d,0x1c7e70c411ba74a03a3c5049ea3c5044ea2df1af8b27507ba3c50662328331f747ea80efbc8530e233ea81311e286f88f20714e8f14033a8f14031a8f1402db27,0x2f15b3f11940c3a8ca14c46507dd1e280dc39af650a606f5ef140a1ad7bc814e0675ef140a17d7b40b4c388f229c1b8fdef1406e14d7cbe2ab218804f5f2f8d7,0x953745fbc504790293f51e4395f7903869c53be5f14043af33ac97c504653503a3c50ee23c56cfc46507dd19407388f1406fdbbe5f15590c411e2877119f541f,0x5e])
def n37d6_1:=F Wd 284 (Y n37w 300 512 [0x4e04ef78a03bd7bc501cebde2a6e8f145316a3c501ce931f2f8ab8fce80df5ef1406daf6fde28bbe3de280bf5ef3475028bb5f2f8d7c7e70c4055af78a1f825d,0xbef20cc2a3c5039d1e4398dc479029474e3d9f5411e286c216bde281075ef1407faf7fbe291e2d0d4547fca2bee8ffe45388f1407fa377bfe53eff94d4a8f205,0xbde29a839deff94394b3af78b6f506e3d6f8a08f141ee4dd7bc5029275ef1537048d7bc5023ebde40729175ef208fd47fbe43623c96fa1f7fd351df7fd0fcc,0x16f7d2abfe51755ff30baaff96deaacb4f557fcbceabfe587a9f7fca606beff95738e919d79048ea3c5a7a9ee8f16cea6615ef1419868d7b287298b5eca1ca5fd,0x16dde4535e4475e19de62effd7])
def n37d6_2:=F Wd 284 (Y n37w 300 512 [0x2f14125af78a08dd7bc50456bd7ef143b8f78a087d7bc50426bde2a6e8bf78a08f14109af77bc5047e9fb5eff96c6a6a8df1ab1bdb71411ffc527b5317fe50e5,0x17778b6b523ce8d29d51e295ba8b7d5de74e94fbc52e366e8f14a7d478a536a3c5297516f8a52687aff14139af7733e280ef])
def n37d6:=(n37d6_0 ++ (n37d6_1 ++ n37d6_2))
def n37x6:=(I 64 (B n37d6_0) (I 64 (B n37d6_1) (B n37d6_2)))
def n37d7_0:=F Wd 284 (Y n37w 300 512 [0x69808d7bfe50e503ebe5f1411e29a81d1e287711e283dd1e3ea83ef15b3f11e280e711e280dd1e281311e2829d7c7adf14007af7ff141f78a03951e28147e02d,0x954e98a1dba46628147e8f140793a7fc505714072bf8a051ff7f13bdffc507de280e5478a051f82b5ef14013af5fac7fbe2823ce0daef10caef1666a05478a05,0x11db88ffe4157901ca711e40a707e8f140793f7efc5028335ebfc53ef153708ef8a03a3be286c48cff8a0fbc504aebeff94ac66280efbc82474a8f14076e23c50,0x2f141efb3a3c50246a3dea83ef14077de4361c478a043d478a037478a04c497c6be3f3d77886213f478a031d478a02dd478a0a793bde2a6e11ff2872a3c50])
def n37d7_1:=F Wd 284 (Y n37w 300 512 [0xbc504d6a463c6bb3ea9578a6a07478a3e0d88f143988f143b88f141ee8f1f541f78ad9f88f140c3a8f140c1a8f142988d63c507dd16f8d7c593a83eca03ecf27,0x1c52af14d4a371fbde284fc27af78a012d7add64beaef3b76bbcecdaef3af6bbce9d2abc41755e218abc59daabc599a9f67d51f1f78a5c68478a09fd478a09cd4,0x940a16d7bc5b3a9abf2ef1b75c8aeae44b570ceb92ef1aef145ebbc617aef105ebb2195de2f3a55e2ae7054650298751940b4c478a052c6a3c9a855e43614e23,0xbc53508f143623c50fc4650d9d1e281c478a13f0e6bde286c0debde281433af78a050c6bde])
def n37d7_2:=F Wd 284 (Y n37w 300 512 [0x738352af147c55e2973a1f78a1ca8f140e1a8f20538a77bc50288f5ef1414e22d7bc53508ca03a3c50d88f143f11e281c478a13feddef14139a559decfaa01cd,0x51e2837063af78a05df1ef140982cd7bc431047886213f156bde281453af78a028d7bc501ca27d7bc5012ebdddac7a7d5de73e94fbc53a8478a076d481ebc6bb,0x1c6bbc7d6bbc43107de2872a3c50366931ef1406faf78a051a6bde281467af866bc5fb58ff7c50478afb5578aef4151e2814c3a8f140aba8f1406fb3f7bfe50e5,0x17ff14d5f6fad78de3b8d778b3f502a3c5035ea3c502bee8f20538377bc5028f75ef14abc5350509def140a3ad7bbb58f4f8aaf16aea7de29d423c503c6a3])
def n37d7_3:=F Wd 284 (Y n37w 300 512 [0x39350fbc50516bef209ad7de282675f7fca55e4d40efbc80fb1f7901f985478a03b70e3de2810b5ef14fbc5029035eeed63d3e29f78a7508f140f3a8ffe28a37,0x9ab5ef140e77bc501ca59d7c63c52af14d40e8f14398dc7bc52af14d414a3af78a04ed7bc5026ebde40a46d7afde29f78a9b847778a55e29d5578a5a681d1ff,0x143b88f1410da8b77913d5c78d7c593a83ef143bdd1e2820751e20baaf1646aaf163eaaf3836bbc4310fc47fca1cffa8f14abc5350cc2bd6f8ab8b2750478a0f7,0x5e28bd778c2f5de20bd778b6f6bbc5e7aef161ea55e2981aabc55ce07478a093d478a090d479d9a50d88ff943f311e282275237af1])
def n37d7_4:=F Wd 284 (Y n37w 300 512 [0x14abd7de4a9d08f14143a8f14141a8f1413da8f1413ba8f14137a8f14d425f5231ff29f7fca6afcbbcc5de36eb915d5c8a6ae44b57223ab8675c975cc5de280e5,0xecfc7cbe2abc43103bebe17ab25d662eb20dab1b75c33bff8aaffe28baaffe30baaf16d6aaf165eaaffe2f3a7dffc55cefbc52df5f78b6352af14b7d6afadf1,0x2f17ed63fdf1411e2823f763dddac7a7c53ef14ea3b8f78a083d7bbb58f4f8a7de29d5f78a58e87bbdfef8aaeede3d3e3ea9f78faa7508eed63d3e29f78a75,0xc63c53ef14d66e1f0dd78bf78a7ddde29abef14d5d5f78a6ab4d03bde2823f5f0cd])
def n37d7_5:=F Wd 284 (Y n37w 300 512 [0x5dccf5e21ab1de5ebbf76bc3b56437564175640b563f75e2fbc595a916eb25f14ea8f14afd478a5768])
def n37d7:=((n37d7_0 ++ (n37d7_1 ++ n37d7_2)) ++ (n37d7_3 ++ (n37d7_4 ++ n37d7_5)))
def n37x7:=(I 192 (I 64 (B n37d7_0) (I 64 (B n37d7_1) (B n37d7_2))) (I 64 (B n37d7_3) (I 64 (B n37d7_4) (B n37d7_5))))
def n37d8_0:=F Wd 284 (Y n37w 300 512 [0x82ace8f140a3f478a127046bde283ef1407281f5ef140a06d7bc5028175ef14d423c501d1e286c478a1f88f140e23c509faf8f78a05016bde281403af78a000d,0x11fa3c5093a62817bf89def140a0ad7bc5bda9f6fbdc6bbc7d507de280efbc52af1436151e281cf51e28a5bd478a052d478a05d9d1e2814e23c52af140b3f478a,0x1388f1427f277bc50086bde28141faf7ff141f78a03951e40a711e28147e8f1424fdfbde28141baf77c5048c78dfbc7ff141f78a03bef1436151e281567478a05,0x178a05388f140b3f1fbe31e2fde3c5578faaaf1636a7de2979afbc51f1f78a6a11e280e8f143623c50fc478a1b3a3c50])
def n37d8_1:=F Wd 284 (Y n37w 300 512 [0x17bc6bbc7d502a9def155e3ea808b5ef143b77b28f81f790d8fbc50fc2acef67d507de286c2a3c502cfc3baf78a01cd7c63c52af14d43ef14363ef143f0a3f,0x28dfbc53f2ef237ab8de3786e35f1f9ebbc4312af147c0fbc501df78a55e287e151e281b767ef78a0fbc501ca31d7bc5028b75ef14fbc51f00b35ef140a27d,0xa05266bde281497af78a05246bddde29f78a7508dfb78ffe29579350fbc501df790d8538f78a55e29a828ddef14abc51f01498f776b1e9f14fbc53a8478a077d,0xbc52af14367e23c507de280e7fd478a07cd2bde281cb5ef140d5af78a067d7bc5029735ef140a57d7bc50478a03b71ef1])
def n37d8_2:=F Wd 284 (Y n37w 300 512 [0x40e8f5778a091d46fde29f8deb78debb8a0fbc501f623c507de280fcc478a08bd478a1dc478a085d478a0f7478b7b53ede37debc6f4dc6bbc7d507de280ff85,0x2fbc52e35f7ff1aef16cea6afbc52b35f7abbc52ab423c50516a3c504fea3c504e6a3c504d6a3c504cea3c504c6a3c504b6a3c504aea3fe53f18b8f14abc535,0x5ac8c7ff155e28baaf1726aaf185d578b8b5578b875578b77557882eabc5afaabc591aabc58faabc58daabc5e755e2c4d4fbc53075f78ab9df78a5f6bef14bdd,0x304d58dbbc8b6bc8aebc896bc33bc977901d7900d78ffd])
def n37d8_3:=F Wd 284 (Y n37w 300 512 [0xafde291dde29aa3c53575478a9b87bbbc53ef14eafbc52d340ef776b1e9f14fbc53abef14b3d1b1eeed63d3e29f78a757de2961a3f1f2f8a05])
def n37d8:=((n37d8_0 ++ n37d8_1) ++ (n37d8_2 ++ n37d8_3))
def n37x8:=(I 128 (I 64 (B n37d8_0) (B n37d8_1)) (I 64 (B n37d8_2) (B n37d8_3)))
def n37d9:=F Wd 284 (Y n37w 300 512 [0xbc5029bf5ef140a69d7bc50299b5ef140a71ef140b3f7bc5028af5ef140ab3bde28143baf78a051fbde2823c502c9def140bdfbde2816277bc5028235ef1417c,0x5dde291e29d43e31e37ed63ff8aaf16f6a7de29a8478a03a3c50d88f143f0af])
def n37x9:=(B n37d9)
def n37d10:=F Wd 284 (Y n37w 300 256 [0x178a05])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 11:=by
  have f5:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 4) rfl rfl
  have q5 : L n37T 5 n37d5:=(f5 n37d5 (U 256 64 [0xb5]) (by decide +kernel))
  have e5 : 8 = n37d5.length:=by decide +kernel
  have f6:=S n37cfg (nx:=n37x5) q5 e5 rfl
  have q6 : L n37T 6 n37d6:=(A (f6 n37d6_0 (Y n37h 287 512 [0xfa3fa7ce3dd92bd1edee3be57e7ef75b627c1267ddf7bbeed6d89f5bd9944fa6efb119958f5bd6edbedf6fb7dbedfbc6f16f8fddce9b010c6adca60634218d,0x142f2f72447906b3a462227691e63c9b4244dbf2da4c9bc811791e60948dc8db612209142258f13bbe2254824daa918a47cbaa912a41290dc3aa4122091049e7,0xb312dc9116f120baf9b6ed3c874740f01e1ba376df6f91b910bcbdc910dd20b6479e508fee4f23e11cf42f2f7244790689bf4210a1797a122221ba416f25f92f,0x91486e7911e791f0788f3ded26bac294adc8ddbedf5b56d12664179173ab9dadab66e46edf6f74ed3c8fadab6c97e4bca3]) (by decide +kernel)) (A (f6 n37d6_1 (Y n37h 287 512 [0x98cdb6cc66691dcc191ddcb72d6e5b6b72db91dea477ac14adc2261203c443761130951182222310642ce4efef11e2c59f7f7be5e6be1130942261226e993cf2,0x1708984a4b74f58ac7b58ac36d04210cbbe5f0794dcce477724bd5007dd935c39b264af2fbcbc86ee4cb0f54bc88b26425ee4886ec226123188a11309113a3b66,0x21617b9d0bb7b6dba74db6e9b6e9d36dcc325bb9bce12092a4126e9b6dd3925dce9ba6dabb97374e88a1115bca8c41]) (by decide +kernel)) (f6 n37d6_2 (Y n37h 287 512 [0x3f9e417945f73b26bc228fddede85b08611322091136aadaac22612844c25ec14ef2776b6ad9b844c2508984888a45783c53bc8254da161616e2a7cedeededb,0x10b3cf7ee4b25f92f844c96e425088888a11e5ee61130942261231374244c250adf6f92492df3f3fe70f7c879ff9ff3fe7]) (by decide +kernel))))
  have e6 : 155 = n37d6.length:=by decide +kernel
  have f7:=S n37cfg (nx:=n37x6) q6 e6 rfl
  have q7 : L n37T 7 n37d7:=(A (A (f7 n37d7_0 (Y n37h 287 1024 [0x279e1924924d4b1a9625b25b25a996a65a5896962492df6fb7dbcb1aea584cb65a992491b3b2492496cb6491b0bc88fde15a2b843f47ef0aff4e36615fd44bb,0x14f54cdecded86c2644a4f0cb4e7084e76c4b427b61b0d9a8d46860c6c698279f34f3cf3e69e7960b093e1e79e10cd3cf084f3db07cb4f39cf6cf3cfa3e1e18d,0x214852dd37e08e582c537d37afac9cecdf2d66f969a3665f32f4e9c8bdda739ced86c2644b7b73cf486e738432d6c4b4216c361b34698c68d31a1831b1a60a7,0x431acdf1a1aa2c1625b2d4c8931e16c1ce109ce13e5ad896cb5baaaaa9418d4ced04b0739e739e7b60d1a7b3c1619bcb0582c16032d9685f67d8b010d378432d,0x1b7dbcb1aea584cb65a9924924b6497b6492492d96c925ed91dad8486f4d83469ce73cb65a9912dddcf3d9bce7085b010cb5b12d96b6af1d9d578eceb37c66f,0x344ea326e1c15e4e6cd71c550913cf379db6a5d52eb7374f3ba6dbced99bd3737364aed93bb6e9b77f0db924924d4b1a9625b25b25a996a65a5896962492df6f,0x1315a49249249524921a4927f491b91b6db7ab751abbe6d9d3cdb714dd1edeacf66661b735b6a5d6e6ff69ae9b735d33db9b99047686dd36fd6db7193cf32933f,0x151aee4924935d75d6490c5518d75d7535f2492aaab5d75d68c51892490e9e92492492486be4924924d75d759243154635d75d65492495555aebaebaeb460c18a,0xf7d6ddf5b27fa3cc2bde1c77c4aeff979510cf7924978ccf33642925e333ccd928e9773366333ccd9724779eb43708423bb9ed05c291dd327ac29c6ccf5d30,0x465fcf05ad8b5b16b62d6d6fe78b7dbd26bdbede32f197a4b7ad8a5ada49cf032f197dbeb6296b6b7addb7addb7dbfbeb6efadbbeb6efadbfbfab6efadbbeb6,0x2e48eef3bceea985b0a5574ff85736de84226cdb7f33ccb33375e26b32e35dcb870841551226b8085c4555621220b8f7625972b94d27ba622162e74c12c65f6f,0x1b2ccb321665a7513eb3d2fe97b33674d9d3fd2abc28530f3b0ac12de7b7a49779de779d2abbcec9eb7ca7a53cf3bcfaf0f3b870e1c275ef3a5577010b865eee,0x2e199b36599b3d76bb6716bb551c9ca6ce9b3a4b76659966599dbaccb33ae75cadd6659966599dbbd2fe97b8776659992332ccb857665d99966599b3d76bb67,0x7f3cfce69f9dafbcfcf27e735f26b0d21af9241d29af8ece2490a516a10c3470451c043126bb8b7dbdc3870e0dddadf6f7670edaf0ece129bfb16f925bfd8067,0x1915915e65557999ffffff92492493fa4924926c7b5d8f6b27e793f3f7fe7effcfdff9fbff3add9248e1d9c2577d763db1ed7f3f7f7fe793f3c9f9e4fcf53f3c,0x1729a5b7ac28f598e792dba6b15851eb3139ac28f547f22d8d9713767e5e544db37495555555ffd5faaafd5b7dbd5e6555799fffff5642c5799555e67ffffe485,0x4c6b27bebb3890212945ac34311c1147010c79dce79d24bbce96dc4bd93d1df2a7953cf3bcee1c384ebdce7010b879de7646e8fdd94ba477754c2d85c7bb3d,0x25a42c588f3c9b4b0432396efef6ce3cbe28582b1dcb104f3d31b9e447d1e7bf3f779f0f23c25479eaaa79e327963c88f576ed91eaf5e88a1e10e790604321af,0x12c23c58b27b72c23c59f8b3f169de58b167cbcb37dfdee1c16f60b3e5eb35cb382c9edd3eb9623dd17f7791484444a92a458a8bbc9ba2596e45dfde58b7f7796,0x11919ef93bc8f0936aaab68c9609e44630d9196abd1143056bbad1720d5f5796b7962dfdde593eb96b7967e2cfc58b169ce96efef6cc2dd2d0b459ee58c16efef,0x1ef22908889523c93ab904bbc88be9e260ee44633a3ba3917bb5b5b46467be4ef23cf26d5552c32582a8c8c98c366319da62860aeb75c2e41a4cee6318a22555,0x72ede5e1db43d686ee9add7d23b6d111691ca479ecf67e7e6dac26976d1908466476d6da085b4216d190982daf67b65dd73597cdadac0ddb6b17792a58b3e2fe,0x4246261aedaa912a32ab6aadaab692aa9112a5953d50aada67b2be911984b92a417b3d9b6b123b6bf3f1e3278ce7c9add31bb6b69e7b68c9e63db5555b69ecf6,0x4a8938ba73722]) (by decide +kernel)) (A (f7 n37d7_1 (Y n37h 287 1024 [0x7bc88952548b127372b797791118261ee444a9779162276222549529de458938b908f1117793b14691134bc9519222a2de37822254a888a82444622a2a22222,0x11927e24dae4b724463182312a4da4fc43246341f7237be93ba559d2255522197e232a42eadc97794222549521923c937b9048c44462f4889a5e4a91622e782fe,0xb698cbe20904952227e4d2ea8482af794222a54895221922c412090488825e912adaab6bf0cbf0c99b5532a32eed676b3aeeb6aaab68cbf3f0cbba559d254952,0x69bc212caea1a6fa6fe6cdbf3f537d379512a32545de5088952548648f2a20918888c51a44daf691db46466476def6d8da479e43232325950c8e154b19ed977d,0x2be292385abbc8e41227e7e2c5bbe4ef23c24daaaada13cb0c91534d76ca9a7bd114a0b517696e417e3c9b5523cf2db93c9fa477e7e7e7e0962c17d9f67e555,0x102bc8f2a222a2222a768c9510787e6d093684aebcc444daab6abde50889521922c4793d89ba26b2e44dada58b77c9de479e4daaaa32154b0c962caf0d55db578,0x646e382902d95fbc82626ec8dada156423cf26d5556d192c5865b5b646e382902d8de6e90689c3ba458bf2fde09524d6ea92797a548a882552f225488b522,0xb685555b5ecf654a444a907e9e6d2f23f3f162c119908f3c9b5555b4258b0c962d2371c14816ceeee907be4832321ef2d248479e4daaaada32582323233235f7,0x24a911623cb11265709415e44452282bc9527e54888b154bc895222d488f27e5533b9015e4444405792af6255527e54b2aab6aada6255555522254f54645d555,0x9042154bbca1112a4a911623cb151118254444522a21ceb6f7b6c6d23cf22c58b160aa5865ecf61ceb684ca8cbf3f3d9ed974adaf4f1048271e76aa5de508895,0x94222f48a1779e7c3fbc8f3cfd48f3cf54f54f23c8b111e79e9e5c27853bb9fde79e4120911edadc303de478482aaa108425bbc210aa1d421084b043deae4241,0xc28794222548955488b11e589d8892eb84a111148a111423c8a4222225495548648864f276224bee1284443a4508a1e50889522555227e2192c461576224c2e1,0xbf2aabf215e58b215e524285844a9422c50a46dae5249249357ed5f8b42d0b4e74b4e74b3f167e924b7dbedf6f7ed757e9ce962d39d92490b249242c5a4916ec,0x3ded9a8a163ef1623e1429242d7529242aa2d75d759242aa2d75d75a31460a4850a11488a142850a435e52142562b095548b42d090af2c459555fa490adf6f2,0x4c5ff950ef551f35b5cbe7f2a15dc45ec8bd936db6e8fa9e6e6d83336db60da857a8833077f796a2c59dbbcb16502e3a58b27f722c7d1e58bd3cf2c58b516ef,0x1612ba6e9d36d0e6dc5576fedb6e67c6c987f69ff0a2d8d90403439ed36dba6cc37e5cc1b6dc0976a1ddcc2d85b61736171736da1b6c2ea210fa1686a15d82ff7,0x5dbdb6971dbda1cdeae6c367f6dc6d95b69dc71b33d3dcd6171087d3da771c577f307493e4b8d3236614f76f6971a5c68d6163662f570b1b317e5cf5c4209e61,0x91ea2ddc4ecb4c2edb4b0b2616e6ecb9b07f6dc6d95b64dcda52d2fbb6d2e32616e6e60fedb8db2b6c9a76975db6971930b737307f6dc6d95b6e200654f9b76f,0x252aa171d2954fb914fa3ca5e9e794a5a2d186cd44629eb5dca47b6876d7e7b3d9b4f3c3bf3f3d9b475b547b904fa3c24dadafcda56d3cf7b3d9b084a04f66c1,0x68b1a485e85fe870fee7df7dc8dd1ba794f2af97c1fd95e51d2914f1ba79486efa53cf53ae5a2eba94be87333623c8f42f42f03c0786e8ddbdb5545a29657caf,0x347b5178d23d0bc0f5a381e1ba51ba51ba51ba542f6ced21781eb47b4703c51ba374b2be5794a45294bd2914a4528dd294a8a44628c121795a3901e21ba452a2,0x13cf0f4a65e57fa3bea957209f4784bdf634a5f4f3f5d5b084b509ecd8247b479a3d4a6dca5aaa532f452d4af1d1d95ea5dca34fa3e8bd3cff6a8a5a8d6cc62a,0x5a3cd1ef73ee4a529e79657fa3bea9372f4fa3fd2294f3ddaedf548bd7baea5291e4798c59d2cefbefb90fee40f01ef43c9da087d]) (by decide +kernel)) (f7 n37d7_2 (Y n37h 287 1024 [0x13fd67aacff727fb995e791fe97be9e0799e00f1677df727873fdc948f29e459d678a2cefbee4f0e7fb9f48fa3ca80f01e536e5a9fa91e4791fe87223c8f23c8f,0x154ae1fdfeef2c562f0a523cf2f4a79eaadcb45efef297d0ebe5f11e47f7f794bdfded968a5feef2c55ef0a523cf2f4f3ca52bba5efef6ea8a8a7ad97291e854f,0x9e797bebba52fa79e17b361fd084a827b5b7091eeebbb5b56cdd2a97774a5aef93bc8f3cbd3cff5dd774a5319baa2a774f6a6eee91fdfdfef787f4a53ca7973e,0x778de37854aefb5f6aad7de1ef0e9bed74e9ef11cde1d37dae9d358f532f472f4727da545454ef5555153aa27b3dbd0e92ddede877b3d9bf4f3c3d2a97ef93d2,0x42513cf5553cf41e83c88ff4f647fbe9143c3e9e41775ddadab629e797be4f553b97a7d1fe914a79e2eaad7f551bd7a6314a4791eed76ef1bc6f1bc6f0935f78,0x513c89e9bea637f5cfbfa79ee74513d489eac563cd9008c55abfb18c55cb9eed97b9cdb3d9edb4b8c99efee6dcd83fb6e36cadb3cf89e447c4f3d089ba7c3c8f,0x174dbf5b688b9d1ec904cfe198a2e6d086fe68d2256eee26e6db41ec9b6dbe09b6d836d9ee56aee3db9b6f72f3d9edb978719ec2e9cdb9b33dcbdb656ddebab77,0x1736dbb0d89d71930bf5cdb9b99d8f9c8f76db3ddeb89b9b6dd83d9edbf37b1d64cf7eb9b7371acadb8d9ed2dcd83a7ba2e3db9b6d07b3db735cd67b3db9a1a1b,0x9fe9ef2ddb6c99edb775f53ae33cbdb656d933dfa7b6ab7b9dab96dcd67b3cf89e4de2bb6d9edb68a932c75933d9e5edb2b6e27b6ab68656dfaef5cb4f33d93,0x4f2f6993c39f4cd3b0ec2bf7287c23ca57914888f23c8f23ca1fe91ecf3db7ec27c93de6fb09f364f6cdb6df7b0db8db4b8c9e79fbb66fd6eceebadb5a79b3cf,0xcd9ba479e5b63cfdb386f9be7050f84797f142223c8f23c8f2a3fd23cf3fda67a19e4791f4c9f4c97a7873c9d8678763cde479e5ed327873e99f37b3c579bc8f,0x2588f74552f3cf3f59b34f3e69e7a1e43c7cd3cf3e89c3c8f091ee71e07fcf610b813d959e13e694d3c8fdb1fb623cf26f928bcd6fa6cdd23cf2db1e7eda6ecd,0x16e6ecb9b0616dc6d95b7e7c80274e44aaa01df27791e127e5557e0009e4464e66468da22860c6c690552ef28444a92a44588f2c54446095111148a8960bac37,0x689f8b3f162c58c5a18b3a8ebdb7536e9d36de779db67eecd5db656f4dcdce9b74dbbf86dd326dfbbeeb72364dcdce9b71adb592e4dbbcb482ed32bb6d2e3261,0x4cdb4e9db6cf06db666669cc151889d364df79b74cedb26f74db6e349bdb88ae4dedc43774dcdceaddf36e37dfde5a8b16efef2ccd4b35fbcb1659efde58b116,0x5eddf377bfbfbcdde61b33a2b6dd36dd19b731e98f3728de3721ddb74db90af4dd1edc9f767ba6da4478d3e34f80002afabc214a4d1a68d4c9124409004a5b33,0xb6db662af6e1b74726f6d94eb6e36ca749bdb91b906ee9cbc3ba79937b6cdde57df5de6efbbfbea8c55e62afefefaefeff63d8ef285dfdffddfdf24efef2efa2,0x2471e27e22c4628635e579d5edd81999999b6fff6e364cf6e6e60c2db8db2b6dd5f1d7b6e06d9999b7ffb71b267b7373006c2db71b656db26fa6609bdb26f26f,0xb6dbe09b60db6ea9b71a3b33336f93e71d30b7373347616d95bef2a2ef7e30fc4fd445bbcb77918b1167e2cfdde62bbcaa89f8e3d4fc62c58c50c42ef20e4522,0x5ccec2ccdb6e349b74cee35d36cf6b1d64c5b3737399d95b71b69c9b70333336d2e32616e6e60c2db8db2b6d57499dccca2a930b3c993336c344e89b7036e993,0x5b71ad99d3cd76db26d5dceea75c721ddb656d933de5d6abdced5cb6ccccda726d5336d83a9d63ac98b67eb5599b656d8306dc6ba6e89b74cedb13ae32616e6e,0xc8d93737307f6dc6d95b6b6dd6eba75a31508f800252009298a62a64491e17173a24c27b08585b0b3536ecf676da726f6ed9dfb0db8db4b8c9e79ed9d976775d,0x571b804cbf0bcd85e63617e17e17b9db2fd97d62b10bdd6db80001b0bf65fb2fd97b9aae735aadb4b8c9aadcdcc1fdb71b656dadb7736b7dc9a43764db4a5b,0x4f3fd7a9e66645e4d9e9b45cdea78cdd1bb67c5172339ba3b76b99a3b3333336df27ce38a2ecf6e6e668ec2db2b6b95cc66ed332174c44d3be732f997a857,0x40172b917ae3732dd70bb591798cb9bd85c537]) (by decide +kernel)))) (A (f7 n37d7_3 (Y n37h 287 1024 [0x5c64e9b9b9ccec2ccdb785ee71ac3c39ccee35a837666db3dac75934d9b9b9ccecadb8dba3ba3b718802e37d4f3b43c19da67699da45eed5cee4d6fb9376878,0x76cecefd86dc6da5c64e9ed9faeceebadb8d6cd85f85ee35e4bb6db22fcbaf73ba9d71ca576d95b64cf7975aaf73b572dbc2f746b522edc6b76b9cceccd89d,0x1f7d7eb317ac9b9c58304ed3b2645edcdcc183337eb60e4ed3b2645edcdcc1833333666fd6da5c64c2dcdcc185b71b656db32a37767b3e17e17bdd76db69d878,0x578b916672cce5299ca522cce599cf6c6d1ed2aa2a61e61e5def3394b33948d847b4a57914889878a348a5339435146a724e4e8ba24ab880000800801c0e066,0xa3f766eef3af8215f097afd7739d530b615faeb6dc0c56be7daf662e85eb6b97cfe697dbbed756ef657abfb1aa5f6abd5caea99ed2a23db1ac3c7b4936a61e,0x60cbafd75c6e6286cc75315ffcbac562b158782f640231997fa63d31ed9f5ce8c6364c57ff2d2db897897af9c25ee5fafc9ee4f077cbedd7d23cbe5f2fa479e7,0xc37709826d752959b2fb3e5f3365f18c6be435e554463042be225f2f8215f2a577b6f23cbddcb676c72d75dd776eb5f30f5339f31f30f391e0fe99969af370,0x100f4d58f7dac46318c6318800046318c63189bbca5efd6b158ac56357b77f7cddefefef5f6baf7eaf6d48bbffbbfbe49dfde5df446efefef6aafdf5de619b336,0xabb9fbe36bbcaa89f9555fb73962db9ca46c2ef2845222549f88b16e72aaa28d69dac561a7400000001a76b15869d70e1c380000ac1ab1ed62b1e9ab1efb5800,0x122d9ece5b3d9cace522d9cb67ef4e9fbc9c38271b776eb8b394b6728685de5fc5088b6e97b0452b3957b145ec779512afcabf12aa916dce5b73956e7a2c4595,0xc657699d32912f57737eeb8c9b999b1176dd326d876d79b8429df3b43c3b45d76bb5322499e5f73be1f0b9905c0bb5958780af37084c5ef24e5de9d3f793b6dd,0xd04a520fba5ee97bbeefbbee953ed2f7529bfbbeefbbee95512f777dafb58abfbafdd64e9d37dae9d373dd8fdd7fc51937dae9d3a653ae36c4ddb37b4c3edc53,0x555492494a490aaa82ffcbeaabffffff211e11e242aaa1294a7ffffcbf88a444a9149252914be5f2f60a52291211ffa64491e1242aaa027fc648925a65452914,0x85b73765cd85fdb6915da6f76db8d95b6be5db1d708d90b39bd98b0a12b1584aaa5ffffe5ff97d557f24856fb79215551ffffe52428508a444a942f97ca42942,0x4ada5b3fedb4ba6db6c57b736d0e6b8aeee99edcdcd0dba74db74dfadb6544e999d1315edcdba6f3b672ed8cbd37373a6dd3a6dba6efe1b6be5dc4db4b8c09b,0x9149b9b7f6dbe09b60dd326db6ab737f4b8c985b9b985fdb6974db71b2b6dcc2db730b6c2c2db6d29f28fffe2658bfca18bd010a5279f18ffcffe92d17ffa2f9,0x4aecdca51fcbc294a25ba70749b9bfa5c64c2dcdcc2fedb4ba6db8d95b69488f7c89084a7ff216e7890aaa84a52994fbff94f88938b9525762e52f61fbb94a5,0x2db71b2b6e20bb3dbff73d5e19e3aad2ae72a2655555550ac5524ab99372aa9ea830aaeb0af555aa6ab0a5244847fe991256fb79215550f1effde3c4492a737,0x5c1093083085848af0d042c2c288b9849d898585c2a72fb773ab4f9b6e74de76ceddb177a6e6c4ddb2d76dd3a6dba6efe1b64dcdfd2e32616e6e617f6da5a757,0x17f4eea1593b83fb6e1582bb992ba78d83fb83a72c8dd31000d0e7acf737f4b8c99edcdcc2fedb4b4eeedb71b2b6d08084284203cd821087df060524785842e0,0x598bc5eae1597ba6598c5f973d0ba616ebdc2565ae0fedb622e573297a7f]) (by decide +kernel)) (A (f7 n37d7_4 (Y n37h 287 1024 [0xb9b9dbdfdb76f64db71b2b6d9eba771cf433585d30facedd2e36e9cf5c2771d383ace5d2e36e9c1d66ee971a635d78570971a5c74edee159aba5c6971d3b7b85,0xb9c25ef3a47767aef3bb42176897afd773b4bba5da5beeb75dd3477a6ed0f0ed76b0b0bb43c36b76ded2e3b7b73730d9fdb76f76f6db8d95b6db3f72697193,0x5b6e3656dc5ce1373680b8c985b9b983fb6e38db71b2b6c5d740174cc54aaef385c05c391fbb998bbcef3bce955de779e9d314f0a798585e779dc38709d7afd7,0x164cf6e6e617f6dc71b6e3656db84dcdfc2e32616e6e617f6dc71b6e3656d839c6d05dcc185c64cf6e6e60c2db8e38db6e3656db84db8185c64c2dcdcc185b71c,0x1fbc792922423ff22496de5296f85294b7953a74e9c00000002318c6318c400013a74e9eaaa80002318c7d37befbefa6f7df7d00008c631f4defbefae39bf85c,0x1098fa7652f0a2d8280404219e646f3d5fee737a64491e12fbfb7765c737fdcfe1a5d5b90b0b174a5e2e8bac2c22e94bdb477fd95feed3224adf6f242aaa1e3df,0x4302926120938284308439b0555498587df05b9b8653bb810942c210b4bda5e4cc4ffd24784a2e74529a49e1f85250f21e0b0bb5f6bd29aa728254ceb0d507e1,0x595b924745d1745d1fffffffffffb9df8e35ceb5ceb7373fbfb72471c8571b9c5fdfdc656c3029d9ebcf430294c66efb9d85d4218b31785b31f210c597bcf421,0x14391f0dbe1b7c36f86df738368e3b7bb7b73730d9fdb9238e42b8dce3fb0d9c656e1427474255c5ffffe5ff97dcefc7193b7b7373fbfb72471c22b26e71fdfdc,0xa09243a4dfa4e22f94cff26c98b66924fee4444ef11149951492492210847ffffffffffffffc925bedf6fb7a10847ffffc9249242c9249fffff242c9248e8e8e,0x5b2b708eed72ec11da9976e6d8f9b6f737b6e616db656c74747475c3ae1d721c8fffffffffffb9df1d63ad6eb5badcdcfefedc2c656a05ca5656e657f7f7195b,0x157eee11e990e4db8bbdcbd96154bb6e11f6eb7d2fe97eb9d72dc23b6ebadb6fb3708ef69e6d95bc11db7e847db9d73ae5b8476dab96f737c2776db6d57b4f3,0x533ae9937363e6c4eb1d64c5b373732b1f38db661b336dd36cce63ce381aedb2b6e05bd3747b70fdd9eccdb70e11dd8b6d649ca97723c23c2572cbaa933da9b7,0xb75df61b71b697193cf3db3b2eceebadb4ceb74f55db6c9dd7b6ae6a75c7035db656d933de5d6abdced5cb6d33ae9937363e6c4eb8c985b9b9858f9c0176db,0x49d373730b1f387aedb6ee9513ba6247774aa47230c9864864c461930cbba629dd2aa2a91e47bc32630c9434231188a444623118864a18d7919a69b652b64dbe,0x4210b685b421810b4aab7652b7b66ebbec36e36d2e3274f6cfd76775d6df675b91dbcbadab9a9d71c2376d95b64cf7975aaf73b572dbeceb53aedcd8f9b13ae3,0xf793da89ecf6377f79a6ecddd5b0d530173cbdebeb6ddea6db67ba731e71876d876dbf37a6e8f6e999ca176db685b42f608421085f9ec16d61085b42da4da12a,0x65e356db6f57d9b86ddd3cf9b329d6dc6d94e937b7236fc5dd39786664dedb087d6f6d757b3db5d5ecf6d421d5f6d5f67b3da6ecddd79b736f63509420bdbbe4,0x7d74ccf62d482da16d2a6da093f6afcf62a7e2606eda166c16d0ea17b1504a821a0842fc1bc53584f620e4522209049f89a4b9409af20b0d3d65e1b978d75978,0x16e46c9d3d599d36cbd1fd1c8997a3911512577f472aa2a22af47227055fc445088bfbbc8a422227b14dd2317792c78956bbe370f0c55cb6774ddb33ba62e878,0x194508303ac35f24314271214a18170ece243042635f21a0fb918d546266c60875d7d293b48c2ebb42ed098c67eefa3b26d2cbfbbe9f36db6e09fbadb8dbf77dd,0xc]) (by decide +kernel)) (f7 n37d7_5 (Y n37h 287 512 [0x69d3737331a3b28f9c6cad89d2a213aec5a3bb04ec5a390f8a3e29147c43e28f8a50b08a52bc8a44452290f88a275b3b4274aa89d8b47b47760a3e1f16148a45,0x1738ae48caea1729595b9958f99475c76f76f6e6e6563e72313a6284eb9d873b0e761cec0f8d1c7c68e3e3471f1a38f9ce34770b19598a5656e6563e668e275d3,0x1aed74a3a5087641d2763521f41f148a3e21f147c5292114b9e08a44452290f88a3b20e95bede4ec6babb051f0f8b241d9075d1c3ae761cec0fa0f8a3e28f8a3e,0x641e924907a556bbead75d75318a3252494925be4b7c4df5a3914296114a5fc50888a45ae94b5d2948b5d2ae96ba5ae9115294a49c3826fad1ed1dbea29148a5,0x25b69b69b62db7a508a4921a119be2db7beedaa14292485545b6f7ddb19be6f8d2483d24920f492483d249359249acd75d7592483d2490d0c1a8da9b5341e924,0x98a75b8dc7193a7abd599d3927f114224f0a428452490b5dba508acf2cf67967b3959fbcbbecfdf67a850a4922785545aedddbbad9fbfbecf24fe228450a142,0x3aeb58d7a8d24fe228450a142292484df6a55d2295d92ba5845ae9574b5d2d42852490aa89bed756f8b5dae9649fc4e32850a372490b5d4a372490d08d45a9b5,0x19238e4abde38e49246e4926adf6adf4aeb72576cf2bb6795d2d74b5d2d74ab75b8dc71b86e1b7cf56575d75241ed64d75ad6b7b121834d46ac6d4d5241eaaaaa,0xd74b5ddb7cef249249373a49f6e775d7db7beed8b5dae964959bc71c9248dc924d5bed5be95d6e4aec95d2cae96ba5ae96ba55badc6e38d6eb5badbe7ab2baeb,0x325764958bc9249249b69b69b69b6f76deedabb2bb2bb6795db3cae96ba5]) (by decide +kernel)))))
  have e7 : 334 = n37d7.length:=by decide +kernel
  have f8:=S n37cfg (nx:=n37x7) q7 e7 rfl
  have q8 : L n37T 8 n37d8:=(A (A (f8 n37d8_0 (Y n37h 287 1024 [0x2dc8179ffefb7ffdd7fee2efb43beffffa7fbad3efec3cfbfbfe93fb5935d6b5adfd21834d46ac6d4dfd27f555556bad635ea37f569fe2b6b59ac3434aad2f54,0xc90b246318fffffc90b24fff7ebffffaffff1ffffffc617ffff5fffe7fff9fffe491d1d1c8723ffffffffffee77e38dc370dcdcfefedc91c7215c6e71fdfdc65,0xa532d32525296af1af6d18b064932584cb65a9abc6bdb464cb6b2626b531a992d9248c6318c631fffffffffffffffffe4926dba3f7486e905e318c7ffffe4924,0xa64b5294a5258496293e2c51625a996a65a996a65a5896961294a529aaaa2c527d4584d2532d4a71d294c96a597894a65b3bdd2996d2532d9a584cb6c96132d,0x39f2f926b9cf0cf66ccd39d32d96a52992d894cb678ba532da4a65a649ce94cb52aba532da4a65a529636b1a8be34c73d9b273a65b2d4c6d63517c69932d898d,0x1b263360c66c25294e6318c68d318c6319b094b60c634698c66c563435698c68d84a5294a4e74a4e7867b273d99a73cb532d4cb532d4d9496132d49ce94a52be,0x33435a6c0d6cd8d0c0a53a74a53a74b37d337a5174b612d84b612d84b612d84a74e9aaaabd4cdecde93def19b094a69294c6c4325b1395cc66c518cd89a6b2d8,0x619c273866cd9a1b21a0d4d0d90d9a0de0960293def2430e78149cf38dc334e7a0cd39e6cd0982939d2131cf66c87df7daac193b410842193a12c04358327421,0x1a49cc39872939067aa9b566acd4da35269346a16d51cd1cd55555555555555555555556a955b5552accd9b6427384e70cd39e82739626962c9628b13b5e69ce1,0x9a8c66c7befa631a34c639ecd939db0582c360cd88631a360c634698c72727272727272735554727272735554935d93e64f92bb9c9c9c9cd5555eaaaaaaaaaa,0x14e949cf64e7b273d939cb0d82c360b0d82c361273d96c594961298d8864b6273b98cd8a319b0949cf66cb6129d3a5da2ebb52bb9cf66c9ced82c161b066c24b7,0x1ad22e2c3c8b8b924747477977900000000073813c72370dc3f2e6ef2c0180372471c83ae3738c1838c75b801bddc01d0038b81d9703000483ad01830f01834a7,0xb826e6e70c5dc3376ecda5ba6dc6cdb924745d1745d1924421088c5c874638dc370dcdcd0d0dc91c727ae3738b8e38fd6e463bd5e317518b8c5c11fbfc41d98b,0xc85545ab9dac7193a6e6e74e9b9238e10eb26e71c71c63adc9019e145d1d974584fbfc062d8eb48e30f238db4b6e4ce4e5c8d937373a74db3964db71b1d6d9cb,0x1d75d6490c5518d75d759fd2492aaab5d75d75d68c183146249133bc920ec924924924712491c492a49ac935921a486249fd2569248bfde4924284e8e84ab8a4,0x1f753e27cd8ab70aeb13d8b5b6a5d52eb6dcdd0b5d36f1d2dc8de79a637737ab9b4ed2db8db1d6d8b5b8a6df07b6e6e6e1b86dd36f19db696e378edc6e4924935,0x5bffdb6ef36cadbfb60de3b7f6c93c49ed5ce9b5457d99bad97e359afc4dfdbf69b375ad693225ce9b353a529dcda71b937554f3d58aaac7ca11e6cd9a3f5f7d,0x52da5b498abcc330dcdcc0c25a4b90661b30da583c74e3b69662af6dc370dcdcd2d25cb69661b30dded6de3a5b91b4c2ee9b9b9a5b71b63adb4b70e9b9b9b80,0x9b5294ba9bff4c4bf29d7ff69abeaf4baaf77ecefd9dfb1735797292e525ca4b973bf669abd2eaf662afbdaeaf6e757b2e5d5e94a5a6af4b4b4b9ae6e4b4a4b9,0x91837c9312dc24c7c9d62b1acd725c94a754bf1acd7e269725ca53ad17eb45e991297dd3494e9739a525cd259731b89d73abeb9f6b1f366b16631ac07fe094d6,0x63d5d19a46624653b1c4791b4bda5f494a529a4fedfb1725ca5261b3a61b3b8e94c91294e99ae7252969a72258eb4c4d155121555188dc0c7fff482521a63045,0x7576ae75975973bceaefdbcbb596ced65b3acd974923a3a3b576b24862a8c6ae76b0a76491d3a7ab9bb5746198a6e48e39132bb8dce38e0ec7247123a91eae,0x5f8fda5b4b6b3fb57ed2ee5f8739f896d365b4d96d2da93dacb6177349e96cfc39cfc527a5b527a5b25cfc392fc39f873f1366b9c97e12e7e1cfc39f89bacb6,0x5dabb5924315463573b59411e491d3a7ab9bb5746198a6e48e39075c6e71c71c63adc91c48ea47aba3d5d19a46624653b1c4791d996d2dacb9f873f1ab9f874d,0xeadeadcd74d7597abecdb86e1cd736e7cd9fecf1d2dc8da5d774dcd3b4b6e6bd5bd5b93adb71b1d6d85b874e2e6c3b9bf2d0db8b71bc76e2dd66dfadb9247474,0xfedcda6bf0ed5cfc266d9735f64b9ae6b9b35dfb25a7f66e6bed35becf57da4eb7d9b9bf0df66fb39ae6b73757db57ab9aeb2eceae7e757fb7969765e3cdd5b,0xb6db714dcdd63a5b91b0676e6e69da5b672e9b6e363adb396e09baa6dcdcdc370db4b71bc76e374db8d9b765f67dacb9f873f0e9afc6ae7e3f67d9f6b3fb736,0x173a6cdfcefe766ea94e94f666eb666bf13757e26ba7fb7ed366eacf0e4d83b35cd59e26ea479e518cd543abac625361edc1fac49f9423cd9b358fd4bd2d4f39,0x31bcc46f8de991229f0a7c94ee4ba6a5294d2529a4d34bfdbf62e4b94a5c72aaa934e1263e7bf9e9897479f483cf407fe094d1f45294c1f52fa97ba6eae4c89,0xa4b9fd8b9fd9292e637a637a637c6f597988df926565f1bd65f1bd65f1bd65e5c9731bd65e5c9731bd351bcc46fa8dffb46f0ebe37a53a4125c97211bcc46f,0x63188000493d92006f97000a00088000045d7000a0008001000131be37a531be37fec1d7fec1d7fec92e6379729497292e5292e7f62e66fec5cc6f2e525ca4b9,0x79993999399851e1479ccc28e890a3a2147851e147851e147ff330a387921479248c6318c63100000000000000924a0ee9add37ba6d78c63100009249249ec91,0x32419920ca3994732828e828e8e64a3a1051e86ba7174eae9cdf994239928e84147920ec9ccc9cc94790a3c907649399e789cca27330a3ff99fc851e4e656ec,0x191f58692419ef19ef19ef19ef19fe9248e1d9c2777d64791f519efef19924522f2483b24920cc8332451ef24917bbc833520ceb20ceb20c9a0cae379066a419,0x22d76767676c674a45b24764e79c51d743b59f365d901ff81cbb48ec51d2bb416a797763cf76632ee726b7168b5d533db3d2d20ec09764830fe9249249ac91f5,0x6211ccd942101ff8287743844296210af93c4c9fe5513315558a2cb417f35e4ff7d3e27a01504aa903c05b6f4e2e2d168b53cb8b45b6f94f4a79c3b0b45a79d,0x1441d4162110a5fcd798c50e0ee69d8a2cbf21f7c1f2fdf45a002090a41805b0cd24f6a49ed799e67ca1084211644c8999baf9433334f3b3599d5db5e93299399,0x12aa2876ee726d73939754d2d21409a4830a6ea6ebccf328f28422ca1135f6d5f6d508479f7def929449108a32e87642101ff85943333545bcd667593bac9d2c,0x1cf679c042e022d85b04e6de9cdce4e4e541b9c9cdbdc3b28577670949cc92de9067708b36501ff80b5d8e4e546b9cc6c9dde36a26f1b1627f783b1b161ca837,0xc96f4e7adee05a9d5f3d6516519ecf2897cf7c3e19eb7b806770e142bbb38cf67b5e33ce0b1c41d7058e1d9c38cf28974b8480412148380763cf768eae10a6f7,0x290d921b44cb7dbedf6fd7534f1a7b5d4364a5290da492b6492483b249206d206d241d9240bc9036fc81b40da06d03681b63c0d96ec81b4903681b40d929cf4,0x4000000013ffffffe8aba797512ea0dd0842000027fffffe485924900002485931fe000000000000000000001cf1249249110d3da9a7b59f81b7e40d921b2436,0x12d9e56d9cb672d9cb672d9e8bbd6cad95baf079dd7851afaf1b776ea8b7b394b67ad96795b674d9d3674d9d367c7c7b3a6ce9b3a7fffffffffffa3e84211f00,0x14fd3f47d09924955548d75427ff4c9206f924920ec92493ff9241d93fffa6489924648991813ffffc226044c924924913dbd6cad95bb764d76e9e776ed277ad,0x5b6491c3b3852aedb3766eb6987e7e3124927b236c8db24924542f24917abc8db5236eb1b4d2369891b570bc8db5236c91b648da9924924889aa3547ff3ff9f,0xd9b36417c53a109ce5da476f7df5da39cec79eec2d16b11747eec4dd35bbaa67b67d97662ed1b2ed662e3249359246d9badb375b6493fa3f187e3061b5fb57e,0xc6a3c6a3c6a3c6a3a631ceef18c63108c6a3c6a3845edbc6318c6318c6351c238f18c6a38b5ce16a71716a97705ea9e54f3876168b5d9d9db19d32273ce23176,0x14d474562a3a1151d151d09ac56134cdd4bba9b7532e8a8f51d1584d63dac561478c563d51eac28f547a8f5851e3158f547ab098c6a3c631a8f1a8f1a8e88d47,0x5c3b29f7767165273248ef920cee2366cc53a109c5aec7272a55e36a62f1b7b14ebcf636f639c554472730bdd20bc3574daeea9d9766351b35662e34dd26b158,0x1427536e6e5c033b870a7ddd9c67b3dec713d71ec70ece1c04365c598863643662e22ec79eed9ecf46d7486f1bdd37bb8085c045b0b609cb9c729cdce54cbfed,0xebae7a4925567ab5d75d68c5189240df249241d92492492483b2491324cf492324b323027e7e044c933d24ad24903c9244c89702dcf0439eb31b314eaf9e427,0xb7f7bd7a1683d241ed64d75ad6b41e90c1a6a35636a683d241eaaaaad75ac6bd46ad2b49a6f325eb481b5ab59ac3434bd5ab3d24924935d75d6490c5518d75,0x9a8b18dfdfcaadfbe165f6f156bf7ff165deeaa5e8b552a772cbb5dfb52dabf2a572d5458c6377de338b731de5295f8cf4f3f18b16355e35ea35e2d5af433937,0x1efac67d2faf794a5acda65cf23b698b16356ac67cef58d58b435691e16ef315dfdefc39d7e1cebf53f16ef2dde58c58c59f8b3f77983062bbeaaa9f873b4fc6a,0x1572eda5bbcb779631636a67ed4b19b7bf5d7bd7d9f2f95bbb6ae791e4756aeda62c58dfddf0b4effe2cbade47a2d523ab372c6336eba965aaf23d16a91d52b96,0x57ebc586fdffc46312e775752d55566e5545969babd7a2aa54ee441a6c52e5de52912a4fc4588c41a6c4ae467daf875c34bbf5d7bfbcc36ae77b36ae791db647,0x1318c32630c98c6bc631866b1a1a4fb98c6833de608c512afcabf027c4a827ca916ef2ddf46351631165557eef315de41b54afdc9f9555f8c58b1bfbf960bf7c2,0xbbb23d48eb45cc3261930c9864c32619774c53bb55557aa4791d67bde30c98c6a37f1a0cc3186566b98c334630cacb731867531864c619bc6318c630634698c6,0x37bf831b607f9b564b869b682b5ddb6a8260aa576d5e2e1336eba85ed5832adf50fbefa10843582fc10d60de086b06b568195ef29deb0605dd314eebba6247,0x95518aaa8aaa5bb97a3d5112a5454545554541bea89edaeaf60b685b434db416d7ed5f9ecfd4fcb65d5abb6857385b43aeba85ec1a0d50750eb41bc17e0acf7,0x4c6976e636f1bc156f04aa95757782a5555bae5bc27775befbc2bf72aaa256eeaaab6df78aade28aaaf55552aad55557f6f10a57f155152ba96aaad772352a77,0x1198630cac7758ae631864368c630cae733698c32eeebabbaed175dab6ddb64791db465f9f864c32ac5cd4630c98c630637befada63368cbf3f0c986618c68326,0x1774aa8a95556cb8c98c326255ee6a31888c630468d3112a462310cf5d731888c6e62e467775d5dd775b5ecdb23b6c8edafc32fc32fc32fc3266d30cea67efe34,0x119315e3518c446860a4698ab142343486283263111a5e28ee9512a61577483555574b91864c326230cd18c655519fe3428631069895dbaa62d553118c32ee98a,0x962c62343050a522850c623142c6908d2f14774a13bb23ba5523918660c918668c461930cff1a148620d2315118ab18c5a98c520cbbb23ba5545523c8f5864c6,0x912a47870e1c88f23cab1fd15c8fef285df23f13f6a5fc52423778691883918ab119fb5233f1685bbc8c6a2c459f8b3f485bbe4ef2aa27ed757e31af15118c6,0x13e143ff8b5d4aa957ed5f9ec41a79eba5c95cbb6aab9d56d566e463d79b9e627b6babd8834f3d6eb9536ab4ab6d12a373e8f5aee54fcfcb45cab1fd25c8ff7d,0xc305218291c148e0a4fe93fb5935d6b55cffd21834d465ce6d4dfd27f555556baae735ea34fe9fd27f80e1f59ac3434aad2f543f52d4f255b556dd4a95ad55fe,0x6164924858b4924bd79249fc50a17f17f4290b590a16b2490b5d4bd890a11a4921a11a8b536a6a90a17b12493fa15516baeba98c51a42855a49241d85a949a94,0x16d95b7f6c1b73aedfdb925485a165f2f2493590b42dac924d5fb57e9fc5a16921a163163167e2cfd521685972bc92470ece16fbbf6babf18b163490b42d24924,0x21fb73eac6cf8a52e7c6fff3ef3e5f9f39f7fedd475edb6ea6dd3a6d8b45adb27763aedb157a6df07b6e6e74dba6de33b6d2cc3a687368cee6dc2b837ffb6dde,0x2a5dc1782fcf9c0bdcc25f93dc9e5f67c0bd83be7dd1ecfb3ecfba3c2d47eec7dc5b9f1e7e7c0bd84bb9cea99ed9e9d7549b95f4639f59f36417c43ff]) (by decide +kernel)) (f8 n37d8_1 (GX 946 n37m (Y n37a 287 2048 [0xed9568e007ca61136c9b94cf80d3031a3535fe0959cbcc85bcc3d7d964eac86283c6fb1028d2b12ebbc3206b9569a4f851081ec76af7436a836def71201ac03,0x113410c9e5149224349d0d7a35a8cea1a59b890d2c866d36d0d4ea8307652d1e97a120ece5e646de61abecb275651c30b6f31740e37d88146950312f3b99e72a,0x1408fa99e21c267bec7f719edf3c56cf9184b4464ce135a64ace21a9d0c64984b44426909b0486d182a606b5194b27a1830d4321b08290c18697d45ac904ae86,0x1d19ca8cdcd5ccf4676db699b6da99a98d8fb425b09e59c2b3cacfa08fda0c6d9c9c9c27967271f7d21948658f9f841539399f9f9e34ad9b3cf749cfb35fc9,0x82516897313cfba0635a08943d40ff03a9623d46519cfd2328ca33736467699ad8cfd988cdcb88c99bb33533530cd5db633d519b9a4644b609fefb6c676e8ccd,0x1a7d0aeaec6e978a58f36509a1c26a2bbd46d469cbda5760fe6f7dbe5215afe8a79583ebb5013c1138a33116dd2dd2de32d25d9693aa705ea704f1b349492b1b,0x1a778a7a9c69d2876d2876d9856ee3b6943b2e851c3b294f14f15b3da53bda14f6834ee8568553d3ea0eaba0eaaf9ee9a87df4f53e8040105bceded53ea3ec7f,0x12a36d7028755287552875528755d429e1a75e1a75e1d54a78a1a7411d54a04a1a747651a9743b2bc3aa95a143aa8eab4e3aa8d3ba834e8edb30addc76da7a7,0x1d40da27981b4685d6944630441032ee8f0cbaf68f9e89a1c2314e6760cef69a9a14f5d89eb4293d1328b79dbd45a9b2f0282282fb70d3dc6778a42174614f,0xb0332ea6b0233282c411a3dac332b0332b0332b0332f9e79e79e00f87d7cf3cf3cf1d90fabd9ba7b3606dd95d3f3e359d6b3aceb3a4f5966606dd9eed79f25,0x8cfbacf30f6b3da41033e8d0ba19f4665d359e199608d48218d34602759833aeee13a8cea332eb0ccb043c13ac10c6833ae813ab013acc19d77709d467560665,0x1204081098d930d15db634d48102043531b0d2d6cdb634974686e8d1d204081020417bedb4cdb6d4cd4c6cff896c60665606657a087a0819975a0819f7460e,0x17a9decd5d879857cde29e2b9cfcf3cf20d1eaec69857ccd3d2b4573980fcfc293cd1f90e69e1d9e0f6e53c347a3df149c1902040810204081021b6b698409ed,0x1e65c9dc9dcbcde97a97a9e7539f1bf8ece7ab9a750efbf4cb5ba6424bdd397324f94e49c93df894e45799f88f33b0af9f2c6b963c2b97f95ce67739abb003f3,0x16cd8533785514f415c95cd168aa77b92b9a7e70f92b9a7e73e4ae7e3a852652b269ed39b2aacd3a6215e15068fe69d8d98a7d53bc53c561be291e9e74fe37f3c,0x1bf9d4a5b466a7afd44c89ca3697082a34a3676f2aff8415842b2b79b1b1baf9f21afb6ed8a93de805097cce4d75a04bc4d51be06b28b2f29eaf7efcd5581f6,0xa653db254b64a78a44a04a44a99ca25225447a5225113db253db2548a44a6ca44a293e52bca349dba2b5414f13eaf78f539ada6a6f20c9a379865a964f28d5d,0xeb670e5b1a82866b30ecea19a39a3b234e1cb2c502b1958cae4ae69e9de77dd3ecf3b252256cc40b4ed39b6bcd3f2f3a74958d3a7a4a594f4f4e8948949d252c,0xe9a3e47fe8cb7e99ab7d1092f7d48e96924654a3adfffe58f3c767c6c63cf4d6d33d933d9d116b238f65ffb39cc473d18473d1847322881fbd35b4d93337751,0xdf414c9ee931bac70a54ad0f4739bc6254f5fb5fc5827ba3eb204f76c1525a8f7e41a043a7cfbf18b66c62c6deccdf1e9ad1f634648cc4748e88e88e36f8e09d,0x39f20170a3e710a0dbf3efc62d9b18931beb9dada88c18e287bc38a46e81bdb03dc384c89ea1fa99acdceff20ea0bb7bdc83aee06c86a9aa042aa205c6d76ea0,0xc813dda6d496a4970a0170a3e710d3f3ecdfce5e65e7f759e8cc199a4e60d1025dae2a8914598dd63852a7736c8d7f81c625435fb5fc5827ba3fb204f76b741,0x9c1b868e951b5954490c6f404c0fc65a6765a640b70d1d2a24806b00d91f77dc0855440976e71c3487ae1d0323758e144d0fbfc0e31097ed5a752c13dda7d,0x10c5f1d7b9c3006bffa83aee06c8fba3f57de2d44456b53d43a648ad743c9287dfe0750deea20f73dc59707db7e798bf2231436a5c32a26f134ccb311edae195,0x144f1b2d56b6e9c704a362a1d2de32d25d9693983a7bdac09e3478d9a5b073599a4be3a2605dea8e48e954f70c76a722adb2b0981ee1c2645151054cd66fc714,0xea3f8b6e70a23110cc45db9e470e924b6caa5c7049b9add0f5595b6b54b496bb4b0635039b86b02d82140b4169b5b073485734979f7311e0b44b989ea22271,0x1d03a2927776c12bee643d4462a4a25247be38636bb738b8638861cd2ab687dfd2ab5c70a312aeafdab5aa7be7a4b8500b851f3a40a5a931fced3ab6315c6c62,0x1fc5827ba40b204f76b7525a8f7e402e147ce219677e316cd8c4c84d1fabe7a0cc492e31beb874925e39ff6e87e9bd379e5a4b80a5a4b5bba0740ab292e14e21,0x16f448e2ec70d7458252a145836efc5c9cae3aa72fca77f171fb0a2fafafacb2991f77dc09e0f0783c51225db9c5e48797488ff1bac70a2687dfd2a70bdc25fb5,0x20c8dd63852ad687dfe0718957d7ed7f1692d769eee02a4b8500b851f3885dfced3ec8624875b18b4c8d38fdc3a28e8a0cc4e239e8e7afbe864325e8bb77fe9,0x21987072d0c8e5a191cb4323969324c8671b8fe7f14992c32593259325933e0404c8405932e24c9619264b1cb499647ddf702155102e36bb742d7c2c18b84645,0x17cdfceecb0ce83219d16190c961d2864321016190c8401d28401d28404ca21926512c992c324cb8932593259321013210065d865d86432192c32586432396bb,0x1da8c72c7013054516638c8fbbee042aa205c6d76e137890c5c23228323758e14c05a1f7f81c6212fdadc2c13dd21deb04f74854f7ddcf74e805c28f9c42b3e7,0x3a78a8fee8fee8fee8fef01bc06f01bc06f028b1c872385333687dfe07c04a9e2872f871f7d90f52ad58e0485a26fcbb2e6d144c37adb451cddb16a4513a31c,0x1191b191b191b191b06161cbe1c93d74d6c4a690b4e408b6f0db52ad588c98e2f75eeda28ec2f5b68a3adb1c2ed1c2b9ab62d48a268a6c8a588c8b31c78a1c,0x1c71d8db1336d29517f1762f04d541914739514cf45134504452c71b1e397c3943c18587340c2b625b061422d0db422d6e18d0db422d0db422d191b191b19218d,0x2f6b3cf3e91d61e0f9accd652d96d9a1b8e485ac86e18d2da05b4036d6806dad06f19358e358e358e3378cde3378cd897f75c6d76e8f7c7bda1786da9547b1c6,0x16b74e6593de81af9f9025e251afd91674a7cb3bf395607d9b39f4cda69b3a471a38d161f51d2888acd87ac459a3a47324c74acbcddd4693a3543a5617662dfb,0xfc6377ac743ba31d1aa0e6dc68e34587d4748e9448e3777bb93d6ad8174e5dbfe97e9a4d96aa20925a4e9d2a8abda4e9524bf92123dcad2de742c6eb8fe4776e,0xbca7cb3bf3b5607d9b3c14cc8d1238d1c689d9a89dda89d8bca345663034ef557d920b64913a5009fc25b592ecc5b50a86431d5acc82f3e9182d9a53a5b4db,0xbbbddbbbe08c15bcefd82bf9d251afd970a2092da4f1d2a8ac5a4f15244739707b958d561636d3c3492d78fe4776e6a34edd93b51dca75adfc812f128f9f6459,0x29cc856afc4c89cc9f0fc3324c8aaafc4c89c0dbf0f3f0abfc3ae7e17b9f8599f874aff0a2aff089667e1e7e1e7e1c6edde36a9aa7dbedf6fb3b179031ad08e3,0xdc47aad1629a5fa03a074d682ceac915f7cf057df85ef85ef85ef85e15f7cf3cf057da0307680f4dd4f87e1d4667c575ef5eed455fe1e7e1479d15e64f3e264,0x6620a8a65b8ae266f68b8a83d5682407aec8282e23d34bea2c785a0e7412e2115cf45447f3264049a9f2a56eb3faaa69f1adbe3cf696cf856e970482a21ae1fb,0x280486a3ca81a50680be0e8fe80d00320a7902c87bec3d043d03f7defbbec822c58bd964d716642d2a6129efa7aaec8762bced97132d306ee2cdd306e855317e,0x4bd178cb87a02df265f71265febeb7cbea2e80c929b564d164139139a0e5649003313eb23e7bed00f0b41407aec828164a0a012b5b7d414b740dd34120a0a0,0x6c7035638071720ea67974384e44e7ce4f67b3bc0662717cb7d907388f6a7783daf84c932dbe3a96ce6e9713833538335d0e2c17c193e582583f8b9395c5afd,0x380de21b0cd626533560ddc441bb886f0301b7883350cd5e2a00cb680f8dc46dace21bc0c0b10915bcbac703aec701cfdb1c0d58e026de22c70056c015b01285,0xe3f6d671ede3630ad2c6958e37e2ec658c9b2c856c67416c71b3ec71936f1f638c94ad8e347b1c67883350cd5e2f8c46c9e2364f11f188c06f01bc06f01b4c56,0x58458079058d9d1857d1857930aedb0aed96d9a2b132b21bc7b78ff8c7969e3f64f1ff18fc66f19bc6b1c6b1c66f19b4c56c66f1ebc2c4cac812b432d12b4f95,0x1066cd8331b1e6b2bf867d358cec3edf6c22f19d1d6d9c7e798d890480cfa6b2ba2f3ed3f13d6582bb75933b06747e114d59d4f592d857930afa19d8118058d9,0x19031d887421e442f0307f10fe10efc19b360c646a43eaa4d291e06321d803f4a46cb899448ad132831b1306efe2c189069103f887421e442f0307f10e843bf,0xd075e7507ea9268ded4869c51214b96f17354fc8d2829c91beeda93f92f378434193caba523c0ce4bb007e94843c1a40cee5620c0d2064816ddcac648831205,0xf53ea7fe77dfa67adf4424bdf523a4748ee77d00bb2cbb521704f414eb40bacf4662e27f4fe5173f679ed11fba2ec369f2789feefb69c82e177c9a172433f,0x3103b34d34d11d3cf83e3a656dd4b4adaf3e0fa962c8a445ad93c11231bcbcfb08f12eb64f0452226c885cdc5c737ead1cf85cde9994ea97d49d48b9b8ba09d,0xd1bca3ca18a3545aa28d18c7ea9f89eb2c6b596391464f59a35acd05d0af2a15f546604a319f908d00f20d08f3a93b4493b6542bb742bc411069a69a3cfa4716,0x225b9116adc8b539bf568e7c45ab7a6653aa5f5275245ab722d64f27fefd4fa9ff9df7e91b7d1092f7d48e91d23b9df5bfffcbc63c61aad50c519801ec6a31c8,0x24209dea7d4ffcee4244250d2125efd72eb8d57ae355ebdf89eb972604578e78e781902583483482f02f725d8f753d4a49df7e9a2c8188497bb60c0c0c920dbf,0x6f82a6543b5ecaa4b2cceb32a8cb33348cb3ca34110c6aa79226804c91340268e737a86492c2bdcf91786c8b6f7106e40e6fd5a39f106f4cca754bea4ea4837,0x6fe55286552cbdee7c8bc3645b7b93204bf1c6d446a6766c98095c5e88adec66e77f9074e5dbdc3649180e4c5589a2055dc0e206a9aad9c5a8468471df8ef82,0x29a88137894cb0aa648940e4c559d07c99303c79e3ce8c7463b3d19bcf9ece68d1238efc715448aa1daf65525963951cf90a789429e4473ad112d8c909335846,0x1119522dbc46547065d70bc08707003d2fd133d1fa8cab79f7bc4de25c3488e68045ee10cabbbd7dd6abffc28841341e80979d7b1bb86e72adb495c9a1b5a236,0x63119774a065d78087808780878087865d8fd40879c1c1c1c253502059d4bc655d2f38655bf4bf4be53570d2870d00805c2fd9ed00c93d1195235bc465bcb3d,0x46553ee7dc655a065da065d])) (by decide +kernel))) (A (f8 n37d8_2 (GX 946 n37m (Y n37a 287 2048 [0x170d3509454934b45491491ea563ce0aeaa47b9bed0a4f4834dffbfc38b6bc3448bb36483d0717a23b7b19bf1c50317c75ffdf8401bf0b2507931562688157703,0x748d38efc1d649f2daa748e912b77469286a51a9631d282de76f516a0d3a34eea03313c32ebda0cbaf61b47cf44d0e120d1eaef31b31a2be6fb565c3d2b4473,0x418c413c1e08b4ffeea6c9e0b44b4591588f754e8bd4fb33116db852aa5ba5b474894da2d945d98bb326fba89e15d20fa6845ac68e3458e5d23a45599674a722,0x25fdd1fabef16a246dd8de470d24637eca87a44bd9549658e5d96a96790a789429fb278a225b1c32b2cb092fee17a86552cbdee7c8bc3645b7b812c17f17668,0xb861cd2537493ac32a5a6e926d6abfb83860758b6f499603d7cc22bc364975b33323521f506054f02458b1e3642f671619141d91b2e265a456899419b38b1766,0xcb4adaf3e0eb25b6648b6445a7eba2feefb812c12c1d02d4e8344625e196c5817505d70d2462d5f39eee3f220eb6e63958d593de81a53f9025e251be1af9c7f,0x14a36f13351ce5c303ac3b7a50b01ebed1e1b68d99a208834d34d31ec8c42a38b4412793b669a69a116b64b2291131cbb27822e4884d90f045a22c1f1d32b6ac,0xecd05a7da84696d53540960960e80e80d146b7505f417d05fce928d7e9f39eee3f2696e61574d1ab4d2fe4097894287a7ce3fb861cd25543254a561952d544cd,0xc40d5354f6c8f6c9ca345b38e8c746a8d514545b343ee31d9a25b318ecc63b3276a340342346c9e28463f54684e5b1a74a72cb13a7914679e896589d08d1245b,0x14e495e6f4e5855736f4d3737bee5e1b738e737e19e8b95213b981f8d515722c994b5c00dc5e892debe6c5ca7f6de86ede6aea612c923740fd54c9a688157703,0x1d937379c8af2cacf93269a2055dc0fccfccdaacf963546603f3d4cd5e31a3797f846c373296d0e0e16b575457bc785e73e7908f22cf2a7993ca6f3e25852d773,0xb5c785876bab2af7c3b5daf89d00fa1d3c1f0e9e27d43eef89f541e9b43e3a25f6590744bcee679cab6cab47003717a25b7af9bf1c511c6096f43940c44dca6,0x1f29ced1f760d4e6b94a8535fcbf93aa7f3cf31b8e329597c73e99d5de78768ed75cbc2bafceb29ff1f11351a1f67e87d5f13bd0ef9ef2ff90f5c9abb87bcd7,0x8f6be790e58f6a5be3dabe73e743cffe3fe4fef8f5a73ff10f5aff0f1eb5f1eb61fc7fc873bc10410e13c6abcf07cd387cd7b47b43bc1d14745f0e7f999fe7f,0x17daefc986ccef9de4fe7439c24ff3f882438989c7b57c7b57fc1ed4e7c7b5083487d0e080e9fe7ff040834101f7f07b57ce7c7b51047cb7c7b57cb1ed5f1ed5f,0x5857798798577fc7fc624ef99df1e158d19e1de7de2d857930ae3c299d810cec2bb08b00f20b08f2219dfd19df4fc7fe1f604bff0677d361333be9be9c3897d3,0x17bc7b4f354be47d792793ff7d413e73e72bf2f3ae5ee5ee4785e75ca7ff48d3f13ffa469e93793d27ff129eb9f8e7c63c63c615fc615c78533b1a33b003d8d4,0x170fddc47aad14121914d434140bb6bea2c78582e4413945248b475a9d5ad48d2ea593250c4aea5aa5b6ba7af22bba966b749fbb4a6962b74f89feebc78a05,0x3457138bdc5f27ce4f789feefb6bc96b71f238b749e4f9f204bc4a37c342ce94f93c9d33870e2f70d53f9254e2791e480f5f69e1b69b331eab45713826d5135,0x3421eae1c382835c387df63e7a2ab9f1ecda3dd27566bf922c6c778411f63fce67bc8e1c16fabbabdabbb723f9419776e4e33719d0e287167a3370e1c387eee2,0x331285515598896c127ae906a41aa29a42292dba21164f2793e883dd213ba37d74812cc7fe91c798ebfe25b0815d106ba2057440ab67fd236c2835c6827a0905,0x1624f8a73a4a335385afcf9356e93b025fb30e2fe40978946f86859794f57bd21ddeff12193d84739706a79203d7da786da6ccd318fa98cc4a7d20d66241ab609,0x36bc7f26add27938290b8bf9025e251afd91674a7ecd934eee48d54e892fe4848f74cd52d44903bed3c36d3666f18d314693b58a1878a1d7bc634f31c8a37986,0x64e8a42e2fe40978946f86be74953cf748777b5a4302edfdc1c2953c901ebed3c36d3666c6d98e877463a3546b1a38d1d23a474a2471bbc524f276a891765a91,0xde251be0ec59cf4551089c94e19b3e59ea97f548b573ef1a5603d7d9ef0db3db3316d85fddf702582583a0740d118978693c9d2170d2462d5f39eee3f26add27,0x133170b223d5511ce62d55916f23d603d7c23c3611b334e379ca2541d46a8cf9c6f399ed8ecf65a27738f08533e05dcf0c5e4b5ce4a1d5b77e9c93de81ab77204,0x37c3901ebe2de1b16d99846e2354d53cdc479dbcecf6de4094611e10a47be3dfce928d7bb70b58928756dcb96882350825fc812f128df01059794f574c2484,0x341741a0b4362a5a3244b44b44ba245c7e4859e11ef8f4cecdad4f7f17e748165ecb72e4ae2d45dbb916e128d7ec8b25a87447b22dd2e3650e2a5fe1bd7b964d,0x1a2312de10a47be3b869231bf1fce7bb8a30eadb971db33559afe40978946f863f9c7f70c39b8e58ccc5cac962a5fd51c2665956f5901ebec6f0db1b666e4d12,0x64f276a90f5e4b5b8943ab6e93c9eddf9c38bf9025e251be1a16748aa210e24e151aa5a54bfaa45ab33526a5481df69e1b69b3372689463f703204b071838c1,0x5ff1fc6fe9fd72fe8fe8d78779f3c3e23fa35df4fc7fe1f4c4bff0d77d37d36bbe8be9b5df93edb5e1c4be9c3b86ee28950751aa34e1bb8761eeb44edc3c214,0x17df3a69ca626948d3a53134a469d28bc9a3cfc72989a44a74e3f3cb33eafe3eafa3eafa3eaefb7dbedf6ae8bef3fb25beaf27d5f47d5f47d5f65f45f07905fd9,0x1e659125922c6a872697e97ecb5286ffeed7d1077c6663bac54d0cc77f849150e597c8bc0f0f7154b136377ac6fb7dbedf78f9f39d39d394797de377ac6ec45e,0x6cc5c121a09bcd0599461f64c68e34595d4748f288c6b048c3d98ca582577855f8222a53a536d36d345f4df96d671b7b337c7a69a68f3e2c5ecaa4b33365aa59,0x147b500fcd823f1517d1d3f048c122cb6a199652b452190cb21efb0f043c2c141229a86827cefd3bd60b504fc141094add3054a704dd30486beefdf77e0a08b,0x16042c23c97e785b0864319c6f5d6577925e573af58d30aedf9f0da6c173bf0d99d833b692dabc986d8576d625f86d32fa8b823244e44e41988f7d87591009bd,0xe9a69a11688a62d1160f8e995b564b4adaf0abe4648ec8b64583ac962fc63cf183399c6f5d633b00bc0bcc6a02f3092c02672d857930ae37a99d811845849611,0x88f12f273f3f3f3f4d34d113875e1539151d1148ef8e50d3baceb975c6aaf0ac916c8baceeb3ae510441a69a68f12eb64d364b2296c9e08b445c9108f0ac40ec,0x2622a36a85ef3a9ca2f3c2afb788a424846e99dd6272e649f2f0ac916c8933bac4e58fd8ec87f274d34d34d08a5b39fb38b1e08a445fbf111e1e76877979f6,0xe9a6c9a79e62fc8fe2291df1ca1a7759d72eb8d55193c2af91923b22d91759dd675cb92f732e5ee5ee48a5b2f6c9cbc2a78229113c44f117ee488f0f12f256b5,0xf29320a9d855c98f1e3c77cf5f6a4fca476090f069033b9588303032924a46ddcac65c9e4e9a69a114b64d6c9a227822911315a45a22e4884785792ecd34d34,0x5d823f8879492202a76a4e419c95af4c4d46f50d5e7539d291da91d8243c1a40cee5632e41b9d816d48f819291b772b19725e6f086a4c811fc43a10bb10bc21,0x7307347307379273e548a021cde55e4bf603e949cc15052665833fd4336ec51f6c47b9839839be04860e6939832054019ffc97b9972f72f7293b1103f833421,0x60dd646a43ea931e69621d023f885e10f2a42d274210a9912793b63e7afb5220daa440f416cb8996641bb132a924a46e641ba5828f377b3d4cc1cc88ccb4950,0x58fc58858db60580583c300b08b0099d806160b1a523092c19c18c861b0ce37aeb3dce925805841554882282d9706eb1305633b067d816d2580587c0c948dcc,0x23fbe0be8f2ff9e78f96fe9fd730fa8745f11fd35df79f05fd46fc7d36df6c4be9b7c3daefc9f6daefb6f830e25f4e1dc587160ce671bd58d679805829363cd,0x83b3e0be92f8282682d96fd8bed978afd8bfc3db7c17c17e4f82f830eb1ebedc397e785b5daefabe9ae5beaf27d5d7b57d5f4faba4be0bc0bc0bc0bc92f82d7,0x17cf5f6a4d29340b65c4cba8376265524948dea0dd6435daed76b82f910f9692fe925f6c9525f45f05aefa4854fb5c18fbf8af96f98bafa1cbc3e23d7c17c17f6,0x1e5ff1ff1f29fd730fa7daef88fe9af0ef3ef27e3ff0f9425f4cae1ed77df7327f6e5b6bbe9be9c3897d387646a43ea931e69608fe21d085e10f20855a0a990ec,0x99ced67b34e60e615c07cbc926dd83a5f067d66664c36c2ba724e499d2f8915e15e35daed72b4f945beaf27d5c46b95a6b94aefc21b4ef2bbef35c1e517c17d1,0xf3a3328bcfb97b136e99d2f893e4b2e5b66519268a674be242312d657919ced633b05b0af2615ce33b0219d85761e6ef31a86760ce0f28b00b08f2237118cfcf,0x139ff88793ed76bbefb993fb72db5df4df4e1ce7d387e4b33257d1eed2f90799333a333a33244fb922fb7df3b3ca278e513c73b3c95b54c6547550ede747c974,0x1665b49063a49b7211b88fabc9aefab9cd72df5793eae73eae73ef66bfa8de1f5577de6b83ca2f82fa3cbf27c47f4feb98739f6bbe23e735e1de7de978fa727d3,0xc7068edca3e7c78fc96664f9297ca3cc99939993999063d2075017817927949e47fe47fe792b6e98da8eea1eaf929dc9cccbc92f4b1c939031d24db93e4b2e5b,0x176ddf466d190085f6010be944a81667d263a4bf668fc92b3cacf8f38f921afa3ba23c23c808080512a02003313f1df8f1c58d8f1d155cf8f7ddfbeefa020372,0x196cb8a2e28968968e394c728ec3b4d0e45c519480488aedea2dd185f6327253d9392824b98ce650f10648c819232939276d8ecf12e5272527252793b61e3a77a,0x157615f5b581922c02c2328c69e33b067f1bb1263c9461b0cec19f5a8ee318931006246d33b06711c2fa458e30197b31ca092e633994d3ab4ea06489e25b32d9,0x47f2224447b012c12c17817bd88ca0c521f29ec8e63ac74415eea78b498115f466cee692cb189aa88e44576f488942faccf8c4989305b1e4986ec166762467d6,0x8ff21fc8822240960960bc0f3272c18a43e516ed31f51e544379104e4b492c47004d94470bef2df922250be8864e5831487ca7b3d9cc67243e51e91cf1cf0ff2,0x9c0c913c4b665b32d92d12d12d12d1f603198e531ca3990b1d11dead34ea45908b77d19b3780488aedea2dd185f443272c18a43e53d88f2dd5e4af257139139,0x14653c93cede77e72f9cd72df93f27fc876eff927cc8d7d12d7f87bcfbb93ef9bbfb377e4fb77dbbeddfeb93fc3e4fca1e4ff5c3916394c72824b98ce65343b4,0x2e251c48497319cca1d23c4192320648ca3893b0f12e51c4a3897f77078bb1bbe8cda32010bec0217d667c6efc9ff2320c56bbf26bc3abbeaed76b83245f05f,0x371b9116394c729ec0796eaf25792b89c89c83244f12d996ccb65f6fb2f944b7de394c728b82992a8f6a26bc882728bcfb76f6010bef2df945ba30beca0c594,0x793022bc73c73c0c812c1a41a417817b92ec7ba9ea524efbfb9206dfdc6c181a571b497c0dbf])) (by decide +kernel)) (f8 n37d8_3 (Y n37h 287 1024 [0x401a6c00fd703f2e0600158c0ca0d32253223546a8fcfa7e63e63e8fa132256eb2775bb145d1aea831ff989385e4d7790abede76172c2c2c2fff0b665e4c372c,0x1a8d7eb83b0eef5d54cfa25e363594ad3a74e9dc9dc9dde5de4000000001ce0663276666346b3373330609da7779de7e5cdde580030bc066e35b4e00c7401e3f7,0x18da3dae8d71ed753a47b96672cce599cb3395ce99dc6c6c6b3dad9cbd46ba6e6b97b2b99cf6ba74e9de7374897753395968a63388e7b4758e9ed88ef20bc6d3a,0x12ee72ee72ee72ee7e1e74ef371add3a61be9edcc8b775b9cacb45ff1c3c3ac7787bfc3cd2f1b1acac39635c6bc7af1b4eaa35fbb721d87db9f5d56e72959ed,0x745bfb09dc61e2769da531c4e9790dd3a76ec9d3bf53d97653fad3a7b394adc6c6c6be1ee1e8dae1e318dc3d1bb73c3db72dae5fb735b73245cbb9cbb9cadee7,0x1f62c3c598c668ef1ae35c6a53a74edd6d72f4a74e9dbb857edd926f1a56d3d9cb67b396cf672d9cb672d9cb67bcdc6b6969db86e186f70f6ec8d769ece565705,0x5d174621dd142108421088c5c8745cdf7d7eb662fefafd6e617ebf4335cd0b0b0b8ba2e21dc80b0a1e675bf5b9a18b1d0c5e0170c5a6c18b8c5c80c59431799d,0x17532e4efbebf5b3b7f7d7eb730bf5fa193ae4e858585faef5fa1dd782c3225dfb99d711c3eb1d0faf01b87d741f5fbeba3425650faf33befac3fae6cd9b35d1,0x34eebe45bbff1efac77df5e077f7d6561cbebf5dff7f7d75efafdf72ec6fa565f7d61fd7e6f93b5e6f7532ea65ded321dd4cbb1275d8f37bb14ec72d7f699707,0x1f7d7e8c7a4ed0c7bd5cfefb977dcbbeb7977df72e87f72edd7c9dbaf18f7adfb75f575fcadfdcbbe87f72e8c7a4eb93b4eedbfb79bf5fae9d3f72efafd0fe86f,0xb7c457b7dcbdfddb7a1fddb5e6fd6eccd7366b70dc3f76debf43fa1bdc36fa46bbc16fefae30f3d7eb4fb1cf7d7815fdf5bb7bebf7ddb27f4acbefaecfadc9d,0x3554e6e74e9d374d9dc9dc8eb1da3b97545eb83b0eef5d51596a35d6aa754fd9beb497f5fafdb3366d9f7d6fddb7bb6f76defbb60feedbd6fd6f945bcd6fa6d9,0xd5388e2ef8758ed4477545eb83b0eef5d51596a3586d53aa6772544e8d9c7724ab88ee6368d8ee4aa89f0bb9d2c5dc6d54cee5d15326e6fb5d3a3b974e8a986f,0x18e1ca5833b82f6acbb2fb7d69e8acb49d8b5d9a4bca89d1b3925e54e2497c6d1b24bcaa89f1bb9d2cddc6d54d25ee8a993737dae9d24bdd3a2a77aaa9cdce9d3,0x174dc11c91c93ed6df69c9c9c9c953ed270db83951ae727272725544f95df6bed96af79ddda9ba6ecce59cb704ecc37bb38aa6fb5d3a6ff5fd8a718794fd86939,0x166c6bd9b55745735ea3de5eb9afc4af55cc5df3bb3666d2edcd7a697717a8d7d56d07aaa66d57aaf55e35ee28d7d06d5eaaa66d57aaf55ead5aa8e4e5a5bb8a2,0x21fd99cb1befa5f4acf5fdf4bed33e969999ca599cb33fbe94becce7b63634f6bb4a5eed966f4cfbed333394b33fb33bc37f6bdf667f4de9afa02f46bcd7aa17,0x87896afb6f7ddb59ca5b3fb6778efeb8f7db39ed8d8d3dbed33ed33ed33ed32599cb3396672cce5a67d99fd29623fbecce3befb33e617f7d99ebdf66729699,0x12edbddb7bb6f76deed8b672d9cb67b396cf672d9cb672edbdb3fa52fbecb3c2fb674fb2cf3df6cf98dfdf6ceedefb672976d67db3de97f4be97d4a74e90f052f,0x1fed64d75935d5db5e92fec49ec7f291793fbfb14b987630fa5f5d4c5ef625e9ec7f267793fbf9c3b3896eee35d655b98716ee0c7a6f5a6bfa5f4bea53a74fbb6,0x35bfa7f7f4ff13fbfbfa06c]) (by decide +kernel))))
  have e8 : 208 = n37d8.length:=by decide +kernel
  have f9:=S n37cfg (nx:=n37x8) q8 e8 rfl
  have q9 : L n37T 9 n37d9:=(f9 n37d9 (Y n37h 287 1024 [0x17d6f8f8f8f8ef95c3435f4ba47786786749ef8f8f8f8f7836f24d7bd0cf0ce92def2457bc925f1eb71eb51fbd6d6d6d6d6c33c33d6d6d6d6d6d6bdf7adadadad,0x11d83b0760ea67795a3b31ef4a22ee03606b84aef2a0bea1e07d529bca52e6120bc71ee6128bcc7c7c79a6f5a9ade0795a1eb656cc7c7c7c7c7c7c7c78670d867,0x10f2b431e4c7d64d754bafaa737c7931d32b984eae6131beba98c7c7c7bd31f1dc25b7709c5d34bb8d754dee9b5cc26174bee9dddc1898f31e41d4b2f2b4760ec,0x1842fe7ca83704a431e63c51af8f5b20ea7d795a3b0760ec083a03b075e568ecc7516f28aba4340352fc5c1d1ba438074a7970c7c706eae9bc1792945c2b6070,0xc5c5ba121bc5c8ba13cbc5b9bd9bd1bd6529bc6b60788795b1c74c852f1294f6f263a7ca817f308df1f1d2a2de63824120904863a628978983ee9fdd43ba857,0xc6cc509ede4c7b2830830a55e28f5e88d992cc337526ea65d4bbc6cd9898420c4c798f27aa45e56fb233d8fb3d9ec31795becc70f289bd90d886d97e6f1c7c7,0x21c3d6d6870f5a56eab9e2e7d6b4ad35695a6ad2b43d695a1eb4c795b2b663c0e1c3d6d43c0fad6947dcd5a393735697aab4bd55a56d69664b38f8f643cc78d9,0x552bff23f7acf75d5bbff56d6d6d65ceb9eb2af7acac5eb5e53af59ebbdeadfd27f6b26bad6b5bfa43069a8d58da9bfa4feaaaaad75ac6bd46fe95b2b67f4ad,0xccf7ac1b41df15a1c36ab3e3fa03b86ff7f29175cffcb9c3573ab37fe4faeae5ff951b8686aad7542eb9d73aab7fe4b2f7bfaf06de552f7973ae754ef794fbde,0xd2bf71686d26cec2da0da0daac67a05f58cf58cf541b49b55638b435f0eadddb1df17af550179fee1a1a1df1ebc38682f0d7c4ed70d0d7c39570d0d7c36570da,0x7c8684e770d06daf5782f50685630700e6ac02d76a168b549b82f1682faa0d16a7f758ae2d0daa0d57ae0bc17ac3716a5b7a16be1f0f8bd41b540be960bd2bb7,0x2009e04f0278368343c87904e6293d555579f2b2dc164bd0270d326d1a6a0d306d1a34de4c06305069936a363a70d075ae9f1c03436a8ebd1b70df21c3d7870d,0x436837da8fbec7d47b5e86d26ded63cd0d8baf79b8f10e1c3faf0d8cf17406c5cbba0362dadeaf46f506c6b7a1e21fdad14e6293a731e53f90daf2b35c353827,0x3f0e8adf0e1ff7aab7ef556fd6d693604bbb06d4d9b19b1f5e1c3870e1b14281744d406d2169b86c5088cd4baf536aaaa3ebc3875a2f1a42167bfa1b49b7b37d,0x12d6fa644a6446a8d51f9f4fcdf37d1f42644d555235d506ffcd2b656c85ad2b4b0b0b2b43943feb42d695a598f8f5b2b7eef5eb6b4c7f86d56f86d56fd6407,0x25417ff29621bde60ae5bd8f8ebddd2905feefddd8baff74e3fe75baf570df86af975d2ffa4ae80ff0e85caffbd7bed1dd77baed79a2f5975b943feb43b037,0x57eba5284674233a119d1f4fd3f592ff5e6ff47d094c2e97dd80bde4de576f7978ba119d19d07f07f07f17bebbdd76b9522bded612e54954fbde60ee5bc5467,0x1a2f63ee549550bd697ae5ad1f4b12ffe52c417acc75cb5b1d290dfeecdd38ff9defe437e1be642bffd7b1778870ff69efe6f7ef795caffac50ff0e5adf4c057,0x86f35681c3878aaf5b5a2601bcbb74a54abc7d7cd8faff31f32cde3f4fd3ff3ff21fd7a03fd8bbc5298dd8dba62ebabd7632ec55e3ebfcf9626f1f3fff92a477,0x3ac9aeb5ad6ddcc860d351ab1b536ee64ddcd55556bad635ea34ad95b207ad2b43cd66b0d0d0387ad2b4387c795b2b663c0daad036ab4ada8781f5ad0379ab4,0x102827913d555579f3580a5095b2b642d695a595a585ad0385695a1ca5ad2b4b31e56856cc700d2d600d2d60ac50e01cb5803870bc5ac178b582b6b4ddcc9bb9,0x2695b03c9ed681fd81e21e070fe87f67b5a7b5a07f663cad88798f10e1eb44387ad10e1e21d15a21d15a21c3d68870f5a21c3c4f2274f227f35e6b1420140a05,0x14e925ccf1de34d1aa95ccf15e34d1a6f26031823626b99e1bc698384837902f58d5af05c39ab04d926cd8c8eb1d62890c8320d142233649b55551d7589908,0xf90f209cc184f795fbde67ef1cdef79f2cf5d9dbde05deebb5da4bdebd8e9d28b83b574f8e12b5e55b86806b437672e1305fc8700fe59ab85ebc0bedd77baed7,0xc43870fea4b793af3dfd9beaa77acf35fdad1f7d8fa8f6b7b14deb3cb7f6b078c7978eef5bdad792e1fdad14e60c274e63ca7f2b3dfcb4174e09c249b834570,0x18a3d7a233537ba6d76baf7a6de582f79abbde8870e1fd7878daf790867aecedf1e6a5378bb779b8f18faf1edc3621ad65daabc7d7de8c7f742e578b9b743357,0x9ca4d7a7aaf1b1cd2a97aae6f551b57eda8daa36aa892f4f4dea83d329764ef5aab5e8b87aad53609bb5b79b3633621d68bc7d7878a141ba26a165ba270bb137,0xb157fdbfb5b1b9ca717a39bd41b4da5c36f557eda6aef4bc5e99fbe39ca5774aaeee5eb1ce6f5ea65af41ff687a6aaed4dd95bd2e975ceee75e99cbb3770d0da,0xb11761ef79c0bb3570f527b99edbfa6f555b9abcbfa68fbec411e8070ade87f6b07b12dccf65fd31cc117a393952effb4e7f6d54f773950aed9dce648bd54df7,0x1a4e60c274f19b1f31f3140201008062ef10e01fd7a31d3a7970776e9f1c258bcaf70d00da42f355c3d7b1778870e09cc184f18dd61bb8376c6f1f3e6208405e0,0x357be1d01fee65d1f4fd3fafce57fa3e8bcbedfe94eeee2f526aaa91c57d22f5eabd57bed25ef5e2dea0de5496f506f2d168a80e5adf0ffac52ffe52deabc5,0x1bd546e6af55eabd9ebd41bdc6783d29d7bd5aab6f07aad557a836ab3afa37359d7d675f557aaf55260abd2528e2bd1c57a2918ff51ee9bdfc74def86d5efd0f7,0xb8bd58f9ecf3b567af06d6794cb9b9cf073737a83d39f7bc6e6a8373ca1ddd4be7991bdebd57a9c3bde0daa0d632e6e4dcb837cf38acf5ebd57aaf536970d,0x38f275ea8c31b7d75318f8f8f8f8f7a63e3e3d5555ead756baf7a980bdebd4603c7bef7ab656d68795b263cc79076f4ad1d83b0760ec1d83b7a568ecc7cf29b7,0x509fff4e1e56fc3feb64c798f2155cbcad2c2c2c2fff0b165e56965ec781b57a5e9465eb1e4c70fade81e3a57d75935d6b59f6ec95cc5e97a38d7318ea25e4c7,0x1ad516f8f0353be17f86fe8bba74c890e8486ff0ff74ee84c88d51aa31f1ff8ff516f31f1d3f4ff4ff47d1793a417fdefb7774e9913195d62bba976cee8d75,0x14d83d6d788f5b5b11e53ba6c9b565763ae1c3bd9788f5b5b5a1e238758ef5b5a1eb43870e1c3d687ad88f5b5b11ef26d79e9bde0e1de5bde60af79e1bd6c557,0x87adef5a1c3d6e3a8d7c7c7c7c7952e9b26d59dd8fb870ef6de3abd687ad0f5b8f8f8f8e1bd360def55c37870ef3dc37b0970def1de23d6d6c4788f5a1e2387,0x6b71f1d6abd687ad0f5b8f8f8f8e1c3870f8f8f8f8e1d36]) (by decide +kernel))
  have e9 : 25 = n37d9.length:=by decide +kernel
  have f10:=S n37cfg (nx:=n37x9) q9 e9 rfl
  have q10 : L n37T 10 n37d10:=(f10 n37d10 (U 512 56 [0x11d201f219a83e8526a5d1e542311cc41f209a03e7d2599cc2802311cbe7f29994b81f1f0acdc2a0f0ac92474f0ad102a2311cb42b280acb02b3d9e4d82b2b,0x1f39a683c1f221183c4727]) (by decide +kernel))
  exact AE n37B q10 (by decide +kernel)

def raw : Nat:=18226335904300016160
def wit : Circuit:=⟨[⟨.or,[4,1]⟩,⟨.and,[2,3]⟩,⟨.and,[4,1]⟩,⟨.not,[7]⟩,⟨.and,[5,2]⟩,⟨.and,[9,8]⟩,⟨.or,[5,0]⟩,⟨.not,[6]⟩,⟨.and,[13,12]⟩,⟨.or,[11,10]⟩,⟨.or,[15,14]⟩,⟨.or,[3,2]⟩,⟨.and,[17,16]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,CE legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact BE (T:=raw) (Tp:=n37T) (V:=13) (p0:=5) (p1:=7) (p2:=23) (p3:=31)
    (by decide +kernel) (by decide +kernel) n37B n37L h hlt
end PEqualNP.Outside.V_meta_129709__k13

theorem PEqualNP.Outside.V_meta_129709__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226335904300016160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226335904300016160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129709__k13.upper, PEqualNP.Outside.V_meta_129709__k13.lower⟩
