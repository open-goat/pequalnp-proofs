import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130318__k13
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
theorem CU {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d:=by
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
private lemma CY {u target k S} (h : Live u target k S) : S.card ≤ k + 1:=by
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
theorem Ca (a : Sig) : nrm false a = a:=rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false:=by
  cases h : bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a:=by
  cases h : bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem CM {a : Sig} (h : proper (neg a)) : proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem CN {u} {a : Sig} (h : proper (nrm u a)) : proper a:=by
  unfold nrm at h
  split at h
  · exact CM h
  · exact h
def prime (d : Bool) (a b : Sig):=if d then a ||| b else a &&& b
theorem Ai (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem Cb (d : Bool) (a b : Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,Ai,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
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
private lemma Ar {w : List Sig} {a : Sig} (h : AK w a) :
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
  rcases Ar ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases Ar hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem Bv {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)):=by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold Repr
    simp only [Ca] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=Cb d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨BL a,BL b⟩)
theorem Ae {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=CN hp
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
          exact Bv d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact Ae (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l=>exact repr_neg (get_rep w i)
private lemma Bw {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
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
    obtain ⟨l,T,hl,hu,hT⟩:=Bw ht rep' hs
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
theorem An {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem Bt {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem AZ {R} {a : Wire R} (h : Constant a) : Constant (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a:=by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a:=by
  have : Constant (inv a) ↔ Constant a:=⟨fun h=>inv_inv' a ▸ AZ h,AZ⟩
  by_cases h : Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x=>h (this.mp x),ite_false]
theorem AT {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : AC u bank a) : AC u bank (inv a):=by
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
theorem AM {R u} {bank v} (w : Wire R) (h : AC u bank v) : AC u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem CH {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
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
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>AM _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem BZ {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : AC u bank a) (hb : AC u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ AC u bank x ∧ AC u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases AI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,AT hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,AT hu ha,hb,cost_inv a,rfl⟩
theorem CA {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : AC u bank a) (hb : AC u bank b) :
    ∃ q next,Reach u roots q next ∧ AC u next (comb d a b) ∧
      (∀ v,AC u bank v → AC u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=BZ hd ha hb
  rw [e,← cx,← cy]
  exact CH roots op hp hx hy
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
    obtain ⟨r,T,hT,hz,inc,le⟩:=CA roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=Bt a (kept kb b rest) ka
    have hlen' := Bt b rest kb
    rw [An] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [An,An]
    omega
def observe (a : Sig) : Wire Row:=fun r=>bit r a
def table (f : Wire Row) : Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem AU (f : Wire Row) (r : Row) : bit r (table f) = f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem Af (v : Sig) : table (observe v) = v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact AU (observe v) ⟨j,hj⟩
theorem Bf (f : Wire Row) : observe (table f) = f:=by funext r; exact AU f r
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
theorem Cd (f : Wire Row) : table (inv f) = neg (table f):=by
  rw [← Af (neg (table f)),obs_neg,Bf]
theorem CE (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [AU,Ai,AU,AU]; cases d <;> rfl
theorem Ac {u} {bank : List (Wire Row)} {a} (h : AC u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply Ae
    cases b
    · exact Or.inl (bit_ext fun i=>(AU _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(AU _ i).trans (bit_one i).symm)
  · have:=Cd a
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
    rw [List.map_cons,List.map_cons,CE] at sub
    have rep:=Bv d (Ac ha) (Ac hb)
    obtain ⟨k',S',hk,run',sub'⟩:=Bw (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def AN (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all AN = true) : w.map (nrm u) = w:=by
  have e : w.map (nrm u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw:=List.all_eq_true.mp h a ha; simp only [AN,Bool.not_eq_true'] at hw; exact hw)
  rw [e,List.map_id]
theorem CO {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : AN T = true) (nR : roots.all AN = true)
    (h : Reach u (roots.map observe) p bank) (hit : AC u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots:=by
  have hm:=Ac hit
  rw [Af] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [AN,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=BV h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots:=by simp only [List.map_map,Function.comp_def,Af,List.map_id']
  rw [e,nrm_map nR] at hs
  exact hs
theorem AV {u T k S} (h : Live u T k S) {r s : Row}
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
  obtain ⟨v,hv,hd⟩:=AV h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem Ao {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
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
theorem Ax {u roots T L} (hp : proper T) (nT : AN T = true) (nR : roots.all AN = true)
    (essential : ∀ a ∈ roots,BP T roots a)
    (noRun : AG u T L roots.toFinset) : Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=CO hp nT nR h ha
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
theorem Ak (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p:=by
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
  T < 2 ^ 64 ∧ AN (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all AN = true ∧
  (∀ a ∈ rootsW R,BP (W T) (rootsW R) a) ∧ proper (W T)
theorem Ah {T R E} (h : baseOK T R E = true) : BaseP T R:=by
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
  · have : bit 0 (W T) = false:=(bit_W 0 T).trans h0; simp only [AN,this,Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false:=(bit_W 0 _).trans (by have hp:=pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [AN,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh,bit_zero,bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh,bit_one,bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : AG u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1):=by
  have b:=Ah hB
  exact Ax b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem Br {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem CT {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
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
      rw [show rest = (ws.erase a).erase b by rfl,Br (hn.erase _) b,Br hn a]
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
    have sc:=CY tail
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
theorem CJ (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem CK {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem CX {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length:=by
    rw [Bb,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,CJ]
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
theorem CR {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd : l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws,AG u (W T) k (s.map W).toFinset
theorem CG (u T k) : LevelN u T k []:=fun _ h=>by cases h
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
theorem AF {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def AE {R S : Type} (rows : S → R) (a : Wire R) : Wire S:=fun r=>a (rows r)
theorem Bg {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (AE rows) = kept k (AE rows a) (ws.map (AE rows)):=by cases k <;> rfl
theorem As {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    AE rows (comb d a b) = comb d (AE rows a) (AE rows b):=by unfold comb; split_ifs <;> rfl
theorem Bo {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (AE rows goal) s (ws.map (AE rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,Bg,As] at ih ⊢; exact Run.two op hd ka kb ih
theorem BH {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (AE rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (AE rows)))
    (hl : ∀ q bs,Reach u roots q bs → AC u bs (AE rows goal) → L ≤ q) :
    L + mass (ws.map (AE rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=BI nc (Bo rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def Ag (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,AC u (roots.map observe) (AE f (observe a))) ∧
    ¬Constant (AE f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → AC u bank (AE f (observe (W T))) → s.2.1 ≤ p) ∧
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
abbrev RF (f : Row → Row) (v : Nat) : Wire Row:=AE f (observe (W v))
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
    have e' := AT hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : AC u bank (RF f a)) (hb : AC u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ AC u next (RF f (nb o a b)) ∧ ∀ v,AC u bank v → AC u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,As]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=BZ (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>AM _ (hP v hv),?_,fun v hv=>AM _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : AC u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem CZ {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next,Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs):=by
  induction cs generalizing bank p P with
  | nil=>exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho : opOK u c.1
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
      have out:=AT hn.1 got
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
  | cons v l ih=>rw [List.map_cons,An]; exact Nat.add_le_add (cn_ok dom v) ih
theorem Bs {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l):=by
  cases ka
  · simp only [keepC,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (AE f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (AE f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → AC u bank (AE f (observe (W T))) → c.2.1 ≤ p
theorem CS {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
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
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (AE f)):=by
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
    rw [kid_map,An] at bound
    have m1:=Bs dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=Bs dom kb b (rest.map (RF f))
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
    exact AT hn.1 (hP x hx)
  · exact hP x hx
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,Ag u R T s)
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
  obtain ⟨bank,b1,b2⟩:=CZ q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using Bl dom b2,lo⟩
def rename (f : Row → Row) (a : Sig):=table fun r=>bit (f r) a
theorem AP (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a:=AU _ _
theorem CP (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [AP,bit_bin]
theorem CQ (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [AP,AP,hr] at he
  exact he
theorem BB (f : Row → Row) : rename f zero = zero ∧ rename f one = one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (AP f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (AP f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem CB {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=CQ f onto
  obtain ⟨fz,fo⟩:=BB f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,CP] at fresh ih ⊢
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
def Bz (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem BD : ∀ (i : Fin 5) (r : Row),Bz i.val r ∧ sig i.val (sig i.val r) = r:=by
  unfold Bz; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v):=by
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
theorem Bu : ∀ (l : List Nat) (_hl : ∀ i ∈ l,i < 5) {a b : Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi : i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b):=Bu l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [AP,AP,(BD ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem CL {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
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
      have r2:=CB run (sig i) onto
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
theorem Al (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y:=by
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
  have hadd:=Al (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem Aj {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem AX (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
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
  rw [AX,Nat.testBit_two_pow_sub_one]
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
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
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
      have hge : i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j:=by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem Ap (w : Nat) : ∀ Q : List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=Ap w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,Ak]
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
  · obtain ⟨v,hv,hvp,hvq⟩:=Ao run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=AV run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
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
theorem Aq {tree : Index α} {i : Nat} {x : α} (h : get16 tree i = some x) :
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
def Am (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : Index CutV) (kwms : Index KwM) (perms : List (List Nat)) (nx : Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs' => Am u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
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
theorem CI {u R T t k next o rest a b ja jb i} {ct : Index CutV} {nx : Index (List Nat)} (ht : TabsP u R T t)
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
        apply CL l hsym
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
              exact hd.1 ⟨y,hy,Bu l hlt5 he⟩
          exact hgen _ (CX nk)
        have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le hsub hcard]
        exact hn s (hnx ▸ Aq hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg : get16 ct i with
    | none=>rw [hg] at hi; exact Bool.noConfusion hi
    | some q=>rw [hg] at hi; exact CS (ht.1 q (hct ▸ Aq hg)) ho4 nk hi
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
  have hvw : vw < 2 ^ (M * N):=Ay N M (packVraw w (Q.map (Nat.pow 2))) (Ap w Q)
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
    rw [Az N M (packVraw w (Q.map (Nat.pow 2))) (Ap w Q) i j hi hj,BM w Q j hj]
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
theorem By (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_=>Bc u P Q
  | x :: xs,hxs=>by
    have ih:=By u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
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
theorem AO (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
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
      · exact CI ht hct hnx hn ho4 nk sub hi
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
    rcases CK hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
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
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (AJ hkR hkz) (AO (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) hkb; rwa [List.append_assoc] at h) (AO (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) hka; rwa [List.append_assoc] at h) (AO (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) (AJ hka hkb); rwa [List.append_assoc] at h) (AO (prefWs ++ bsWs) a b z true true) h1
theorem CC {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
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
            have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@Aj ua ub _ ha.1) (@Aj va vb _ ha.2.1) (fun i j hi hj=>by
              rw [AX,AX,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=AQ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@Aj ub ua _ hb.1) (@Aj vb va _ hb.2.1) (fun i j hi hj=>by
              rw [AX,AX,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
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
      have hsuf:=By u P Q tl htl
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
  have b:=Ah hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=CR ha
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
    apply CT ndW hTm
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
      exact CC ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
      have hfl:=CU hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem Aw {u R T E t k next} {ct : Index CutV} {nx : Index (List Nat)} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn : ∀ sx ∈ next,AG u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    Am u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold Am at hl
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
    (h : Am u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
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
theorem Bx (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩=>exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩=>exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩=>exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩=>exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩=>exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem Cc (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he : sample r = fun i : Fin 6=>r.val.testBit i.val:=funext (Bx r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,Cc]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates AH).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false:=by
  rw [← b_read,Bm _ _ _ (fun g hg=>(h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem Bq (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [Bx]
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
theorem CD (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i; rw [Bq]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem CF {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates AH).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x:=by
  have heq' : (execute C.gates AH).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← CD x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates,isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k AH.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b:=Ah hB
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
  have nd : AH.Nodup:=(Ah hB).2.2.1
  have steps:=list_run run AH nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=BI (Aa (Ah hB).2.2.2.2.2) steps (AH.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem CV (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem AY (gs : List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact CV g (hgs g (List.mem_cons_self ..)) a b hle hj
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
        AY C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (At p0 p1 h01) C.output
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
        AY pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (At p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        AY pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (At p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        AY pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (At p2 p3 h23)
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
          apply AY post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true:=Ad g hgop hpre01 hv1
        have hstep01:=Be l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply AY post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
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
def CW (base width : Nat) (words : List Nat) : List Nat :=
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
    (h : BK R T R' G d vs m fl = true) : Ag true R T (d,k,vs,fl):=by
  have bp:=Ah b
  simp only [BK,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,tbF_eq] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f : Row → Row:=fun r=>⟨mapRow m r,Nat.mod_lt _ (by decide)⟩
  have hd (r : Row) : bit (f r) (W d) = true:=(bit_W _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ rootsW R,AC true ((rootsW R').map observe) (AE f (observe a)):=by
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
      have e : AE f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ tbF c 0)
        rw [bit_W,bit_W]
        exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_false,j,tbF_eq])
      rw [e]
      cases hp : tbF c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact AT rfl av
  have e : AE f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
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
theorem Bn {R T d k vs fl} (h : Ag true R T (d,k,vs,fl)) :
    LowN true R T k:=by
  obtain ⟨⟨f,roots,_,hs,_,hlo⟩,_⟩:=h
  intro p bank hp ha
  have liftAvailable {src dst} (h : ∀ a ∈ src,AC true dst (AE f a)) {a}
      (ha : AC true src a) : AC true dst (AE f a):=by
    rcases ha with h1 | ⟨b,rfl⟩ | ⟨_,h1⟩
    · exact h a h1
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · have hi:=AT rfl (h (inv a) h1)
      change AC true dst (inv (inv (AE f a))) at hi
      rwa [inv_inv'] at hi
  have liftReach : ∀ q ws,Reach true ((rootsW R).map observe) q ws →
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
      · have eq : AE f (combine op a b) = combine op (AE f a) (AE f b):=by
          cases op <;> rfl
        rw [eq]
        exact Or.inl (List.mem_cons_self ..)
      · exact AM _ (hv a ha)
  obtain ⟨dst,hr,hv⟩:=liftReach p bank hp
  exact hlo p dst hr (liftAvailable hv ha)

def U (b n : Nat) (ws : List Nat) : List Nat:=CW b n ws
def WX (len b n : Nat) (ws : List Nat) : Index Nat :=
  toC16 ((U b n ws).take len)
def PX (radix len b n : Nat) (ws : List Nat) : Index (Nat × Nat) :=
  toC16 (((U b n ws).take len).map fun w=>(Nat.div w radix,Nat.mod w radix))
def AW (w : Nat) : Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def C (stride len b n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) :=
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
def JC (base : Nat) : Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let rest:=Nat.div w base
    let gates:=(hintWord 256 count rest).map AW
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
abbrev Z:=CG true
theorem A {T k d e} (hd : L T k d) (he : L T k e) : L T k (d ++ e):=BX hd he
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx : Index (List Nat)}
    (hc : DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp : L T k prev) (hn : nl = prev.length) (hx : Index.flatten nx = prev)
    (d : List (List Nat)) (hs : List Nat)
    (h : Am true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx d hs = true) :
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
abbrev AA R T (ss : List SliceD) := ∀ s ∈ ss,Ag true R T s
theorem zNil {R T} : AA R T []:=fun _ h=>by cases h
theorem zCons {R T s ss} (h : Ag true R T s) (hs : AA R T ss) :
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
def Wd : Index Nat:=WX 415 18446744073709551616 32 [0xcc000000ff000000cc000000cc000000c0c0f0f0f0f00000c0c0cccccccc0000c0c00000ffc00000c0c00000f0f00000c0c00000c0c00000c0000000ff000000aaaa0000aaaa0000aa000000aa0000008a0a00008a0a000088000000aa0000003f000000ff0000003f0000003f0000000f00cccccfcc00000f000000ff0000000f000000cfcc00000f0000000f0000000c0ccccccccc00000a0a0000aaaa00000a0a00000a0a000000f00000f0f0000000aa0000aaaa00000000fffff0f000000000ffffcccc00000000ffff000000000000ff00ff0000000000fcfcfcfc00000000f0f0f0f000000000cccccccc00000000aaaaaaaa000000000000cccc,0xcccccc00cccccc00cc00cccccccccc00cc00cc00cccccc00cc00cc00cc00cc00c0c0c000c0c0c000aa88aa00aa88aa00aa0aaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa000c0c0ccccccccc0000ffff0000cccc0000ffff000000000000fff00000fff00000ff000000ff000000ff000000cc000000ff00000033000000fcfc0000fcfc0000f0f0f0f0f0f00000f0f03030f0f00000f0f00000f0f00000f0000000f0000000eeee0000eeee0000cfcc0000cfcc0000cf0000000f000000ccccff00ffcc0000cccccccccccc0000cccc0000ffcc0000cccc0000cccc0000cccc000000000000cc00ff00ff000000cc003300ff000000cc0033003300,0xf000f00cc00cc000f000f003f003f000f000f000f00ff000f000f000f000f000f000f000c000c000ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0a2a0a2a0a2a0a2a0a0a0a0a0a0a0a0a0a0a08000a0a0a000a008a000a008a000a000a00aa00aa000a000a000a000a0000ffffff00cccccc00ff00ffcccccccc00ff00f0fffff0f000ff00f033ff30f000ff00f000ff00f000ff00ccffffcccc00fc00fcfcfcfcfc00fc00fc00fc00fc00fa00fa00fa00fa00f0f0f000f0f0f000f0c0f000f0f0f000f0c0f000f0c0f000f000f0f0f0f0f000f000f030f030f000f000f000f0f0f000f000f000f000f000ec00ec00ec00ec,0x30303030f0f0f0f0303030303030303030003000300030002a2a2a2a2a2a2a2a22f222f222f222f222a222a222a222a222222222aaaaaaaa22222222222222220fff0fffcccccccc0fff0fff0ccc0ccc0f0fffff0c0ccccc0f0ff0f00f0ff0f00f0fcfcf0c0ccccc0f0fc0c00f0fc0c00f0f0f0fcccccccc0f0f0f0f0c0c0c0c0f0f0c0cffffcccc0f0f0c0c0f0f0c0c0f0f0000ffff00000f0f0000cfcfcccc0f0f00000f0f0c0c0f0f00000f0f00000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff000f00ff000f00ff000f00cf000f00cfcc0f00cfcc0f00cf000f00ff000f00cf000f00cf000f00cf000f000f000f000f00ff00ff000f000f00cfcccfcc,0x8888888888888888888888880000000088888080aaaaa0a0880088008800880080aa80aa80aa80aa5f4c5f4c5f4c5f4c55550000555500005550555055505550550055005500550050505050505050504c4c4c4c4c4c4c4c44444444444444443f3f3f3fcccccccc3f3f3f3f0c0c0c0c3f3f3f3f000000003f3f3030fffff0f03f003f00ff00ff003f003f00cc00cc003f003f003f003f0033ff33ffcccccccc33ff30f0fffff0f033ff30f033ff30f033333030fffff0f03333303033333030333033303330333033303030fff0f0f0332233223322332233003300ff00ff003300330033003300323232323232323230f030f0f0f0f0f030f030f030f030f0,0xc000c000c000c000c000c00033003300bbbbb0b0bbbbb0b0bbb0bbb0bbb0bbb0b0b0b0b0b0b0b0b0afaaafaaafaaafaaaf00af00af00af00aafaaafaaafaaafaaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaa0a088888080aaaa8a0aaaaa8a0aaaaa8800aaaaaa00aaaa8800aaaa8800aaaa80aaaaaa80aaaaaa8080aaaa8080aaaa0a00aaaaaa00aaaa00a0aaaaa0a0aaaa0000aaaa2222aaaa0000aaaa0000aa88aa88aa88aa88aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00aa00aa00aa00aa008000aa008000aa000000aa00aa00a8a8a8a8a8a8a8a8a0f0a0f0a0f0a0f0a0aaa0aaa0aaa0aaa0aa00aaa0aaa0aaa0a0a0a0a0a0a0a08a8a8a8a8a8a8a8a,0xcccccccc00000000ccccc0c0fffff0f0ccccc0c0ccccc0c0ccccc0c000000000ccccc000fffff000cccc0c0ccccc0c0ccccc0000cccccccccccc0000cccc0000ccc0c0c0ccc0c0c0ccc0c0c000000000cc44cc44cc44cc44cc0ccc0ccc0ccc0ccc0ccc0c0c0c0c0ccc00cf0000000f00cc00cc00ff00ff00cc00cc00cc00cc00cc00cc00cc000000cc00cc0000000000cc00c000fffff0f0cc00c000ff00f000c0f0c0f0c0f0c0f0c0f0c0f000f000f0c0ccc0ccc0ccc0ccc0c0c0c0ffc0ffc0c0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c000000000c000c000ff00ff00c000c000f300f300c000c000f0f0f0f0c000c000ccccccccc000c000c000ff00,0xf000f000c000c000f000c000f000c000eeeeeeeeeeeeeeeeeeeee0e0eeeee0e0eee0eee0eee0eee0ee0eee0eee0eee0eecfcecfcecfcecfcececececececececeaeaeaeaeaeaeaeae0eee0eee0eee0eedd00dd00dd00dd00cfcfcccccfcfcccccfcfc0c00f0f0000cfcccfcccfcccfcccf0fcf0fcf0f0000cf0fcf0f00000000cf00cf00cf00cf00cf00cf000f000f00cf0000000f000000cececececececececcffc0f0ccffc0f0ccfcccfcccfcccfccceecceecceecceeccccffffccccccccccccccccfffffcfcccccccccffffccccccccccccffccffcccccccccccccccccccccccccccccc0000cccccccc00cc00cccccccccc0000cccccccccccc00000c0c,0xf3f0f3f0f3f0f3f0f2f2f2f2f2f2f2f2f0fff0ffc0ccc0ccf0ffc0ccf0ffc0ccf0f0fffff0f0fcfcf0f0ffffc0c0ccccf0f0fff0f0f0fff0f0f0fcfcf0f0fcfcf0f0f0f0fffff0f0f0f0f0f0fff0fff0f0f0f0f0fcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0c0c00000f0f0f0f030303030f0f0f0f000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f00000f0f0c000f0f0c000f0f0a000f0f0a000f0f03030f0f0f0f0f0f03030f0f03030f0f000f0f0f0f0f0f0f00000fcfcccccf0f00000f0f0f0f0f0f00000f0f0c0c0f0f00000f0f03030f0f00000f0f00000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f000f000f300f300f000f000f000f000,0xff00f000cc00c000ff00cc00ff00cc00ff00cc00ff000000ff00c000ff00c000ff00c000ff000000ff003300ff00ff00ff003300ff003300ff003000ff00f000ff000f00ff00ff00ff000f00ff000f00ff000c00ff00cc00ff000000ffccccccff000000ff00ff00ff000000ff00cc00ff000000ff003300ff000000ff000000ff000000ccccccccff000000cc00cc00fcfcfcfcfcfcfcfcfcfcfcfcccccccccfcfcf0f0cccc0000fcfc0000fcfcfcfcfcf0fcf0fcf0fcf0fcf0fcf0cc00cc00fcccfcccfcccfcccfc00fc00fc00fc00fafafafafafafafafaaafaaafaaafaaafa00fa00fa00fa00f5fff5ffc4ccc4ccf5f0f5f0f5f0f5f0f5c4f5c4f5c4f5c4,0xffff0000ffff0000ffff0000ccccccccffff0000cccc0000ffff000033330000ffff000000000000fff0fff0fff0fff0fff0fff0fcf0fcf0fff0fff0f0f0f0f0fff0f0f0fff0fcf0fff0f0f0fff0f0f0fff0f0f0ff000000ffccffccffccffccffccffccccccccccffccccccffccccccffc0ffc0ffc0ffc0ffc0ffc0ffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0ff000000ffaaffaaffaaffaaffa0ffa0ffa0ffa0ff88ff88ff88ff88ff30ff30ff30ff30ff303030fff0f0f0ff22ff22ff22ff22ff0fff0f0c0c0c0cff00ff00ff00ff00ff00ff00ff000000ff00ff00cc00cc00ff00ff0033003300ff00ff0000000000ff00f000ff00f000ff00f000ff000000,0xffffcc00ffffff00ffffcc00ffffcc00ffffcc00ffff0000ffffc0f0ffff00f0ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000fffff0f0ffffc000ffffc000ffffaaaaffffaaaaffffaa00ffffaa00ffffa0a0ffffa0a0ffff3f00ffff3f00ffff3333ffff0000ffff3333ccccccccffff333300000000ffff3300ffffff00ffff3300ffff3300ffff30f0fffff0f0ffff30f0ffff30f0ffff3030fffff0f0ffff2222ffff2222ffff0f0fffff0c0cffff0f0fcccc0c0cffff0f00ffffff00ffff0f00ffff0f00ffff0c0cffffccccffff00f0fffff0f0ffff00f0ffff00f0ffff00ccffffccccffff0000ffffff00ffff0000fffffcfcffff0000ffffcccc,0xffffffffffffccccffffffffffffcc00ffffffffffffc0c0ffffffffffff0000fffffffffcfcfcfcfffffffff0f0f0f0ffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0ffffffff00000000fffffff0fffffff0ffffff00ffffff00ffffff00ffffcc00ffffff00ffff0000fffffcfcfffffcfcfffffcfcccccccccfffff0f0fffffcfcfffff0f0fffff0f0fffff0f0ffffc0c0fffff0f0ffff3030fffff0f0ffff0000fffff0f0fcfcf0f0fffff0f0f3f3f0f0fffff0f0ccccc0c0fffff0f033333030fffff0f000ff00f0fffff000fffff000ffffccccffffccccffffccccffff0000ffffcccccccccccc]
def n0T:=0x2e2e2e2e2e2e2e2e
def n0R : List Nat:=[0,1,2]
def n0E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n0B : Bp n0T n0R n0E:=by decide +kernel
def n0Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : AA n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t : Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 4 4 n0X:=AD n0B n0tp (AB _ _) (by decide +kernel)
def n0d2:=F Wd 415 ((U 512 56 [0x451c8b7]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 3:=by
  have f2:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 1) rfl rfl
  have q2 : L n0T 2 n0d2:=(f2 n0d2 (U 2 512 []) (by decide +kernel))
  exact AF n0B q2 (by decide +kernel)
def n1T:=0x606060606060606
def n1R : List Nat:=[0,1,2]
def n1E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n1B : Bp n1T n1R n1E:=by decide +kernel
def n1Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : AA n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t : Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 0 2 6 n1X:=AD n1B n1tp (AB _ _) (by decide +kernel)
def n1d1:=F Wd 415 ((U 512 56 [0x12d92e7cae55]).take 5)
def n1x1:=(B n1d1)
def n1d2:=F Wd 415 ((U 512 56 [0x4b628b7cfc51c855]).take 7)
def n1x2:=(B n1d2)
def n1d3:=F Wd 415 ((U 512 56 [0x451c8b7]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 4:=by
  have f1:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 0) rfl rfl
  have q1 : L n1T 1 n1d1:=(f1 n1d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n1d1.length:=by decide +kernel
  have f2:=S n1cfg (nx:=n1x1) q1 e1 rfl
  have q2 : L n1T 2 n1d2:=(f2 n1d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n1d2.length:=by decide +kernel
  have f3:=S n1cfg (nx:=n1x2) q2 e2 rfl
  have q3 : L n1T 3 n1d3:=(f3 n1d3 (U 4 256 [0x93]) (by decide +kernel))
  exact AF n1B q3 (by decide +kernel)
def n2T:=0x2ae02ae02ae02ae
def n2R : List Nat:=[0,1,2,3]
def n2E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n2B : Bp n2T n2R n2E:=by decide +kernel
def n2z0 : List SliceD:=[(0xf0f,3,[0,1,3],false)]
def n2Z : List SliceD:=n2z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : AA n2R n2T n2Z :=
  (show AA n2R n2T n2z0 from zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zNil))
def n2C:=(BC (JC 16 1 0x0))
def n2X:=cutIndex n2Z n2C
def n2t : Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[1,2,3,5,7,9],[0,4,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 1 6 10 n2X:=AD n2B n2tp (AB _ _) (by decide +kernel)
def n2d4:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 5:=by
  have f4:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 3) rfl rfl
  have q4 : L n2T 4 n2d4:=(f4 n2d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n2B q4 (by decide +kernel)
def n3T:=0x8e8e8e8e8e8e8e8e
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
def n3t : Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 0 4 4 n3X:=AD n3B n3tp (AB _ _) (by decide +kernel)
def n3d3:=F Wd 415 ((U 512 56 [0x451c8b7]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 4:=by
  have f3:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 2) rfl rfl
  have q3 : L n3T 3 n3d3:=(f3 n3d3 (U 2 512 []) (by decide +kernel))
  exact AF n3B q3 (by decide +kernel)
def n4T:=0x8ee08ee08ee08ee
def n4R : List Nat:=[0,1,2,3]
def n4E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4z0 : List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n4Z : List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : AA n4R n4T n4Z :=
  (show AA n4R n4T n4z0 from zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zNil))
def n4C:=(BC (JC 16 1 0x0))
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 1 7 9 n4X:=AD n4B n4tp (AB _ _) (by decide +kernel)
def n4d4:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 5:=by
  have f4:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 3) rfl rfl
  have q4 : L n4T 4 n4d4:=(f4 n4d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n4B q4 (by decide +kernel)
def n5T:=0xbe00be00be00be
def n5R : List Nat:=[0,1,2,3]
def n5E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n5Z : List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : AA n5R n5T n5Z :=
  (show AA n5R n5T n5z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zNil))
def n5C:=(BC (JC 16 5 0x4614514214110))
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[1,2,3,4,5,7],[0,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 5 6 10 n5X:=AD n5B n5tp (AB _ _) (by decide +kernel)
def n5d4:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 5:=by
  have f4:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 3) rfl rfl
  have q4 : L n5T 4 n5d4:=(f4 n5d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact AF n5B q4 (by decide +kernel)
def n6T:=0x1a1a1a1a1a1a1a1a
def n6R : List Nat:=[0,1,2]
def n6E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : AA n6R n6T n6Z :=
  zNil
def n6C:=(BC [])
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 0 3 5 n6X:=AD n6B n6tp (AB _ _) (by decide +kernel)
def n6w : Code:=K 23 0x7c9868 512 455 [0x7bb918cbb4a1fb5f14cfe81fab7]
def n6d1:=F Wd 415 ((U 512 56 [0x1147be7d76b7]).take 5)
def n6x1:=(B n6d1)
def n6d2:=F Wd 415 (Y n6w 431 512 [0xa54dcc9bc8b])
def n6x2:=(B n6d2)
def n6d3:=F Wd 415 ((U 512 56 [0x451c8b7]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 4:=by
  have f1:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 0) rfl rfl
  have q1 : L n6T 1 n6d1:=(f1 n6d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n6d1.length:=by decide +kernel
  have f2:=S n6cfg (nx:=n6x1) q1 e1 rfl
  have q2 : L n6T 2 n6d2:=(f2 n6d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 4 = n6d2.length:=by decide +kernel
  have f3:=S n6cfg (nx:=n6x2) q2 e2 rfl
  have q3 : L n6T 3 n6d3:=(f3 n6d3 (U 4 256 [0x27]) (by decide +kernel))
  exact AF n6B q3 (by decide +kernel)
def n7T:=0x2ce02ce02ce02ce
def n7R : List Nat:=[0,1,2,3]
def n7E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false)]
def n7Z : List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : AA n7R n7T n7Z :=
  (show AA n7R n7T n7z0 from zCons (mkMap (m:=0x6341) n0B n0L (by decide +kernel)) (zNil))
def n7C:=(BC (JC 16 1 0x0))
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 1 6 10 n7X:=AD n7B n7tp (AB _ _) (by decide +kernel)
def n7d3:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 4:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3 : L n7T 3 n7d3:=(f3 n7d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n7B q3 (by decide +kernel)
def n8T:=0x3e003e003e003e
def n8R : List Nat:=[0,1,2,3]
def n8E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n8Z : List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : AA n8R n8T n8Z :=
  (show AA n8R n8T n8z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zNil))
def n8C:=(BC (JC 16 5 0x4614514214110))
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 5 5 11 n8X:=AD n8B n8tp (AB _ _) (by decide +kernel)
def n8d4:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 5:=by
  have f4:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 3) rfl rfl
  have q4 : L n8T 4 n8d4:=(f4 n8d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact AF n8B q4 (by decide +kernel)
def n9T:=0x1818181818181818
def n9R : List Nat:=[0,1,2]
def n9E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : AA n9R n9T n9Z :=
  zNil
def n9C:=(BC [])
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 0 2 6 n9X:=AD n9B n9tp (AB _ _) (by decide +kernel)
def n9w : Code:=K 41 0x1cb9327c4c8 512 455 [0xe4cfade3cf85da954296411f8f878d03f53e55d7e864b14]
def n9d2:=F Wd 415 (Y n9w 431 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n9x2:=(B n9d2)
def n9d3:=F Wd 415 (Y n9w 431 512 [0x11122deb3dc59e999e82cf5e67ba])
def n9x3:=(B n9d3)
def n9d4:=F Wd 415 ((U 512 56 [0x451c8b7]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 5:=by
  have f2:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 1) rfl rfl
  have q2 : L n9T 2 n9d2:=(f2 n9d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n9d2.length:=by decide +kernel
  have f3:=S n9cfg (nx:=n9x2) q2 e2 rfl
  have q3 : L n9T 3 n9d3:=(f3 n9d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n9d3.length:=by decide +kernel
  have f4:=S n9cfg (nx:=n9x3) q3 e3 rfl
  have q4 : L n9T 4 n9d4:=(f4 n9d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact AF n9B q4 (by decide +kernel)
def n10T:=0x18a018a018a018a
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,5,[0,1,3],false)]
def n10Z : List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : AA n10R n10T n10Z :=
  (show AA n10R n10T n10z0 from zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n9B n9L (by decide +kernel)) (zNil)))))
def n10C:=(BC (JC 32 5 0x879c4100))
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[[]],[1,3,7,8],[0,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 5 4 12 n10X:=AD n10B n10tp (AB _ _) (by decide +kernel)
def n10w : Code:=K 21 0x1cb270 512 455 [0x519c8b7d7d3550854b8df3f14]
def n10d3:=F Wd 415 ((U 512 56 [0x1468a2dd0b9f8a3912e37]).take 9)
def n10x3:=(B n10d3)
def n10d4:=F Wd 415 (Y n10w 431 512 [0xa78eae3b15c77971d6])
def n10x4:=(B n10d4)
def n10d5:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 6:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3 : L n10T 3 n10d3:=(f3 n10d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n10d3.length:=by decide +kernel
  have f4:=S n10cfg (nx:=n10x3) q3 e3 rfl
  have q4 : L n10T 4 n10d4:=(f4 n10d4 (U 8 170 [0x21c0b0ad]) (by decide +kernel))
  have e4 : 4 = n10d4.length:=by decide +kernel
  have f5:=S n10cfg (nx:=n10x4) q4 e4 rfl
  have q5 : L n10T 5 n10d5:=(f5 n10d5 (U 16 128 [0x11110000000000658711110000]) (by decide +kernel))
  exact AF n10B q5 (by decide +kernel)
def n11T:=0x22e022e022e022e
def n11R : List Nat:=[0,1,2,3]
def n11E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false),(0xaa55,4,[0,1,2],false)]
def n11Z : List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : AA n11R n11T n11Z :=
  (show AA n11R n11T n11z0 from zCons (mkMap (m:=0x4271) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x642) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n1B n1L (by decide +kernel)) (zNil)))))
def n11C:=(BC (JC 32 4 0xc4100))
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 4 5 11 n11X:=AD n11B n11tp (AB _ _) (by decide +kernel)
def n11w : Code:=K 23 0x7391c4 512 455 [0x8a51879afd1569c92d24e7d6e78]
def n11d2:=F Wd 415 ((U 512 56 [0x450f049]).take 3)
def n11x2:=(B n11d2)
def n11d3:=F Wd 415 (Y n11w 431 512 [0x5f70b98c9f1d])
def n11x3:=(B n11d3)
def n11d4:=F Wd 415 (Y n11w 431 512 [0x12babee627c84f99d])
def n11x4:=(B n11d4)
def n11d5:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 6:=by
  have f2:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 1) rfl rfl
  have q2 : L n11T 2 n11d2:=(f2 n11d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n11d2.length:=by decide +kernel
  have f3:=S n11cfg (nx:=n11x2) q2 e2 rfl
  have q3 : L n11T 3 n11d3:=(f3 n11d3 (U 8 170 [0x24]) (by decide +kernel))
  have e3 : 3 = n11d3.length:=by decide +kernel
  have f4:=S n11cfg (nx:=n11x3) q3 e3 rfl
  have q4 : L n11T 4 n11d4:=(f4 n11d4 (U 16 128 [0x1526497600430]) (by decide +kernel))
  have e4 : 4 = n11d4.length:=by decide +kernel
  have f5:=S n11cfg (nx:=n11x4) q4 e4 rfl
  have q5 : L n11T 5 n11d5:=(f5 n11d5 (U 16 128 [0x217124a2186100000000050000]) (by decide +kernel))
  exact AF n11B q5 (by decide +kernel)
def n12T:=0x26e026e026e026e
def n12R : List Nat:=[0,1,2,3]
def n12E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true),(0xaa55,4,[1,2,0],false)]
def n12Z : List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : AA n12R n12T n12Z :=
  (show AA n12R n12T n12z0 from zCons (mkMap (m:=0x4271) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x563) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n6B n6L (by decide +kernel)) (zNil))))))
def n12C:=(BC (JC 64 12 0x46451194544899424481941460610200))
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 12 6 10 n12X:=AD n12B n12tp (AB _ _) (by decide +kernel)
def n12w : Code:=K 85 0x1de8c5a26ec8b9327e4990 512 455 [0x5193e40d7e8744f8d1a846f51a5955c9145b8f29548903aaa87874b55a8c655aa5407e3e1e8d256a640d549a4a907419f]
def n12d2:=F Wd 415 ((U 512 56 [0x5193478cfa84f040]).take 7)
def n12x2:=(B n12d2)
def n12d3:=F Wd 415 (Y n12w 431 512 [0x7cd5c3dd931ee5839af815dbeae69cb7e73243dc780dc974eec1cb93ce5d0326e87d63])
def n12x3:=(B n12d3)
def n12d4:=F Wd 415 (Y n12w 431 512 [0x7087376c1cdc84145dcfafabba639ba082b9dec73727ba7307377e057393ebe6cd39bee415eebc0af706146e4f74d39ded39d24f70686e19d0e6c93d0d0ddd63,0x68cbb859197b45ad72da8be71be55b7c8d37cf154e6b127368b0e6e])
def n12x4:=(B n12d4)
def n12d5:=F Wd 415 (Y n12w 431 512 [0x1573539a4587d7cdd31cddec737010e6e90f70639b860e6ee873763])
def n12x5:=(B n12d5)
def n12d6:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 7:=by
  have f2:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 1) rfl rfl
  have q2 : L n12T 2 n12d2:=(f2 n12d2 (U 2 512 []) (by decide +kernel))
  have e2 : 2 = n12d2.length:=by decide +kernel
  have f3:=S n12cfg (nx:=n12x2) q2 e2 rfl
  have q3 : L n12T 3 n12d3:=(f3 n12d3 (U 16 128 [0xddcc]) (by decide +kernel))
  have e3 : 15 = n12d3.length:=by decide +kernel
  have f4:=S n12cfg (nx:=n12x3) q3 e3 rfl
  have q4 : L n12T 4 n12d4:=(f4 n12d4 (U 32 102 [0x4012882f13d410c83118022004430dc020e420b60212c0c20542105002988010580375a7500042a08400e84f03b20001ae62c4d1b107380013b1a0]) (by decide +kernel))
  have e4 : 38 = n12d4.length:=by decide +kernel
  have f5:=S n12cfg (nx:=n12x4) q4 e4 rfl
  have q5 : L n12T 5 n12d5:=(f5 n12d5 (U 64 85 [0x8208208208200200204104f0c108204204106606906300004f0c30d40cb2cc0d04d14835010820430e400010c0c00000cd1c00003800000420819c4a04003,0x741a8100149e0000170000c4bc30420810000170420420410810c1b810410817c000145a3800006580000005c312d0c10820400005c8415200340000000000,0x2bb010c30d40c324900402556269e0810410420c1c4104108108101b001193886000000019000000181841701801002002042041082040081000018003070040,0x140c2582042]) (by decide +kernel))
  have e5 : 11 = n12d5.length:=by decide +kernel
  have f6:=S n12cfg (nx:=n12x5) q5 e5 rfl
  have q6 : L n12T 6 n12d6:=(f6 n12d6 (U 32 102 [0x4e10c6db0e221540c00c0f1029304012]) (by decide +kernel))
  exact AF n12B q6 (by decide +kernel)
def n13T:=0x1e1e1e1e1e1e1e1e
def n13R : List Nat:=[0,1,2]
def n13E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : AA n13R n13T n13Z :=
  zNil
def n13C:=(BC [])
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 0 4 4 n13X:=AD n13B n13tp (AB _ _) (by decide +kernel)
def n13d1:=F Wd 415 ((U 512 56 [0x228fd]).take 2)
def n13x1:=(B n13d1)
def n13d2:=F Wd 415 ((U 512 56 [0x228fdcfc51fab7cfc51c878]).take 10)
def n13x2:=(B n13d2)
def n13d3:=F Wd 415 ((U 512 56 [0x451c8b7]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 4:=by
  have f1:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 0) rfl rfl
  have q1 : L n13T 1 n13d1:=(f1 n13d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n13d1.length:=by decide +kernel
  have f2:=S n13cfg (nx:=n13x1) q1 e1 rfl
  have q2 : L n13T 2 n13d2:=(f2 n13d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n13d2.length:=by decide +kernel
  have f3:=S n13cfg (nx:=n13x2) q2 e2 rfl
  have q3 : L n13T 3 n13d3:=(f3 n13d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact AF n13B q3 (by decide +kernel)
def n14T:=0x27e027e027e027e
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xff,5,[1,2,0],true),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false),(0xc3c3,4,[0,3,1],false)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : AA n14R n14T n14Z :=
  (show AA n14R n14T n14z0 from zCons (mkMap (m:=0x4271) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x427) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n6B n6L (by decide +kernel)) (zNil))))))))
def n14C:=(BC (JC 64 15 0x8996a23688481a20216b020651d9a204065840859200))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[[],[1]],[1,2,3,4,5,6,9],[0,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 15 7 9 n14X:=AD n14B n14tp (AB _ _) (by decide +kernel)
def n14w : Code:=K 41 0x1db226f2470 512 455 [0x1462ae8f42f8764b56f1472295407e2b9f35fa0631253f9f]
def n14d2:=F Wd 415 ((U 256 64 [0x9f5549]).take 3)
def n14x2:=(B n14d2)
def n14d3:=F Wd 415 (Y n14w 431 512 [0x1e76a1cd360f948d42d76c])
def n14x3:=(B n14d3)
def n14d4:=F Wd 415 (Y n14w 431 512 [0xf32d5f22f173e51cebe8738b9d5d0e66a0e75a873d4b9c85f5b5b07aceac])
def n14x4:=(B n14d4)
def n14d5:=F Wd 415 (Y n14w 431 512 [0xf338b9dca39d5073a9a1cebb])
def n14x5:=(B n14d5)
def n14d6:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 7:=by
  have f2:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 1) rfl rfl
  have q2 : L n14T 2 n14d2:=(f2 n14d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n14d2.length:=by decide +kernel
  have f3:=S n14cfg (nx:=n14x2) q2 e2 rfl
  have q3 : L n14T 3 n14d3:=(f3 n14d3 (U 16 128 [0xfff]) (by decide +kernel))
  have e3 : 5 = n14d3.length:=by decide +kernel
  have f4:=S n14cfg (nx:=n14x3) q3 e3 rfl
  have q4 : L n14T 4 n14d4:=(f4 n14d4 (U 32 102 [0x716056a0cc2368c709066f90032182247d690]) (by decide +kernel))
  have e4 : 13 = n14d4.length:=by decide +kernel
  have f5:=S n14cfg (nx:=n14x4) q4 e4 rfl
  have q5 : L n14T 5 n14d5:=(f5 n14d5 (U 64 85 [0x190c11012410c10410140010450554800010001011410c1a0100000104e0c1041781101381081041923040000041208453200000003012107207000046681003,0x43c24021040820810420830c30590c10060184e2815041]) (by decide +kernel))
  have e5 : 5 = n14d5.length:=by decide +kernel
  have f6:=S n14cfg (nx:=n14x5) q5 e5 rfl
  have q6 : L n14T 6 n14d6:=(f6 n14d6 (U 32 102 [0x2108421084ac2720100403c1605011]) (by decide +kernel))
  exact AF n14B q6 (by decide +kernel)
def n15T:=0x3ae03ae03ae03ae
def n15R : List Nat:=[0,1,2,3]
def n15E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,3,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xaa55,4,[0,1,2],false)]
def n15Z : List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : AA n15R n15T n15Z :=
  (show AA n15R n15T n15z0 from zCons (mkMap (m:=0x4620) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n1B n1L (by decide +kernel)) (zNil)))))
def n15C:=(BC (JC 32 5 0x18810c500))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 5 7 9 n15X:=AD n15B n15tp (AB _ _) (by decide +kernel)
def n15w : Code:=K 19 0x7c8a4 512 455 [0x2a94d419a628b7cfebe8ce4]
def n15d3:=F Wd 415 ((U 512 56 [0xa33916e69]).take 4)
def n15x3:=(B n15d3)
def n15d4:=F Wd 415 (Y n15w 431 512 [0x5f327f32cccb7])
def n15x4:=(B n15d4)
def n15d5:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 6:=by
  have f3:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 2) rfl rfl
  have q3 : L n15T 3 n15d3:=(f3 n15d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n15d3.length:=by decide +kernel
  have f4:=S n15cfg (nx:=n15x3) q3 e3 rfl
  have q4 : L n15T 4 n15d4:=(f4 n15d4 (U 8 170 [0x12ac4]) (by decide +kernel))
  have e4 : 3 = n15d4.length:=by decide +kernel
  have f5:=S n15cfg (nx:=n15x4) q4 e4 rfl
  have q5 : L n15T 5 n15d5:=(f5 n15d5 (U 8 170 [0x6dba716cb6401c0000201]) (by decide +kernel))
  exact AF n15B q5 (by decide +kernel)
def n16T:=0x6ee06ee06ee06ee
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0xff00,4,[0,1,2],false)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : AA n16R n16T n16Z :=
  (show AA n16R n16T n16z0 from zCons (mkMap (m:=0x1642) n1B n1L (by decide +kernel)) (zNil))
def n16C:=(BC (JC 16 1 0x0))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[1,2,3,5,6,7,9,10],[0,4,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 1 8 8 n16X:=AD n16B n16tp (AB _ _) (by decide +kernel)
def n16d4:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 5:=by
  have f4:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 3) rfl rfl
  have q4 : L n16T 4 n16d4:=(f4 n16d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n16B q4 (by decide +kernel)
def n17T:=0xe6efe000e6efe
def n17R : List Nat:=[0,1,2,3,4]
def n17E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,4,20)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[2,3,1,4],true),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[2,3,0,4],true),(0xf0f0f0f0,5,[3,0,1,4],false),(0xff00ff,4,[0,2,1,4],true),(0xff00ff00,5,[2,0,1,4],false),(0xffff,6,[0,2,3,1],true)]
def n17z1 : List SliceD:=[(0x88888888,4,[3,4,2],true),(0xa5a5a5a5,7,[1,0,3,4],false),(0xaa55aa55,7,[1,0,2,4],false),(0x550055,3,[1,2,4],false),(0xaaaa5555,6,[1,2,3,0],false),(0xc3c3c3c3,7,[0,1,3,4],false),(0xcc33cc33,7,[0,1,2,4],false),(0x330033,3,[0,2,4],false)]
def n17z2 : List SliceD:=[(0xf00ff00f,5,[0,1,4,2],false),(0xf000f000,4,[0,1,4],false),(0xf0f0,4,[0,1,3],true),(0xff00,4,[0,2,1],true),(0xa500a500,4,[0,1,4],false),(0xa5a5,4,[0,3,1],true),(0xaa55,5,[1,2,0],true),(0x22221111,4,[0,2,3],false)]
def n17z3 : List SliceD:=[(0xc300c300,4,[0,1,4],false),(0xc3c3,4,[0,3,1],true),(0xcc33,5,[1,2,0],true),(0x44441111,4,[1,2,3],false)]
def n17Z : List SliceD:=((n17z0 ++ n17z1) ++ (n17z2 ++ n17z3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : AA n17R n17T n17Z :=
  (zAppend (zAppend (show AA n17R n17T n17z0 from zCons (mkMap (m:=0x86420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x94271) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x94217) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x83164) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x90463) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x81375) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x7583) n10B n10L (by decide +kernel)) (zNil))))))))) (show AA n17R n17T n17z1 from zCons (mkMap (m:=0x42711) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86424) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x84624) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x60420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86428) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x86442) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x84642) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x60402) n0B n0L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n17R n17T n17z2 from zCons (mkMap (m:=0x68842) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x61142) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x7143) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x1563) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x61242) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x5363) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x7427) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x26402) n1B n1L (by decide +kernel)) (zNil))))))))) (show AA n17R n17T n17z3 from zCons (mkMap (m:=0x61442) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x5663) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x2427) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x26420) n1B n1L (by decide +kernel)) (zNil)))))))
def n17C:=(IC 32 (IC 16 (BC (JC 256 16 0x786039460161603a45015840389088180830201000)) (BC (JC 256 16 0x28a8504860663166216a19b86a212021412944194021d84019))) (IC 16 (BC (JC 256 16 0x4031d062394571c06669c8706898b0664965494751a06139)) (BC (JC 256 15 0x6a696a4980623162214039612165314189461120314511209965214221))))
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[[],[0]],[1,2,3,4,5,6,7,9,10,11,13,14,17,18,19],[0,8,12,15,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 63 15 17 n17X:=AD n17B n17tp (AB _ _) (by decide +kernel)
def n17w : Code:=K 107 0x7b436e4c9e4c9c46f9294b25e48 512 455 [0x16e9fc6287415fcfe92fd7bbb5d6e96db5d364b0c7e3edecbd5e234f62bbbd0615468a3e98c5c150b02fafad69747a1d1401508072130823319648f0fd]
def n17h : Code:=K 127 0x7aed1a64ea44b67c99393278927f9300 64 682 [0xc62cc6fe817beb6164d2850f7c75c37f1c27c89b9e37db5cf1c2ca648e279a655532baaefa245b689e544ed0f281100]
def n17j : Code:=K 145 0x1f3865f9327264f12726355a2f4c8756a4970 256 512 [0x10491268e038b090539383736353331302c292423221e1a191514322e2a3b3a2d282725110e34890a0f0b0c1b3e2000172f2b181613128f8c02069021103d3c1d1c8a073f0d088d1f]
def n17g : Index (Nat × Nat):=PX 8 9 64 341 [0x9da0fc491b480]
def n17d4:=F Wd 415 ((U 512 56 [0x15fa3451f49fcfd7e28fd4f9333f468a3f53e33]).take 17)
def n17x4:=(B n17d4)
def n17d5:=F Wd 415 (Y n17w 431 512 [0x9d24bfaea210ece07a2fb46b5d8a751c1beb383c16b3a7f175e09e77a7ee77a791e359085cece0ddc69c13ce74fdce74f22c6b38373b33c15ada0e9e73a7da3a,0xf5756ab3a4ce0503e5754ab3a4ce72c9c2e0933acb2671964cefa933b4b0ece8a53b])
def n17x5:=(B n17d5)
def n17d6:=F Wd 415 (Y n17w 431 512 [0x105b44aaef5751d3c8d6704fbad7a7f8d6704f3b33cb9d9d3f73b3a790e34e9f6359c13cc6b38279d9d3e11d9d3f73b3a79073a798b5ace9ec5d674f3ad67049a,0xd5752aeb15671385d26702c9159c8a544aaef5751d899c8827eb38242d67043ba8c933a3d797d6701e8955deaea3a7eface9e25d674f])
def n17x6:=(B n17d6)
def n17d7:=F Wd 415 (Y n17w 431 512 [0x1a35afaa2b14ea14c2a7133e5d26722933827eb3a7c2d674f2face9fbeb3a791ace9f75ace9ee359d3cc6b3a7dad674f9a])
def n17x7:=(B n17d7)
def n17d8:=F Wd 415 ((U 512 56 [0x15fa3451c8b7]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 9:=by
  have f4:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 3) rfl rfl
  have q4 : L n17T 4 n17d4:=(f4 n17d4 (U 2 512 []) (by decide +kernel))
  have e4 : 3 = n17d4.length:=by decide +kernel
  have f5:=S n17cfg (nx:=n17x4) q4 e4 rfl
  have q5 : L n17T 5 n17d5:=(f5 n17d5 (U 128 73 [0x2c4400270105010104580120200a1201f8c120058a240008404860401a106c1080048242fdf890004204]) (by decide +kernel))
  have e5 : 32 = n17d5.length:=by decide +kernel
  have f6:=S n17cfg (nx:=n17x5) q5 e5 rfl
  have q6 : L n17T 6 n17d6:=(f6 n17d6 (G 137 n17g (Y n17j 63 256 [0xad68e946522391948c47626f562dcc5c7e3f58047239188ec00160fce7f4500a810fe02ce61086c131d78ff7f2146858c6f0c6ff1d8ec6bb1f1d44b2f9251fdd,0xf11780c0f8e3803e387f0068d38e3f3941d73c1c7bf3941d2e4d56f755bdd531c4388b1126f754baebae70ab7084fe83f85d58d0a107c67f430ce946314a149,0x32794895439c9e9439c34457293d3d8ce71eaaa40f7e68d52ebd52ebd5344488951266f7547def7bcc7d8ccf11e23455813fe6881d78479c34607c71c6e3e38,0x7757ba8ea7c5c9e526553a2e7a51220d362e7a62c50b5c6d710ff71c750fd4816e0779cc2ae33efdd1420cb007718feb5fa64238ad429d4ffdfbf718fd1422a3,0x1d7e886c928feea3c519cfc1d1a8d5a32849d7d92ca11fddaa81f71162c551914ba281c55c7162c55088fe684616a9f2b854289d30b54689b2af084210a357ab9,0x2b1ff7eeb1ee583423eb90e1608484ef21a042390e7f427c4a8b11fcf579c58e7f42744580afe7ab4ec69fdc6214626c383ecf09fd153bfd1be598cc5d1cc659,0x67776f1c9e397e9a703873f9ebb4653fcff3bbb38e5f669c0e1c51f3637fdff9cf7776c160eaaa11aa8a529425942a8aa550ad42aa5aac4aaf2cbd39f06c3bf7,0xe9de778076372cc9fe7f])) (by decide +kernel))
  have e6 : 39 = n17d6.length:=by decide +kernel
  have f7:=S n17cfg (nx:=n17x6) q6 e6 rfl
  have q7 : L n17T 7 n17d7:=(f7 n17d7 (Y n17h 63 256 [0x4cfd7ba2d9da6d568768d68976d33fbfdd06ccccd8c2613630d1a30cdda5c6666e526e8e9e271d3c5d138e9eb380000a4003000fec101f80f0222c0a03001000,0x277d2679f3fc9bda5ecffe4b3bd778dda5d9ffccc775dcf391eddffe67952a6e6dd06f2cf072179b2396538cdd0acee6676da6754dcedcccce89bddb2ced3333,0x5a95554bfffe7f54def6ff6dbfe6a549ffffdef6b95dcd4a93ffffbded4bbbb85a4da65a559fffa9fffb6dffdfcdfe1fbf07fdbe8e7faf23aff3cffffcf3742b,0x1ff3926d3edc160b0582c160b0110880110018000c063b01fc07817e0280800f3cdff36dbf6db69bc6f67ff36da6e3767ff36daf393adc76d3b6dedb6b50d0d,0x1b562c000002800b5606032580f560780818008002f9cad6e5f225aadaf9c956a96e6666666666660000000057b608811022078110280800ff3946ddfe43b50b,0x448484b762425ab124902bdb07e7f3745bbfc9cffe62f45ecffe62f45e0000f002e002dd8180cb602079b0280c004002eebba9d3a977759bae8efa271bc5d1,0x872cf05e6c9b982dd9ffcded72c8e4e32f3972dc6747b5fb3399d1ad7acce9d6996bb6b969205a48d25e92a3a4aa488e82cd6c10b042c182b608583036c023fb,0x89092483c108422f7bdd23491a4bd25756db6da046318c63188524932b6d4624242b89248282117fcf9e6dededfffb6f741bcdee79b6fff9bd0f6f67ff37b5e,0xdf3ffffbf69db6db6db7ed33330d6a1ad7fffedb602e9999aa554bffff6dab375dad3ed76d52d2529235fffe05ef7bd492575ffff18c6214924cbfffe318c529,0x999def7bdb6aa554a66677bdef6daef6a16bd6ab607a492a3a3d3a4ea49223a33333526c1614924ca318c6318c6318c524901825224231214448b522cedb749d,0x1fffffff3ffbfff7eff7bdef7fffff0fb787dbcf4e93ffffbdef75e7af3cf4e93ffffbdef778b51b5fb56ba7536efdb6d62bb7b7bdef6db6d3b6dedb435a86b53,0xfe9f]) (by decide +kernel))
  have e7 : 17 = n17d7.length:=by decide +kernel
  have f8:=S n17cfg (nx:=n17x7) q7 e7 rfl
  have q8 : L n17T 8 n17d8:=(f8 n17d8 (U 128 73 [0x11067881102708870a6491142f0850a2e584e9edd710fe6883a765c73872546ab12445]) (by decide +kernel))
  exact AF n17B q8 (by decide +kernel)
def n18T:=0x2ee02ee02ee02ee
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : AA n18R n18T n18Z :=
  zNil
def n18C:=(BC [])
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 0 7 9 n18X:=AD n18B n18tp (AB _ _) (by decide +kernel)
def n18d3:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 4:=by
  have f3:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 2) rfl rfl
  have q3 : L n18T 3 n18d3:=(f3 n18d3 (U 2 512 []) (by decide +kernel))
  exact AF n18B q3 (by decide +kernel)
def n19T:=0x2fe02fe02fe02fe
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0x3333,3,[0,2,3],false)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : AA n19R n19T n19Z :=
  (show AA n19R n19T n19z0 from zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zNil))
def n19C:=(BC (JC 16 1 0x0))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 1 8 8 n19X:=AD n19B n19tp (AB _ _) (by decide +kernel)
def n19d3:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 4:=by
  have f3:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 2) rfl rfl
  have q3 : L n19T 3 n19d3:=(f3 n19d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n19B q3 (by decide +kernel)
def n20T:=0x1ae01ae01ae01ae
def n20R : List Nat:=[0,1,2,3]
def n20E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
def n20Z : List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : AA n20R n20T n20Z :=
  (show AA n20R n20T n20z0 from zCons (mkMap (m:=0x4620) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n13B n13L (by decide +kernel)) (zNil))))
def n20C:=(BC (JC 32 3 0x2200))
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[1,2,3,5,7,8],[0,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 3 6 10 n20X:=AD n20B n20tp (AB _ _) (by decide +kernel)
def n20d5:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 6:=by
  have f5:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 4) rfl rfl
  have q5 : L n20T 5 n20d5:=(f5 n20d5 (U 4 256 [0x55aa55500000000]) (by decide +kernel))
  exact AF n20B q5 (by decide +kernel)
def n21T:=0x2eefe0002eefe
def n21R : List Nat:=[0,1,2,3,4]
def n21E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,2,18)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0xaaaa5555,6,[1,2,3,0],false)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : AA n21R n21T n21Z :=
  (show AA n21R n21T n21z0 from zCons (mkMap (m:=0x86428) n20B n20L (by decide +kernel)) (zNil))
def n21C:=(BC (JC 16 8 0x461451431411231211631611))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[1,2,3,4,5,6,7,9,10,11,13,14,15,17],[0,8,12,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 8 14 18 n21X:=AD n21B n21tp (AB _ _) (by decide +kernel)
def n21d5:=F Wd 415 ((U 512 56 [0x15fa3451c8b7]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 6:=by
  have f5:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 4) rfl rfl
  have q5 : L n21T 5 n21d5:=(f5 n21d5 (U 8 170 [0xfac688]) (by decide +kernel))
  exact AF n21B q5 (by decide +kernel)
def n22T:=0x8e008e008e008e
def n22R : List Nat:=[0,1,2,3]
def n22E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0xff,4,[0,1,2],false)]
def n22Z : List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : AA n22R n22T n22Z :=
  (show AA n22R n22T n22z0 from zCons (mkMap (m:=0x642) n3B n3L (by decide +kernel)) (zNil))
def n22C:=(BC (JC 16 1 0x0))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[1,2,3,7],[0,4,5,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 1 4 12 n22X:=AD n22B n22tp (AB _ _) (by decide +kernel)
def n22d4:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 5:=by
  have f4:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 3) rfl rfl
  have q4 : L n22T 4 n22d4:=(f4 n22d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n22B q4 (by decide +kernel)
def n23T:=0x8ee000008ee
def n23R : List Nat:=[0,1,2,3,4]
def n23E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9),(4,1,17)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0xf0f0f0f,5,[0,1,3,4],false)]
def n23Z : List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : AA n23R n23T n23Z :=
  (show AA n23R n23T n23z0 from zCons (mkMap (m:=0x86042) n22B n22L (by decide +kernel)) (zNil))
def n23C:=(BC (JC 16 7 0x6a16916616516216110))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 7 7 25 n23X:=AD n23B n23tp (AB _ _) (by decide +kernel)
def n23d5:=F Wd 415 ((U 512 56 [0x15fa3451c8b7]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 6:=by
  have f5:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 4) rfl rfl
  have q5 : L n23T 5 n23d5:=(f5 n23d5 (U 8 170 [0x350008c0440]) (by decide +kernel))
  exact AF n23B q5 (by decide +kernel)
def n24T:=0x256025602560256
def n24R : List Nat:=[0,1,2,3]
def n24E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24z0 : List SliceD:=[(0xff,4,[1,2,0],false)]
def n24Z : List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : AA n24R n24T n24Z :=
  (show AA n24R n24T n24z0 from zCons (mkMap (m:=0x426) n13B n13L (by decide +kernel)) (zNil))
def n24C:=(BC (JC 16 4 0x2312210211))
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 4 5 11 n24X:=AD n24B n24tp (AB _ _) (by decide +kernel)
def n24d4:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 5:=by
  have f4:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 3) rfl rfl
  have q4 : L n24T 4 n24d4:=(f4 n24d4 (U 4 256 [0x3805]) (by decide +kernel))
  exact AF n24B q4 (by decide +kernel)
def n25T:=0xa333a000a333a
def n25R : List Nat:=[0,1,2,3,4]
def n25E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,4,20)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0x99999999,5,[0,2,3,4],false)]
def n25Z : List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : AA n25R n25T n25Z :=
  (show AA n25R n25T n25z0 from zCons (mkMap (m:=0x86422) n24B n24L (by decide +kernel)) (zNil))
def n25C:=(BC (JC 16 2 0x451611))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[1,3,4,5,8,9,12,13,17,19],[0,2,6,7,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 2 10 22 n25X:=AD n25B n25tp (AB _ _) (by decide +kernel)
def n25d4:=F Wd 415 ((U 512 56 [0x15fa3451c8b7]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 5:=by
  have f4:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 3) rfl rfl
  have q4 : L n25T 4 n25d4:=(f4 n25d4 (U 2 512 [0x2]) (by decide +kernel))
  exact AF n25B q4 (by decide +kernel)
def n26T:=0x1aa01aa01aa01aa
def n26R : List Nat:=[0,1,2,3]
def n26E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0x3333,4,[0,2,3],false)]
def n26Z : List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : AA n26R n26T n26Z :=
  (show AA n26R n26T n26z0 from zCons (mkMap (m:=0x6402) n6B n6L (by decide +kernel)) (zNil))
def n26C:=(BC (JC 16 5 0x4714412312110))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 5 5 11 n26X:=AD n26B n26tp (AB _ _) (by decide +kernel)
def n26d4:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 5:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4 : L n26T 4 n26d4:=(f4 n26d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact AF n26B q4 (by decide +kernel)
def n27T:=0x3ce03ce03ce03ce
def n27R : List Nat:=[0,1,2,3]
def n27E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n27Z : List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : AA n27R n27T n27Z :=
  (show AA n27R n27T n27z0 from zCons (mkMap (m:=0x6420) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n0B n0L (by decide +kernel)) (zNil)))
def n27C:=(BC (JC 16 4 0x23121108))
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 4 7 9 n27X:=AD n27B n27tp (AB _ _) (by decide +kernel)
def n27d4:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 5:=by
  have f4:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 3) rfl rfl
  have q4 : L n27T 4 n27d4:=(f4 n27d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact AF n27B q4 (by decide +kernel)
def n28T:=0x6eeeee006eeeee
def n28R : List Nat:=[0,1,2,3,4]
def n28E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,19,23),(3,17,25),(4,7,23)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0xf0f0f0f0,5,[0,1,3,4],false)]
def n28Z : List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : AA n28R n28T n28Z :=
  (show AA n28R n28T n28z0 from zCons (mkMap (m:=0x86142) n16B n16L (by decide +kernel)) (zNil))
def n28C:=(BC (JC 16 3 0x6b16810))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,21,22],[0,4,8,12,16,20,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 3 17 15 n28X:=AD n28B n28tp (AB _ _) (by decide +kernel)
def n28d5:=F Wd 415 ((U 512 56 [0x15fa3451c8b7]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 6:=by
  have f5:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 4) rfl rfl
  have q5 : L n28T 5 n28d5:=(f5 n28d5 (U 4 256 [0x90000]) (by decide +kernel))
  exact AF n28B q5 (by decide +kernel)
def n29T:=0x3ea03ea03ea03ea
def n29R : List Nat:=[0,1,2,3]
def n29E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n29Z : List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : AA n29R n29T n29Z :=
  (show AA n29R n29T n29z0 from zCons (mkMap (m:=0x6420) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n6B n6L (by decide +kernel)) (zNil))))))
def n29C:=(BC (JC 64 10 0x4705141430504121060418200))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 10 7 9 n29X:=AD n29B n29tp (AB _ _) (by decide +kernel)
def n29d5:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 6:=by
  have f5:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 4) rfl rfl
  have q5 : L n29T 5 n29d5:=(f5 n29d5 (U 16 128 [0x93837161315100000034031201]) (by decide +kernel))
  exact AF n29B q5 (by decide +kernel)
def n30T:=0xfeaae000feaae
def n30R : List Nat:=[0,1,2,3,4]
def n30E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10),(4,0,16)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30z0 : List SliceD:=[(0x55555555,6,[2,4,1,3],false),(0x33333333,4,[2,4,3,0],false),(0xcccccccc,5,[2,3,0,4],true),(0xf0f0f0f,4,[0,4,1,3],true),(0xff00ff,4,[0,4,1,2],true),(0xffff,5,[1,2,3,0],true),(0xa5a5a5a5,5,[1,0,3,4],false),(0xaa55aa55,5,[1,0,2,4],false)]
def n30z1 : List SliceD:=[(0x5555,4,[2,3,1],false),(0xc3c3c3c3,6,[0,1,3,4],false),(0x3030303,3,[0,4,3],false),(0xcc33cc33,6,[0,1,2,4],false),(0x330033,3,[0,4,2],false),(0xcccc,4,[2,3,0],true),(0xf00ff00f,4,[0,4,1,2],true)]
def n30Z : List SliceD:=(n30z0 ++ n30z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : AA n30R n30T n30Z :=
  (zAppend (show AA n30R n30T n30z0 from zCons (mkMap (m:=0x48370) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x56309) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x94216) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x49063) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x40963) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x6438) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x86424) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x84624) n27B n27L (by decide +kernel)) (zNil))))))))) (show AA n30R n30T n30z1 from zCons (mkMap (m:=0x4370) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86442) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x84642) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x40602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4216) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x49963) n7B n7L (by decide +kernel)) (zNil)))))))))
def n30C:=(IC 16 (BC (JC 128 16 0x6923a003081b12143840c0c4020cd25964b0c9)) (IC 16 (BC (JC 128 16 0x4593c1044a2b1606104c2c009800b359a0cb64814e044b28004430d9)) (BC (JC 128 5 0x224946930ac409880a2d9))))
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[],[2]],[1,2,3,5,7,9,11,13,14,15,16,17,18,19],[0,4,6,8,10,12,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 37 14 18 n30X:=AD n30B n30tp (AB _ _) (by decide +kernel)
def n30w : Code:=K 57 0x1de4c8b1b51b930 512 455 [0x15fd16330641198b049af5bd1b0577cfc5201a1d1e4eb5a0c959239196313348e4]
def n30d4:=F Wd 415 (Y n30w 431 512 [0x53cb407da9b33cb596f90314dc33371eb])
def n30x4:=(B n30d4)
def n30d5:=F Wd 415 (Y n30w 431 512 [0xa795d89f7680e795d99f76b3a72f6284b6234f7dfa5355cb40c7dc0d20a7dc333eea9dfa0cd8fb81eb1e541ab1e571cb])
def n30x5:=(B n30d5)
def n30d6:=F Wd 415 (Y n30w 431 512 [0x29f701cfbb1df95caeabdda19ee190c7dc0cd8fb81ab1f71cb])
def n30x6:=(B n30d6)
def n30d7:=F Wd 415 ((U 512 56 [0x15fa3451c8b7]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 8:=by
  have f4:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 3) rfl rfl
  have q4 : L n30T 4 n30d4:=(f4 n30d4 (U 2 512 []) (by decide +kernel))
  have e4 : 6 = n30d4.length:=by decide +kernel
  have f5:=S n30cfg (nx:=n30x4) q4 e4 rfl
  have q5 : L n30T 5 n30d5:=(f5 n30d5 (U 64 85 [0x989aaa949a282459d80621677855e875d6aa71b5da903400bc1966157]) (by decide +kernel))
  have e5 : 17 = n30d5.length:=by decide +kernel
  have f6:=S n30cfg (nx:=n30x5) q5 e5 rfl
  have q6 : L n30T 6 n30d6:=(f6 n30d6 (U 128 73 [0x2110244851215309122449708242870af8289124450a22103040a2448912244891250ba52e2448912244940810a170810b83060ca182844b822e442042210211,0x340c10c852e64a950a50883260c50a14284911c2438b164450a142870e220c30424442a80e142852ea518542a82a12e844855c246050a1458b0a2850a0a2c206,0x3140c5091210304082448408253b012dd8850a9a1070e1c2ac0e152b3062818a405cf9418d4606181060c183060c0a156070a242af121c2850a5d90a2228899,0x9123c490203c700003c703120c1832c0c1831224489060c083060c4891225d2966c8203060c1831224489122420408102040810289561d80712244851225442,0x10489081020412244890810204122448976a9ab41e102041e10789]) (by decide +kernel))
  have e6 : 9 = n30d6.length:=by decide +kernel
  have f7:=S n30cfg (nx:=n30x6) q6 e6 rfl
  have q7 : L n30T 7 n30d7:=(f7 n30d7 (U 64 85 [0x26fd09266ac9c27aa90e53ac0c92cb0f128a0e824d12d10934434434434434d0cd0c4]) (by decide +kernel))
  exact AF n30B q7 (by decide +kernel)
def n31T:=0x1a801a801a801a8
def n31R : List Nat:=[0,1,2,3]
def n31E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31z0 : List SliceD:=[(0x3333,5,[0,2,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n31Z : List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : AA n31R n31T n31Z :=
  (show AA n31R n31T n31z0 from zCons (mkMap (m:=0x6402) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n6B n6L (by decide +kernel)) (zNil))))
def n31C:=(BC (JC 32 13 0x8e1460a285102861420a0850030210900500))
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[3,5,7,8],[0,1,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 13 4 12 n31X:=AD n31B n31tp (AB _ _) (by decide +kernel)
def n31d5:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 6:=by
  have f5:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 4) rfl rfl
  have q5 : L n31T 5 n31d5:=(f5 n31d5 (U 16 128 [0xcba90000000000000876544321100]) (by decide +kernel))
  exact AF n31B q5 (by decide +kernel)
def n32T:=0x1a8aa0001a8aa
def n32R : List Nat:=[0,1,2,3,4]
def n32E : List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,9,13),(3,1,9),(4,0,16)]
theorem n32B : Bp n32T n32R n32E:=by decide +kernel
def n32z0 : List SliceD:=[(0x33333333,6,[0,2,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0x99999999,5,[0,2,3,4],false),(0xa5a5a5a5,5,[0,1,3,4],false),(0xaa55aa55,6,[0,1,2,4],false),(0x3030303,4,[0,4,3],false)]
def n32Z : List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : AA n32R n32T n32Z :=
  (show AA n32R n32T n32z0 from zCons (mkMap (m:=0x86402) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x86422) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x86242) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x82642) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n1B n1L (by decide +kernel)) (zNil)))))))
def n32C:=(BC (JC 64 10 0x20063058816105801818428))
def n32X:=cutIndex n32Z n32C
def n32t : Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[1,3,5,7,11,13,15,16],[0,2,4,6,8,9,10,12,14,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 10 8 24 n32X:=AD n32B n32tp (AB _ _) (by decide +kernel)
def n32d6:=F Wd 415 ((U 512 56 [0x15fa3451c8b7]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 7:=by
  have f6:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 5) rfl rfl
  have q6 : L n32T 6 n32d6:=(f6 n32d6 (U 16 128 [0x9999000099909900009990990000800007654333322001100]) (by decide +kernel))
  exact AF n32B q6 (by decide +kernel)
def n33T:=0x7f007f007f007f0
def n33R : List Nat:=[0,1,2,3]
def n33E : List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n33B : Bp n33T n33R n33E:=by decide +kernel
def n33z0 : List SliceD:=[(0xaaaa,4,[2,1,3],false)]
def n33Z : List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : AA n33R n33T n33Z :=
  (show AA n33R n33T n33z0 from zCons (mkMap (m:=0x6241) n6B n6L (by decide +kernel)) (zNil))
def n33C:=(BC (JC 16 5 0x4714412312110))
def n33X:=cutIndex n33Z n33C
def n33t : Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 5 7 9 n33X:=AD n33B n33tp (AB _ _) (by decide +kernel)
def n33d4:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 5:=by
  have f4:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 3) rfl rfl
  have q4 : L n33T 4 n33d4:=(f4 n33d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact AF n33B q4 (by decide +kernel)
def n34T:=0x2bff2a002bff2a
def n34R : List Nat:=[0,1,2,3,4]
def n34E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
theorem n34B : Bp n34T n34R n34E:=by decide +kernel
def n34z0 : List SliceD:=[(0x55555555,5,[3,1,2,4],false),(0xaaaaaaaa,4,[2,3,1,4],true),(0x33333333,5,[2,3,0,4],true),(0xcccccccc,4,[0,3,2,4],false),(0xf0f0f0f,5,[1,3,0,4],true),(0xf0f0f0f0,4,[0,3,1,4],false),(0xff00ff,5,[1,2,4,0],false),(0xffff0000,5,[0,1,2,3],false)]
def n34z1 : List SliceD:=[(0x11111111,4,[3,2,4],false),(0x88888888,3,[2,3,4],false),(0x5050505,4,[3,1,4],false),(0xa0a0a0a0,3,[1,3,4],false),(0xaaaa5555,5,[1,2,3,0],false),(0x3030303,4,[4,0,3],true),(0x30303030,3,[0,3,4],false),(0xff0000,4,[1,2,0],true)]
def n34Z : List SliceD:=(n34z0 ++ n34z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : AA n34R n34T n34Z :=
  (zAppend (show AA n34R n34T n34z0 from zCons (mkMap (m:=0x82640) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x94271) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x94206) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x84612) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x94026) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x84162) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x70539) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x18652) n22B n22L (by decide +kernel)) (zNil))))))))) (show AA n34R n34T n34z1 from zCons (mkMap (m:=0x62400) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x64311) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x62040) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x64131) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86428) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x27004) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x64102) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x10426) n3B n3L (by decide +kernel)) (zNil))))))))))
def n34C:=(IC 16 (BC (JC 128 16 0xf0a0c30b945428a4445080808304102460484080)) (IC 16 (BC (JC 128 16 0x66724487834b92122cae4850e86a62c4e51d0a391b123038)) (BC (JC 64 3 0x11f16345ac1))))
def n34X:=cutIndex n34Z n34C
def n34t : Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[[],[1]],[1,3,5,8,9,10,11,12,13,14,15,16,17,19,21],[0,2,4,6,7,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 35 15 17 n34X:=AD n34B n34tp (AB _ _) (by decide +kernel)
def n34w : Code:=K 31 0x73c91964 512 455 [0xafd19326a1e0de9baf8a3933eb7d1e86b554]
def n34d6:=F Wd 415 (Y n34w 431 512 [0xfab3978347063d59d17674f57674757665abb38d])
def n34x6:=(B n34d6)
def n34d7:=F Wd 415 ((U 512 56 [0x15fa3451c8b7]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 8:=by
  have f6:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 5) rfl rfl
  have q6 : L n34T 6 n34d6:=(f6 n34d6 (U 64 85 [0x1e7de10478411e3c27c210408410278274214514514510514514514214508410410f55654411510454f516504114104515507500000000004000000000000000,0x900c00400400000000b00900a0090175cf3cf3c001000024000444f10644e18544d14042288619018638f3e184f3e080618438f10640534d14044900410410f,0x1b75b39b1046c411b3c37034c33831040c41036c34c335040f14538634610434568510510514514564534524024010414134145040f000386246104345245104,0x930c3c41041000003cb30b4cb24b1042c410b3ca30a48a24a10428410a2ca48a39c70f10410418618f6dc]) (by decide +kernel))
  have e6 : 8 = n34d6.length:=by decide +kernel
  have f7:=S n34cfg (nx:=n34x6) q6 e6 rfl
  have q7 : L n34T 7 n34d7:=(f7 n34d7 (U 64 85 [0x3c440494640612c1a9c06b45405124171a0518560598040012302a9c01802001401c0]) (by decide +kernel))
  exact AF n34B q7 (by decide +kernel)
def n35T:=0x3c603c603c603c6
def n35R : List Nat:=[0,1,2,3]
def n35E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n35B : Bp n35T n35R n35E:=by decide +kernel
def n35z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xf0f,4,[0,3,1],false),(0xff,4,[0,2,1],true)]
def n35Z : List SliceD:=n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : AA n35R n35T n35Z :=
  (show AA n35R n35T n35z0 from zCons (mkMap (m:=0x6420) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x463) n13B n13L (by decide +kernel)) (zNil))))
def n35C:=(BC (JC 32 3 0x4008))
def n35X:=cutIndex n35Z n35C
def n35t : Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[],[1,2,6,7,8,9],[0,3,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 3 6 10 n35X:=AD n35B n35tp (AB _ _) (by decide +kernel)
def n35d5:=F Wd 415 ((U 512 56 [0xa3451c8b7]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 6:=by
  have f5:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 4) rfl rfl
  have q5 : L n35T 5 n35d5:=(f5 n35d5 (U 4 256 [0xaa00aaa00055]) (by decide +kernel))
  exact AF n35B q5 (by decide +kernel)
def n36T:=0xfb2ae000fb2ae
def n36R : List Nat:=[0,1,2,3,4]
def n36E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10),(4,0,16)]
theorem n36B : Bp n36T n36R n36E:=by decide +kernel
def n36z0 : List SliceD:=[(0x55555555,6,[2,1,4,3],false),(0xaaaaaaaa,4,[3,2,1,4],true),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,4,[0,2,4,3],false),(0xf0f0f0f,4,[0,1,4,3],false),(0xff00ff,4,[0,4,1,2],true),(0xff00ff00,5,[0,2,1,4],false),(0xffff,7,[3,1,2,0],true)]
def n36z1 : List SliceD:=[(0x11111111,5,[2,3,4],false),(0x88888888,3,[3,2,4],false),(0xa5a5a5a5,5,[1,0,3,4],false),(0xaa55aa55,6,[1,0,2,4],false),(0xaaaa5555,6,[2,0,1,3],false),(0x5555,5,[2,3,1],false),(0x3030303,3,[0,4,3],false),(0x330033,3,[0,4,2],false)]
def n36z2 : List SliceD:=[(0xcccc3333,6,[0,2,3,1],false),(0xcccc,3,[3,2,0],true),(0xf00ff00f,6,[4,1,0,2],true),(0xf0f,3,[0,1,3],false),(0xff00,4,[0,2,1],false),(0xa500a5,4,[4,1,0],true),(0xa050a05,4,[1,4,0],false),(0x50055005,4,[1,4,2],false)]
def n36Z : List SliceD:=(n36z0 ++ (n36z1 ++ n36z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : AA n36R n36T n36Z :=
  (zAppend (show AA n36R n36T n36z0 from zCons (mkMap (m:=0x68340) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x92471) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x68512) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x40963) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x81462) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x2658) n14B n14L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n36R n36T n36z1 from zCons (mkMap (m:=0x64200) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x63411) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86424) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x84624) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x48364) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x4260) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x40602) n0B n0L (by decide +kernel)) (zNil))))))))) (show AA n36R n36T n36z2 from zCons (mkMap (m:=0x86482) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x2416) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x29946) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1462) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x20747) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x46026) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x46620) n13B n13L (by decide +kernel)) (zNil)))))))))))
def n36C:=(IC 32 (IC 16 (BC (JC 128 16 0x407243431816202c205800b3816602ca0590091012302420480080)) (BC (JC 256 16 0x2878182069586a912111704808509840a09030))) (IC 16 (BC (JC 256 16 0xb0214121694311234146596991411145596891202369a82311604759)) (IC 16 (BC (JC 256 16 0x679146118080453a441120416691471145114159884539386b91856892856202)) (BC (JC 256 15 0x4239856302b8224145441260610261600281441222423a223989223a6591473982473a6491)))))
def n36X:=cutIndex n36Z n36C
def n36t : Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[[]],[1,2,3,5,7,9,12,13,15,16,17,18,19],[0,4,6,8,10,11,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 79 13 19 n36X:=AD n36B n36tp (AB _ _) (by decide +kernel)
def n36w : Code:=K 95 0x7ee4c9e4c64739227e50cac8 512 455 [0xd1c0e04f9792e972b8522610e7d349a09154a6c7e00ea724b64acb4b1075f2477ade8d144b9f8b9a4a56833fa2d0d6907279348e435f]
def n36j : Code:=K 169 0x1fb2331fb22277243f926685371a3b191cdc4725ad0 256 512 [0x1b4e2a19150e371614350a1c473631203f330f3b3e0b184d4a3932413a1f122d2926072c282422051a4c3417250d837f2e2b3d2748460402433c454442401e80004f820301080630100c8138111d13212f4b492309]
def n36g : Index (Nat × Nat):=PX 32 5 1024 204 [0x21094a3173800]
def n36d5:=F Wd 415 (Y n36w 431 512 [0x94d7dc5ec8b712965cd89764e263b2715e])
def n36x5:=(B n36d5)
def n36d6:=F Wd 415 (Y n36w 431 512 [0x17377b17b2a25f953cba8a5face262f6544a781ea74522dcdf314b9dbd8a5ccdec52e7af60bff33ff2f7f95b2e6e0b9fe705ce2714b9bebcc56cb9abd8ad973ab,0x197a2fe56e0b4502d153ca8a7bea296fa897e56ff2cb31ea292fa8a45a8a43ddc52fd6e297cfb8a5d3ee2978f9b14b987d8a5cfdec48b9fe62b65dc4a9736b629,0x1290f712bde8b85a2a168956f45])
def n36x6:=(B n36d6)
def n36d7:=F Wd 415 (Y n36w 431 512 [0x24bf0bff33ee8bde8ad9514c7b9b14b9fe629736b62973898a5cdf314b9de62973ab])
def n36x7:=(B n36d7)
def n36d8:=F Wd 415 ((U 512 56 [0x15fa3451c8b7]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 9:=by
  have f5:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 4) rfl rfl
  have q5 : L n36T 5 n36d5:=(f5 n36d5 (U 128 73 [0xc52983ac0bc9904488e]) (by decide +kernel))
  have e5 : 5 = n36d5.length:=by decide +kernel
  have f6:=S n36cfg (nx:=n36x5) q5 e5 rfl
  have q6 : L n36T 6 n36d6:=(f6 n36d6 (G 127 n36g (Y n36j 79 256 [0xa7b3e9b8629d27707cae23bbcdd5fddbeafafafaf88f17c72cfb8bfcbfd9e509344f66924d1a5324c8a6f6f7425f69ddedf47b7bdbc3423dee3ec813ed2c13ed,0x53a9a4570dc663ffff8ed56654195294d6b400f3726aa53ab975fa9d2d707ce6b40cf0727c43fb9ce1932832a68449bd8efb108c99a692e0d7f807e8efdcd664,0x1884e1240b158885f6dd3dd371eef27eea0dadfa7455d6bb964f4bf77b79456484e1fbbca4637e7014ed84ea4d1dc44861bbd095a12246375267bab70dc276a98,0xd05c7438b1f3c1f9ebc3c72d167cd0e3ce48c8bae4e4f48f939d7cf36b571fcfd9cf0993bc6e5bc6b785303539daf754d54dc4ee5cbafc9e0a0a13d941829dad,0x14f75307fdc1f9f10fe6ef39cee7335406bd0e2c7e064b7c2ef2d72c87cb2175cf7dbed6bcf3d5a5e72cb1d73d725963d781f86b0a6d157f165f6875c721d71d7,0xc564af4bf2fd58a8155cf23235ad79ebaeb58eb9ea1acb1eaf6e3aabac95d5ab3e7ab47f97e696d02757a00cf3b83f3e177f17ff9c5f8bffc4f76fb511dd4da3,0x102911852d9f65504d376aa4452904a276afcbf767d9a73391a8d399a6dc3f83be933a528a4d43ed33ad3334dbff7fcc523852aabdf3adf571ae2b8acab2ae2b,0x1dfa7457e5f9addfa47523183a8ebc23c2d82b23636db6fa9b6ad0ff2fc4630751d784ec80059350f87806000381d51b2a32319a6cdb3af3d5269392a2c5bf7bf,0x1fc1f807c1bec034ff69f3f6717c011fdc3e1e0fd8000e077eb963c87f47c58fd90feb3fe74ff61f0f6b47fe8fc3f0e38f47446f2c77e8e89194df477eaddab7,0x687d94dec79f557c5b6e21b86e1b4ed5f97e6e13a634d629d08c796f036b16db6cfade7466b1ffbfe6c67ce1f888bf0f43f6bd0e640fd516e2f80336c3d77817,0x4514751d58c640f503216b8ae2ba15a144288554534534540aa3f779121ea0ca79c29])) (by decide +kernel))
  have e6 : 48 = n36d6.length:=by decide +kernel
  have f7:=S n36cfg (nx:=n36x6) q6 e6 rfl
  have q7 : L n36T 7 n36d7:=(f7 n36d7 (G 127 n36g (Y n36j 79 256 [0x48cdf230ed84c7d18dec47d3b9f91ad89dc145d57552318cd57aacab2aeb5f3af45e8b22c8ba969ec5d65d2058c8c19184c3b60495b1f99b598faf8b634b138b,0x30a29d4c3732db120971969a0215e67f09c2306f092df4f7c931efef8c8c6307bf4dfdfa2932745762a28b5155a83dfe6feef14d93e2b3170438a8dca71a783,0x16aa0aac1eab4630629d4c3c2d8cbec487566065a68793f957f1837952751514e9eb9eaa2d55d6abc2a2f084215e6785b80951689689689a896897897891a751,0xaef665ece739656ce7386479e51f973d01f6a61020f9087e3fd97aee03f835ebbccadc49926331311a93264c2c49bc262f0848210b1304782a316aa4d512a6aa,0x124c785ecadbd4ef4af5b7adbdeccbd9cffd9ce7391fffff2fffffd9686ffffdd9bffff7defffe1fbef7bfece212e7cf5cf510ab2355b82ecad5d6aeb576abad,0x2498eb9eac61393168eea779c75631833b6cecedb4db26eadf36d69aaf6df1b9bdb19d80eff604c040a81c581fd780f2ce0dc06c0330126498f2128d4d932666,0x3c5bc5bc43c707f1965965a0bcb2cab8e5fd7250625de19dda5965955193d9e99c5bb2dc27e56cfb67db3f835f3f82ef9f6cfb67fb32e739656cb2b6739ce493,0x123d23d69eb4f7b23cff9ff39ce739ca71d1d4ea607798ec0f9920b9943db734fcc779aab737d6e61084742c4cf0857982bcc1085b8711d6f16f16f1c1bdc708e,0x48515e1d696588842ba312bb10a2bc2309048210843a95a958174a17a514a294d94d94f94f954086428c8517b3ad2c31108573625662145d1ee8f70279e8af3d,0x228c8518a31452335ad118c6139316b7d6ec6c4fdc57eec2c5b8bbaeb6efadbe87d0ecec5c38bc3b3310e28ec8c3bd30fb8fd23a92190a3])) (by decide +kernel))
  have e7 : 12 = n36d7.length:=by decide +kernel
  have f8:=S n36cfg (nx:=n36x7) q7 e7 rfl
  have q8 : L n36T 8 n36d8:=(f8 n36d8 (U 128 73 [0x1acd98d1acd98da13ed551acc733663a90eb23a88eae386b300cc680a802c00a602b001c00980]) (by decide +kernel))
  exact AF n36B q8 (by decide +kernel)
def n37T:=0x2bccee002bccee
def n37R : List Nat:=[0,1,2,3,4]
def n37E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,16,20),(3,1,9),(4,0,16)]
theorem n37B : Bp n37T n37R n37E:=by decide +kernel
def n37z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xf0f0f0f,5,[1,4,0,3],true),(0xff00ff,7,[4,1,2,0],true),(0xffff0000,5,[0,1,2,3],false),(0x5050505,4,[1,3,4],false),(0x550055,4,[1,2,4],false),(0xf000f,4,[1,4,0],true),(0xff0000,4,[1,2,0],true)]
def n37Z : List SliceD:=n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : AA n37R n37T n37Z :=
  (show AA n37R n37T n37z0 from zCons (mkMap (m:=0x86420) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x49036) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x20758) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x18652) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x60420) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x40036) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x10426) n3B n3L (by decide +kernel)) (zNil)))))))))
def n37C:=(IC 16 (BC (JC 64 16 0x404702244811464515162450a206645951608e00)) (BC (JC 32 1 0x851)))
def n37X:=cutIndex n37Z n37C
def n37t : Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[],[1,2,3,5,6,7,10,11,14,15,16,17,19,21],[0,4,8,9,12,13,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 17 14 18 n37X:=AD n37B n37tp (AB _ _) (by decide +kernel)
def n37d7:=F Wd 415 ((U 512 56 [0x15fa3451c8b7]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 8:=by
  have f7:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 6) rfl rfl
  have q7 : L n37T 7 n37d7:=(f7 n37d7 (U 32 102 [0x231861010de20a048709a31b0284044b5092018028020e0100c028080]) (by decide +kernel))
  exact AF n37B q7 (by decide +kernel)
def n38T:=0xef0be000ef0be
def n38R : List Nat:=[0,1,2,3,4]
def n38E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,4,20)]
theorem n38B : Bp n38T n38R n38E:=by decide +kernel
def n38z0 : List SliceD:=[(0xffff,6,[3,1,0,2],true)]
def n38Z : List SliceD:=n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok : AA n38R n38T n38Z :=
  (show AA n38R n38T n38z0 from zCons (mkMap (m:=0x2856) n20B n20L (by decide +kernel)) (zNil))
def n38C:=(IC 16 (BC (JC 16 16 0x6414214016b16a16916814714410231211431411461451)) (BC (JC 16 9 0x621631611601221201671661651)))
def n38X:=cutIndex n38Z n38C
def n38t : Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[],[1,2,3,4,5,7,12,13,14,15,17,18,19],[0,6,8,9,10,11,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 25 13 19 n38X:=AD n38B n38tp (AB _ _) (by decide +kernel)
def n38d6:=F Wd 415 ((U 512 56 [0x15fa3451c8b7]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 7:=by
  have f6:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 5) rfl rfl
  have q6 : L n38T 6 n38d6:=(f6 n38d6 (U 32 102 [0x318c6318c631b17b54c631a85290939460f318c670c621358b5242140007]) (by decide +kernel))
  exact AF n38B q6 (by decide +kernel)
def n39T:=0x2ecfe0002ecfe
def n39R : List Nat:=[0,1,2,3,4]
def n39E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
theorem n39B : Bp n39T n39R n39E:=by decide +kernel
def n39z0 : List SliceD:=[(0xaaaaaaaa,4,[3,1,2,4],false),(0x33333333,6,[4,2,0,3],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff,5,[0,3,2,1],true),(0xa0a0a0a,3,[3,1,4],false),(0xaaaa5555,6,[1,2,3,0],false),(0x3333,4,[0,2,3],false)]
def n39z1 : List SliceD:=[(0xf000f,3,[0,1,4],false)]
def n39Z : List SliceD:=(n39z0 ++ n39z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : AA n39R n39T n39Z :=
  (zAppend (show AA n39R n39T n39z0 from zCons (mkMap (m:=0x83641) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x38507) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x4683) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x63041) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86428) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zNil))))))))) (show AA n39R n39T n39z1 from zCons (mkMap (m:=0x60042) n0B n0L (by decide +kernel)) (zNil)))
def n39C:=(BC (JC 128 9 0x4040c1a84985040038))
def n39X:=cutIndex n39Z n39C
def n39t : Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[],[1,2,3,4,5,6,7,10,11,13,14,15,17],[0,8,9,12,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 9 13 19 n39X:=AD n39B n39tp (AB _ _) (by decide +kernel)
def n39d6:=F Wd 415 ((U 512 56 [0x15fa3451c8b7]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 7:=by
  have f6:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 5) rfl rfl
  have q6 : L n39T 6 n39d6:=(f6 n39d6 (U 16 128 [0x7777777742827777040004020002666615141312100010]) (by decide +kernel))
  exact AF n39B q6 (by decide +kernel)
def n40T:=0xbccce000bccce
def n40R : List Nat:=[0,1,2,3,4]
def n40E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
theorem n40B : Bp n40T n40R n40E:=by decide +kernel
def n40z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false)]
def n40Z : List SliceD:=n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : AA n40R n40T n40Z :=
  (show AA n40R n40T n40z0 from zCons (mkMap (m:=0x86420) n26B n26L (by decide +kernel)) (zNil))
def n40C:=(BC (JC 16 4 0x4714610451))
def n40X:=cutIndex n40Z n40C
def n40t : Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[],[1,2,3,6,7,10,11,14,15,16,17,19],[0,4,5,8,9,12,13,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 4 12 20 n40X:=AD n40B n40tp (AB _ _) (by decide +kernel)
def n40d5:=F Wd 415 ((U 512 56 [0x15fa3451c8b7]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 6:=by
  have f5:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 4) rfl rfl
  have q5 : L n40T 5 n40d5:=(f5 n40d5 (U 4 256 [0x38055]) (by decide +kernel))
  exact AF n40B q5 (by decide +kernel)
def n41T:=0xfaaae000faaae
def n41R : List Nat:=[0,1,2,3,4]
def n41E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10),(4,0,16)]
theorem n41B : Bp n41T n41R n41E:=by decide +kernel
def n41z0 : List SliceD:=[(0xa5a5a5a5,5,[1,0,3,4],false)]
def n41Z : List SliceD:=n41z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : AA n41R n41T n41Z :=
  (show AA n41R n41T n41z0 from zCons (mkMap (m:=0x86424) n27B n27L (by decide +kernel)) (zNil))
def n41C:=(BC (JC 16 1 0x451))
def n41X:=cutIndex n41Z n41C
def n41t : Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[],[1,2,3,5,7,9,11,13,15,16,17,18,19],[0,4,6,8,10,12,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 1 13 19 n41X:=AD n41B n41tp (AB _ _) (by decide +kernel)
def n41d4:=F Wd 415 ((U 512 56 [0x15fa3451c8b7]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 5:=by
  have f4:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 3) rfl rfl
  have q4 : L n41T 4 n41d4:=(f4 n41d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n41B q4 (by decide +kernel)
def n42T:=0x555f7fff444ccecc
def n42R : List Nat:=[0,1,2,3,4,5]
def n42E : List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,9,13),(3,1,9),(4,7,23),(5,0,32)]
theorem n42B : Bp n42T n42R n42E:=by decide +kernel
def n42z0 : List SliceD:=[(0xaaaaaaaaaaaaaaaa,9,[1,5,3,2,4],false),(0x3333333333333333,6,[4,0,3,2,5],false),(0xcccccccccccccccc,6,[2,3,5,4,0],true),(0xf0f0f0f0f0f0f0f,5,[4,1,0,3,5],true),(0xf0f0f0f0f0f0f0f0,6,[1,5,3,4,0],false),(0xff00ff00ff00ff00,8,[4,2,1,5,0],true),(0xffff0000ffff,7,[1,0,3,2,5],true),(0xffffffff,6,[4,0,3,2,1],false)]
def n42z1 : List SliceD:=[(0xffffffff00000000,6,[2,3,1,4,0],true),(0x9999999999999999,8,[4,2,3,0,5],true),(0x2222222222222222,5,[5,3,2,4],false),(0x8888888888888888,5,[2,3,5,4],true),(0xa5a5a5a5a5a5a5a5,6,[1,5,3,4,0],false),(0xa0a0a0a0a0a0a0a,4,[1,3,5,4],true),(0xa0a0a0a0a0a0a0a0,5,[3,1,5,4],false),(0xaa00aa00aa00aa00,5,[2,1,5,4],false)]
def n42z2 : List SliceD:=[(0xaaaa0000aaaa,6,[1,3,2,5],true),(0xaaaaaaaa55555555,8,[4,2,3,0,1],true),(0xaaaaaaaa,5,[1,3,2,4],false),(0xaaaaaaaa00000000,5,[2,3,1,4],true),(0xc3c3c3c3c3c3c3c3,9,[4,3,1,5,0],true),(0x303030303030303,4,[4,0,3,5],true),(0xcc33cc33cc33cc33,8,[4,1,2,0,5],true),(0x3300330033003300,4,[4,0,2,5],false)]
def n42z3 : List SliceD:=[(0xcccc3333cccc3333,7,[2,3,1,0,5],true),(0xcccccccc33333333,7,[2,0,3,4,1],false),(0xcccccccc00000000,5,[3,4,2,0],true),(0xf00ff00ff00ff00f,6,[4,1,0,2,5],true),(0xf000f000f000f00,4,[1,0,5,4],true),(0xf000f000f000f000,5,[1,5,4,0],false),(0xf0f00f0ff0f00f0f,5,[2,3,1,5,0],true),(0xf0f00000f0f0,5,[1,0,3,5],true)]
def n42z4 : List SliceD:=[(0xf0f0f0f00f0f0f0f,9,[4,3,2,1,0],true),(0xf0f0f0f,4,[4,0,3,1],true),(0xff000000ff00,6,[1,0,2,5],true),(0xff00ff0000ff00ff,8,[4,3,2,0,1],true),(0xff00ff00,4,[4,0,2,1],false),(0xffff00000000ffff,7,[2,3,4,0,1],true),(0x202020202020202,3,[5,3,4],false),(0x8888888800000000,4,[3,4,2],true)]
def n42z5 : List SliceD:=[(0xa000a000a000a000,4,[1,5,4],false),(0xa0a00000a0a0,4,[1,3,5],true),(0xa0a0a0a,3,[1,3,4],false),(0xaa000000aa00,4,[1,5,2],true),(0x300030003000300,3,[5,0,4],false),(0xf0000000f000,4,[1,0,5],true),(0xf000f00,3,[1,0,4],false),(0x9090909090909090,5,[3,0,4,5],false)]
def n42z6 : List SliceD:=[(0x9900990099009900,5,[2,0,4,5],false),(0x999900009999,5,[0,2,3,5],true),(0xa0a0a0a050505050,5,[3,0,4,1],false),(0xaa00aa0055005500,5,[2,0,4,1],false),(0xaaaa00005555,5,[0,2,3,1],true),(0x8282828282828282,7,[5,1,3,4],false),(0xc300c300c300c300,6,[4,1,5,0],true),(0xc3c30000c3c3,6,[1,0,3,5],true)]
def n42z7 : List SliceD:=[(0xc3c3c3c300000000,5,[3,4,1,0],true),(0x8822882288228822,7,[5,1,2,4],false),(0xc030c030c030c030,5,[1,5,4,0],false),(0xcc330000cc33,5,[1,0,2,5],true),(0xcc33cc3300000000,5,[2,4,1,0],true),(0xc0c03030c0c0303,5,[1,0,3,5],true),(0xcc003300cc003300,5,[2,1,5,0],true),(0xcccc3333,6,[0,3,2,1],false)]
def n42z8 : List SliceD:=[(0xcc00cc0033003300,4,[2,0,4,1],false),(0xcccc00003333,4,[2,0,3,1],true),(0xf00f0000f00f,5,[1,0,2,5],true),(0x3030030330300303,4,[2,0,3,5],false),(0xf0f00f0f,4,[2,0,3,1],false),(0xa0a0a0a00a0a0a0a,7,[1,2,3,4],false),(0xc0c0c0c00c0c0c0c,5,[3,4,2,0],true),(0xf000f0000f000f00,6,[4,1,2,0],true)]
def n42z9 : List SliceD:=[(0xf0f000000f0f,6,[1,0,3,2],true),(0xaa00aa0000aa00aa,7,[1,3,2,4],false),(0xf000f00000f000f0,5,[1,3,4,0],false),(0xff00000000ff,5,[1,0,2,3],true),(0x3333000000003333,6,[0,3,2,4],false),(0xf0f000000000f0f,5,[4,0,3,1],true),(0xff0000000000ff00,5,[2,4,1,0],true)]
def n42Z : List SliceD:=(((n42z0 ++ n42z1) ++ (n42z2 ++ (n42z3 ++ n42z4))) ++ ((n42z5 ++ n42z6) ++ (n42z7 ++ (n42z8 ++ n42z9))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : AA n42R n42T n42Z :=
  (zAppend (zAppend (zAppend (show AA n42R n42T n42z0 from zCons (mkMap (m:=0x4a6821) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0xb37805) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x79421b) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0xa29047) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x48612a) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x82146b) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0xa07935) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x378b5) n21B n21L (by decide +kernel)) (zNil))))))))) (show AA n42R n42T n42z1 from zCons (mkMap (m:=0x19427b) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0xa27599) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x284601) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x794211) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x486a2a) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x694031) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x783151) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x681341) n5B n5L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n42R n42T n42z2 from zCons (mkMap (m:=0x805731) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x9275a9) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x84621) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x194271) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x82566b) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x827005) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0xa25759) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x931605) n18B n18L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n42R n42T n42z3 from zCons (mkMap (m:=0xa74279) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0xb873b5) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x142719) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0xa29957) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x691034) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x461128) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x82526b) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x807135) n26B n26L (by decide +kernel)) (zNil))))))))) (show AA n42R n42T n42z4 from zCons (mkMap (m:=0x62568b) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x27085) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x801735) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x5257a9) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x31695) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x7742a9) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x264001) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x142711) n3B n3L (by decide +kernel)) (zNil)))))))))))) (zAppend (zAppend (show AA n42R n42T n42z5 from zCons (mkMap (m:=0x461121) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x605131) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x64021) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x401731) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x261004) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x601135) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x61024) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x963155) n27B n27L (by decide +kernel)) (zNil))))))))) (show AA n42R n42T n42z6 from zCons (mkMap (m:=0x961355) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x807533) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x563195) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x561395) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x307583) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x286441) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x621449) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x807335) n31B n31L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n42R n42T n42z7 from zCons (mkMap (m:=0x142779) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x284641) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x462128) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x803735) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x147279) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x827025) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x641249) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x95693) n20B n20L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n42R n42T n42z8 from zCons (mkMap (m:=0x961395) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x807285) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x807735) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x937305) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x37395) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x486421) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x742719) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x621649) n29B n29L (by decide +kernel)) (zNil))))))))) (show AA n42R n42T n42z9 from zCons (mkMap (m:=0x807835) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x484621) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x464128) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x808735) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x995603) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x227085) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x441269) n27B n27L (by decide +kernel)) (zNil))))))))))))
def n42C:=(IC 288 (IC 144 (IC 64 (IC 32 (IC 16 (BC (JC 256 16 0x40b187b186b185b184b122b123b121b120b1b047b146b145b144b160b167b1)) (BC (JC 256 16 0x208070100883b182b181b180b18bb18ab189b188b142b143b141b1))) (IC 16 (BC (JC 512 16 0xd42811110141200118743208038186c0f050)) (BC (JC 1024 16 0x7e0c006110296000614018a1008e0063401230048801210048001820060401)))) (IC 32 (IC 16 (BC (JC 1024 16 0x6a025a409461450021982141942224c15c115b12246485194a1d04044500f9)) (BC (JC 1024 16 0x23465a111942704646560560e08c0c511198e0d02a0906a0e48cc1))) (IC 16 (BC (JC 1024 16 0x4c19029501786410d19690c5aa414046520af440c9a8316a440c98190b25a2a99002)) (IC 16 (BC (JC 512 16 0x6018ee190628c31342e08c12400920440522025981350403cc2c6505c34d10b2)) (BC (JC 1024 16 0x42045858242894a681a41261606e918096402511900a810c504a1a4414690081b1600094840104f8)))))) (IC 64 (IC 32 (IC 16 (BC (JC 1024 16 0x8f0c6383140046c9883241405f0a64346a40a4412c91031660c485b1a16840982418b4a628c1)) (BC (JC 512 16 0x46d8c3467810431aa208d310c5846360891a6980c4465a5428a89b28064d4902ca9a22348bf1))) (IC 16 (BC (JC 512 16 0x61dca0164b0809921600130108091022d6c8a26b50b0c4502531431478cd7410c98b7306c9)) (BC (JC 1024 16 0x6a0858871630c5a031874668a3c32690462a151a4604622151a44458e915123a8588469a5a102411a58669)))) (IC 32 (IC 16 (BC (JC 1024 16 0x448e51101880c580234058228028a600090e39aa202c88db1621e506396840634319a181b9)) (BC (JC 1024 16 0x6a28481196a0460031697e5a66126104c1400c62519610069600b28a4651db18b46538))) (IC 16 (BC (JC 1024 16 0x84852c901a83245462c915191a400060d196a10604c1961a04410510217a198844651519)) (IC 16 (BC (JC 1024 16 0x81465ac31864344860ae44009a911428e5a0f9464746a21a83246245a439458e51a39aa642890d11)) (BC (JC 512 16 0x6088b0b044a990824d4803246fc90b0685920445b12394905258a234288a2b14001201c6ae16350b031a))))))) (IC 144 (IC 64 (IC 32 (IC 16 (BC (JC 1024 16 0x4021009ac29423e510a18b326298d12781a82985862c9a429680a6248cc269680aa0085842ca1a14b2)) (BC (JC 1024 16 0x469860614b2ab852caa214b2858e2ca16311a85632ca1580b2856b2ca15a0b267854699e14b244166161d1a44264850002))) (IC 16 (BC (JC 1024 16 0x9229e051a64406990cb2414669d051a406a00918a1201c5a900026b40591ad02858446a12151a88325a59102)) (BC (JC 1024 16 0x858346a0e151a863069a0d1a8046588662850d018f32630c9657e58641459c58d11667e60c31)))) (IC 32 (IC 16 (BC (JC 1024 16 0x841192946405aa49ab23469a228324246505a8a24610518998a325a505024616606151a617a5a899)) (BC (JC 512 16 0x4350d240c6aa085648849816801344080a91a484d2418d64c342c6a91a4250102328180193496509834d00b2))) (IC 16 (BC (JC 1024 16 0x466e50831446e5818642629058db9ae8600aa98c32a6402cac48802b12300a9a0cb2b3232c9c861404d8)) (IC 16 (BC (JC 1024 16 0x6298489f920985a879429850261204098aaa1802430c5a241206e48db946905124144425a019)) (BC (JC 1024 16 0x6340480c16a7e5a58d02612048608026a166088402aa6328ac08d1aaa830caba0c32a5832ca0845412ca29a032)))))) (IC 64 (IC 32 (IC 16 (BC (JC 512 16 0xa16865343258d92c2c9a48159327e6160d65448c12858859226c508b304c986422d534546a9a2964424002)) (BC (JC 256 16 0x63d16444ca2044ca68d16068d2aa60ca60c943c967d164d16460d260d16bd140c92021026ac9))) (IC 16 (BC (JC 1024 16 0x206a009a8800268690aa25acc2896430a258cc2896030a89a0ca89647ea186b7e581851260612098580826232480c9)) (BC (JC 1024 16 0xab2328aac84b26a2100901b9a885469a08402216800a30208a00a288002602048e3402228d00a348002208d009d8)))) (IC 32 (IC 16 (BC (JC 512 16 0x8408c184612002500118c840946046910544d282a28d210110c680a3884048dc943dca311a8885a805470ab2)) (BC (JC 512 16 0xa469815234a899b9246a16923813491a890c924314028a210151c2c6aa58d4552c8a2a34559119248638050e11))) (IC 16 (BC (JC 1024 16 0x226a00a298912649258881a92046a198c82a66b289a4c94062691a4ca866344ab6083264726cc8402677e595c9)) (IC 16 (BC (JC 1024 16 0x8e8a00a2063904f06a006cda002b24646a9a2cb2680048da8a28a220088a280243226348802a640469a88802)) (BC (JC 16 2 0x8a18a8e2))))))))
def n42X:=cutIndex n42Z n42C
def n42t : Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[[],[4,3,2,1,2,3,4]],[2,3,6,7,9,10,11,14,15,18,19,22,26,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,48,49,50,51,52,54,56,58,60,62],[0,1,4,5,8,12,13,16,17,20,21,23,24,25,27,28,29,31,47,53,55,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 562 39 25 n42X:=AD n42B n42tp (AB _ _) (by decide +kernel)
def n42w : Code:=K 129 0x1fba34c5a9c1e172c8afc4d27262d29a4 512 455 [0x1a1801868b56cdcf18ab6c1d0b458250ab5587f319c289afd2b7f199fd0698b8d0c35963b04d1d7f30de67626f71077090ab90bf506263216606c130d22a06b3e634ccd594722de8d14]
def n42h : Code:=K 1125 0x1fef1247ec88fc99393279264f264c9e472c2d705db93219bc4c9c936dc364c6df9327264f264e4c9f264e4c9e4c9c991bf9327264f264e4c9f264e4c9e4c9c993e4c9c993c9939327f264e4c9e4c993c9939327c99327264ff8929d327246db0c36d939327c4c89fb85e1c98d656429fb72646f264e4c8df26327264f9327139326f2632aa1cf4954e4b93254 1024 409 [0x1ec7ade6779dc76dda765d073dce735bb6e5b76d5b36bdae6b5ac6a1a7699a36859f6799d6719b6699964d92645733a58f6318b615836057a5e5765c16e5ad665895d5554e5113b4e9394e1374d9354d1324b5294811a4651845d1043504400fc3e0ea3a0e6390e3364c8308c02e0b52a0a426496254931f47c1cc6518c3a05a2986e1483205811ff7f9fd7f1f37b5ea791dd731cb719c56e1a0655946418e5f97c5b56c5a969565535354c52946509404bd244891444507419023f4ba2ac8b228350b4190022c8a9f77d5d8755d1729c265d8a5ed755913e4f52a49d1c449083bcde314b225c891e1e06f9a965978595494fcf6370d52c06903d805483433cc700982158215814f4a1213d0d829c8f0ec3746c5b0f428100121de06894ee2405f170bd018720419862567571584ad2542ce52dca12487013961358d2344ca0d8320301d0f87f2fca32a80d14831751a547d162b8a0210390e1501647b3e8ed304147edfa78de108823080241500402dd771dc470dc16d9b46c91e00db1689845f5715a15e56d4550d013c8e136cd3319ab1b4912388c19c620aa207a1e774dc8701bf6f5bc5c92e43cfe388d7340ad26c791d87505c1389e22836017d9b056956474fb37c98374c32948520c6852c9d174290f00e0062f8b887070261f84c794eb20809454071aa2b5dcf932c811086455d23431053c0bb1ac4609c2c1241e,0x13c30060b93c45e2782b1e8550942e8c21d84ddf5d0b41046f725ba6917f5bd4851d3c4390a424ff368c427c9c2206e068158c61a84a107c5f07a5e26a98d57d514c12c504f72cc6c3d4c92a42f1621c1c46644e0840c4a07cac3b0940147439c538c8b6499f47598758d334c4d42f8482004b1684718045620ce334bc23486111542989a028433cc1b0fc4d045d2144cc15d862bca20ccb114061380088b62889a2488e2187e1e8661885e168561183e0e82e0a8260780e02801f97e1f27bdee]
def n42j : Code:=K 1317 0x1fed30d89e4f793272640f7f264e4c9e4c9c993e4c9c993c9939327e4c9c993c9939327c9939327264fe4c9c993c9939327c9939327264f9327264f24c8fe4c9932707f247c9939270f32723ae21bf264e49c98e4c752a554fb1f2632627bb20bb932277c993932793193e4c9c993c4c9f264e27263d86daa32725a33cb247f726392499d9388f647b93217c9939327264fe4c64c9b464d53917aa998ad9392772639266c4 2048 372 [0xba16f4205cfc1d82efbdefbc83b84805f1301700807740c894cc18909e0fadb1672b8560959252163945b8a11241c0271611ac348688ca06c0c818e0cc15812ff5f6bd02fc3d80c0de28f02dbf15579af0825b81738d29d435612c8f8e9b7c458570a01080e41c5ec2a03e8768c1b8c1c82a8200460100a1fb3f478cf0e021c021c1600b3ae71ce21c33826d8da1b2b944780186d362688c217d2e25a0af15b28a50c808f21c236c698c6122238460670c40a9101e83ce74ce41c037e6f4de17225c43c7f0e21ae3405689b0f21d83a81702689d1120d4027d8d815a2ac4747d8df1ba30c528851061a309606bfb7d2f514b13a17414de304d72eec84a03e2b02603c01c00517a2ec1f80eff9e51d77804100900e4543522b2ee3e4120271962042115724643082dc30c80f4240f01761ac2303003184f06dfbbe02e6e9dd20fc1242a0531016dee0dfabeb7747885e05d7544f02b07e01af8dd72e82d00e041460875099df3926e8d217fb8f6e82c96f29051c9e10e2144247f8da18827c4e0880dc0680aa31434849081f13e07a4f11aa31a57ca8930259842ec1411ee2cc7a8c91520bee206c226822fc5e5bb687038858b8419881894bd378aefdde1d88c80f5c80e8014fa1d6b9839ef95dc24d6e03fdda30e58c999311a82f830045bf8620238ce19a2f046886089824aa0a613402ae2843b782d879811c0f75866057,0x1e8289d230c2bc515f30456ec588500c36e45e84db9a1480403345a8a1132244468850fa1e4328610ba1642a84507a0ebdb724b9db403a82d0520940e80d012003f27e0f91ef3dc7b0f59e63bc770ed9da3b2740e79ce39a6ecdc9b736a6ccd79ae35a6b0d41a734c68cd099f33c674ce19b334664c999232263cc618b30a60cc097a2f25d8b816e2d6598b115d2aa538a213b2744e49c13726c4d49a13225a4a49011a2324608b91021a410800fc1f03a8740e61c838c6c8c81843005c0b51502904c89612a24c3e87c0e61943183a02c8a50da14418815021ff3fc7f4fe1f33da7a8f21dd39872ce31c5370680ca994320638bf17c2da5b0b51692b254ca694c294518a114025e4909111422241c831021fa2e85588b1140d4168190008b1151f73ea760ea9d1394708cb98a2f65d4b213e27a4a89391c224420778de18a2c84b8890f0780df1a932c5e0b2db52924fc7b0dc1aa2c03480fc00600a9034c237e6f3dd419e31c010280377acc1056042036e885ac02580a79282423d06c0a711e0ec1b812c117b88d85b]
def n42g : Index (Nat × Nat):=PX 512 96 262144 113 [0xe1f8f67b299e8461e0683438060e0944a240f86c7e1b299bc944a103803e7e5608c9e4f1608d001f0fa00383f1187c36260e1503e1c29090a81c0e2f446873f07090481206c461c121507a27120944a1c118fc36232a954462c0d81836244c2617a1c391c83e1d1e8f4582c2c8b0964b0306ca65a74ba500234388c9a4d3f9fdc020562b03a1f0e07cde6fd5eac3e271387c461b2994d0e873f1f85028110896cb62a06c381b291487e3f40200401b0d88036540d8704c26703807c3e2a1500c061389c48240e8744a255eaf43e1f0e07046230d86c4020]
def n42m:=MX 562 1106 1024 204 [0x8c80601806018068c82008020080200802006e320180601806018068c82308c2308c2308c238c81d0741d0763206c1b06c1b06c1b06e320701c0701c072322f4bd2f63207c1f07c1f8c8bd2f4bd2f4bd2f4bd2f63208c2308c2308c238c8bd2f4bd2f4bd2f4bd8c8bd2f4bd2f63206c1b06c1b06c1b8c8bd2f4bd2f4bd2f6320701c0701c8c8bd2f4bd2f4bd8c81f07e3207c1f07e3208c2308c2308e320701c072320701c8c81b06c1b06c1b8c82308e3206c1b06c1b8c82308c2308e3206c1b8c8200823208c2308e3206c1b06e32080200823208020080208c82008020080208c8200802008020080200823208020080200802008232080200802008020,0x1501b8c852148528c8e0380e08c81d0741d0741d0741d8c82609a3209024092320701b8c8e0382320802006e3209c2709c278c8200802006e320801b06c1b8c81f07c1f07c1f07c1f8c825094258c83e0fa320982609a32150548c81f07c1f07c1f07e320701c0701c0701c07232018068c82709c278c81d0741d0741d07632080200802006e3209c278c8240923206c1b06c1b06c1b06c1b8c82308c2308c2308c2308e320741d8c81c0701c0701c07232094258c806018068c820080200802006e3207c1f07c1f07e320741d0741d07632018060180601806018068c8bd2f63201806018068c82008020080200801b8c8060180601806018068c81d0741d,0x7c1f07c1d8c9ab6adab8c88721e321f87e8c8280a2320701b0701b8c8e038020380e08c854150548c8230782308c238c81b06c1b0801b8c820380e08c81b080208c81b06c208c81f0741d07632088228c8250942509632148521485214a32380e0080e08c8b62da3209024090248c81b15232098260982609a3206c2006e320801b06c1b06e3206c2006c1b8c81b0723207c1f07c1f07632148528c820380e0080e038232080e038020382320fc3f8c81b06c1b082320801b06e32200808c81b0823206c5406e320f83e0fa3207c1d0741d0763206c1c06e32380e0380e03823206c2006c1b06e320801b8c8e0380e03823214852148528c8260982609a32,0x8c87f1fe3206c1b08e3220080202320fc3f0fe321501b152320801b08232080e08c8ac2b2326adab6adab8c82415054092320782308c238c8230782308e3207c1f0763207c1d8c81f0741d8c81f0701c8c81b1501b06e321bc6f8c81f072326adab8c81f07c278c8e0380208c82308c23202320a0280a0288c8220882208a3209c1f8c81b06c5406e320801b0801b8c81b06c2006e3206c1c06c1b8c8e0080e08c82707c1f8c81c06c1c8c85406c1b8c8e0080e0382321bc6f1be320882208a3207c2707e3209c1f07c1f8c85406c5406e3206c200801b8c81c06c1b8c81f09e320701b06c1b8c81c070bd8c85314e320a0280a23206c238c820380e008232,0x741f8c81b08c1b8c81c1fa32120488c88708e322f41c8c8b62d8b68c81c0707e8c855154558c81b092320782308e32070238c81f2001f8c81d07c1f8c8270f632150248c84d1344d8c81c09632094248c81b06c248c83f08e320fc1c072320801c0723206c1b07232154558c82306e323a4e93a632070bd8c898262320b0238c82c08c238c823078238c81c0941c8c82406e320181b8c8721ca320f43d8c81d07e3208c23202320b0598c81b06c548c8531e8538c84b12e320b02c8c81b08c238c81c1501c8c81b01a32168538c8e93a63221c2321e3208c878c823202321c8721ca3207c1d07e320701f072321344d8c8bd0701c8c82406c1b8c81b0181b,0x8c87e07232078238c80d036320941c8c806072321bc538c84a12a3206c3f8c8240963206c1f8c8232b23213c4f8c8e0082321f81f8c81f2023208c2c8c81f08e322001f8c854072320fc1c8c82606e32070548c82414a320701f8c824150548c8290a4298c854150248c81d]
def n42a : Code:=K 513 0x1ffc993164e68d27c64c6714fc92a5c8ba64b27a4f88e8b26f14c70ff263254f11ae4a5724e5d1934f9319394a5fc8d91f260f924dc993c9327ce18dc987c5470 2048 372 [0x665cab8cb13e043005481a5e419e0080e8c7d586082b06f01a0852088fc617c75691bc541002deabc539b4770900bf82c2e09805013c086a8b816db4ae87cd38605f8a3c343a4060aad53a9425e84c506975505503647f4fe33c5d73ca80fa0f63b460e9dc4a0fae300410e0970e80b0e58388f02c007a934f5bd0db9bf0ce13bec080a589dce23802eeb1cac132e104abc42b011e8dcd1984f28eb0d57a2dd88201201c3f1151f232c40842b7c1902403d0a612718dbf1739eee2e77ccc09c135fbbd63c42f5b813c2001201f0560bb57defb865d05a04107e1640369cc997c0a08f7167a1b0f608bf23d4648a905e1b359de7d299d11965d4381c433058b7996f2a635be407ae8dc1b7240c4a005cf83b02a66ecd41d3450e724c1fc3d047d4da8f3ae47b9a620670cd17823443044d5d720aa0a6134028218f3023a44288cc0ae1485e8b6cb4748c30af1440ceff822bd82c4308080a1a5f4481c09b6e8b985a]
def n42d4:=F Wd 415 ((U 512 56 [0xcc57eaceed0662bf56692df3f98afadce062]).take 16)
def n42x4:=(B n42d4)
def n42d5_0:=F Wd 415 (Y n42w 431 512 [0x1981de3f3d052d5e73a0593cf414b179ce8160f3d052bde7a0a57385dd7a0a93c2cebd052cdc28eb9b0104dd7ad60d3c20eb9b4f8202bae6c0b279cd8160e017,0xe08e9d7a8ac11cbaf0ac7f0679bac1a7cf4ac7cb1a0ae68d894f0a93f067a549ffcd77834f9cd048f79eb54f293cf560d3e83515cd83f9a36242875cd80840eb,0x1303ae6faf6f9b3d705390ec4fc19cd048c79cd7c491ec6b9b1de3f39d62c9e73ac583ce75a351b962bd652cdca8ebd6a9e5375ceb474f28bae6c2493911d73a8,0x19b0122dd7357e1219d737a20908eb96ec240bae6afc2e3d7360c7cf2eb9b216e539b0902e8f5cd1b1200ae75247b1eb9a08c4eb9a4105391427e0dbebc284fc1,0x75a7ef9b01afe5baeffd6bf1c19cd94a67a7ae6c049075cd0f048f75cd8091ceb])
def n42d5_1:=F Wd 415 (Y n42w 431 512 [0x24bd0563f27ae68778fcf514b579cea164f3d452c5e73a8583cf514af79ea295cf3cd8a93e72f10f4462bf96c3b13f0579b9527ce6621cbc43d9187923b5834f,0x19cd81e6f39b03c5e73310e5e343bde72ddbe6888d8ce68d8bb5e7aafec6a76489c3b9cd5f8d679eabf4d279ceabed179cb76329e736b2f7cd5f84fce6c0be7,0x1947f237cb77d7be6f8e1cdb9edf369cf7cda4bcfe6c9dbff343e74ffcd93871396ec873ce5bb216f39b010f57])
def n42d5:=(n42d5_0 ++ n42d5_1)
def n42x5:=(I 64 (B n42d5_0) (B n42d5_1))
def n42d6_0:=F Wd 415 (Y n42w 431 512 [0x3aafc6bbffaafc8129eb01229e7af44120de79bb0900f3d4131f3c31a1ea4104c73d41235ea33d602093809d7231866e365f364e5c14e6c048d79cd1464c6017,0x6c0eca7a0a2a082dd7360a204badb828a820875cdc6c1fcde887ad3e2880aeb918c3371b0100dd7adaf43d69ef2fd653e3fd6aee1cd5f97eabf437aff55f8eff,0x19b03b29ea28adf9e828a821675eb051055d7ac1441375eb051045d7360a29ea28b067aca2a7cf4144177083af582881eeb9b03b29e828a820e75cd828818eb9,0x1828830eb998c32f1876470eb43c392381e94f8732021e9118afe5b81dffa0afc4a7a1d05131f39828adf9e8288c0f3981ddf3851931ce60765fe1456fd442eeb,0x75])
def n42d6_1:=F Wd 415 (Y n42w 431 512 [0xe144c7fe94458d06a2b9c8d83f9cbf28a7363b247cf078a2a89457ac17ea363442875cb765f3607829cd8091e2375ceb01085d73ac053d4513187dd7ac1441b7,0x1293e7343b2c19cd8eca9f39b01279e7a8a24dbcf51448f79cd80b8f9cd808f2f39a28bfd68a9f6fce68764c739b1d91633d451149e783c517f85160ffa5153ff,0xae7de5f97e47e1cbf03d3a22fcdc68d14f41458fcf3628b0679b9454f9e6e5123e79b94458cf362886ef415ec8b8787ac462fd46c6bf9a1e1dff36027ca7a0a,0x339a1fa263223af50fa26321baf537e898c84ebd9f45fad61e898c7ceb9d6021d3af5828872eb9a2898c70eb978c3b23a2bf96e877fea2bf121bbaf55f944367,0x196ecafe6c8129cd9448f])
def n42d6_2:=F Wd 415 (Y n42w 431 512 [0x1a32632c57a87ac1453d45131e5375cd8288a4eb9b03bfe7514645175cd81d9141d7360a2273af582889aebd4513192dd7363b223baf5cdeca2233ae73ec04447,0x1047979cd8eef9d68c91ec6b9b03b22dbaf58411feabf288b0eb998c32f18764765f36406fd64475fcb763bff595f894f5a263e736515bf3d651181e7363bbe75,0x87acf5c5fa87b46fd4830f7bf4386361af5fcd0f0eff9d652f7e7e68be7568d1ff343e253981ddf3851909f39a1d960ce75a32a7ce687c127de73a824e3ce6c,0x3343c3d4822bf9867514653982884f9cd145836faf414427cf5145826075cd8288beeb9d4519179d7a63451175d7391b07fb22f0ccc61d7d78758de8734df])
def n42d6_3:=F Wd 415 (Y n42w 431 512 [0x19b3beeff9b03e3fcd809f247af51b1afe6c04f94e6c05c78057343b233bae751446675eb9bd1446475cea3f9d4514f5145833d68a9ec7af51446275ce7d80adf,0xcbe6c111feabf28b8f5cb76023cbae6c1447775cd81d91d9d79b82bf9b03b23abae741447475ceb011cdd7ae30511c9d7360a3fe6c10247175cd9077afe5bb2f,0x12a7ae5bb01279d7ac1449d75cd80926ebd60a2483ae6c048f75cd80918ebd60a245bae5bb01225d7aafca2433ae5bb07faf4451211d7360ff37651205d72dd,0xe48e87ad3e1cd8087ac462bf96e877fea2bf12c15eb05129dd7360a2533ae751464a375ea28944eb998c32f1876470e48ecbf594fdf36406bf96ec77feb2bf1,0x1978c3b23875a1e1])
def n42d6_4:=F Wd 415 (Y n42w 431 512 [0x66c0ecb1f5eb0512d5d786360a5a3af582966eb9d602593af5828962eb9d602583af582895eebd60a2573af3705149eb978c0f488c57f2dc0ec84f5ccc68a2c1,0x672dd81f19eb05335e7ac14cc79cd83fcdd94ca79ceb597be755f9fcd86f8fe5bb0e303396ecbe6c0fbe6c111feabf289f9ea222988f39d6061bcf582980e4b,0xd91a71fcb76347f9b0405ff9abf29dce5bb0371e7ac14db79ceabf1aef3d57e5359e7ad4de069bce75111feabf7ebd114d179ceb3671fcd81e0f4739b0df0cf7,0x1ff581e6ffeb03c5ffcdd0f5111b1ff51b176bffaf44395ea72dd81c6f396ec0e279cb760703ce6afcfe5b86710f0ca3f4396ebae1cdacb87357e5f36746f9,0x1d662e3bffeb5978ff7])
def n42d6_5:=F Wd 415 ((U 512 56 [0xd1652bf449b68b295fa34d74598afd1a69a2cc57e8933d1662bf469968b315fa34bf4598afd1a5d14d0e53195fa343b4394c657e8d0bd0e62bf338a401c8b7,0xd2652f3a4ca5bb4998b2d7f4798afd574794afd434794afd3b4794afd274798afd1e8da2ca59ebf44d1662bf46a068b295fa34ff4594afd1a77a2ca57e8d38,0xd0662bf468a43b4198afd1a290bd0663035fa345201a0cc57f4598afd1a28eed0652c15fabd1b4394c1e074794c65f74794c85974794c55834798c2693297c,0x6631981d1e62fba3cde62f7a3cc5eb4798b968f3170d1e62d95fa3687315fa34f74398afd1a7514]).take 203)
def n42d6:=((n42d6_0 ++ (n42d6_1 ++ n42d6_2)) ++ (n42d6_3 ++ (n42d6_4 ++ n42d6_5)))
def n42x6:=(I 192 (I 64 (B n42d6_0) (I 64 (B n42d6_1) (B n42d6_2))) (I 64 (B n42d6_3) (I 64 (B n42d6_4) (B n42d6_5))))
def n42d7_0:=F Wd 415 (Y n42w 431 512 [0x6081200cf51446779ecfb05fa87c55fa8a32639eb2888ef39b055fac0eefd60812ff5144c7519eb0510c1e7b3ec04519e6ec0558cf582881ce0275e6ec144007,0x16ec0f58221dff9bb0375ffcdd828ffcdd81eb0444094f58091af3cdd80910f3cdd80906f3d602403cf58288d8f3d60a235bcf591570e6c01eb222f57eb03bbf5,0xc38630eb8c3adef65fac20dfac9cb8ff58214ffecfb077ffd57e5fb1afee5bf7b14fef61dfdec2bfbc8fd8755f81eb3a21eb268e1eb264e1cd90eb4371115fe,0x1d60efd14f582898e7ac1445103bae5bf79e3ef5c7ddc5ec0f5e88afe6c10253b051245e7360a228ce6c0558815d79bcf])
def n42d7_1:=F Wd 415 (Y n42w 431 512 [0x43cebd60a20ebaf580838ebd737b051069d7bde78d82fd6038d1041d73ac15feb053b2073af3760a206baf4c6c1440a75cb760aff5829bae40875e6ec144077,0x1d6078fe7581a3fceb077ffcde7c0f581e28a73ac048f9ea2898f9ceb0131ce75808a358ae6c1fe6ec1442375eb051089d7bdeb9bd82bfd60a68b907dd7a8a263,0x43a1ebf9b03bfe75828ca73aca247ce74144019eb28888f3d60a2a0ce741455128ae75828856ebd60a214baf582884eeb9d602133af582884aebcfcc339bb2f9,0xeb051161e73c7a0a2a0d457ac0f1443175ceb0510b9d73ac1442d75e5f97ce6e1d71873f3ef3cfbdec8fbc91b0eb53781eb03c39d0445f3ac68dfb3ec87bdfac,0x19d455fa8a764c73])
def n42d7_2:=F Wd 415 (Y n42w 431 512 [0xe6ec0f581e1cf1e8222fd6068dfac1dfa29eb05123e73c7a0a200cf582898e82b9e3d43c57f360be6c14eff9d6081ff58289f29eb05171f3d407a838d15bf51,0x1d45131911d73ac0f581e28886ebcfeb03d61be28884eb9d6021fbaf67d83fcdd875ac3c0e6c0f8a29eb0ea1f144c63e75eb0df1443d75eb2888ee3b75cf1e6e1,0x15eb05112dd7ac0f581f1444a75ceb2f9d60aff594effd6540911dd7ac1444575e6ecbf37607ef9f79fe39def4c7decfb0eb53781cd81f15feb2a04a7a87c3,0x737607ac111453d60a236bcf58288025875cf1eb051141d736073607c5113dd7ac0f581f1444e7])
def n42d7_3:=F Wd 415 (Y n42w 431 512 [0x181dffa8a68bff3a8bf50f27bf594b879fe39e3cb3ef7b3fde18d1547fea29f1ff5146c97ff514bf729ceb2891ec6b9d607ac0f1445b75ceb01165d7b3ec04587,0x75154656faf58288c0eb9d60a22f3af3fac1445d75e18d0f3f3ef3cfbdec8fbc91b039e3d43c3def67d208be758d1bf67d90f7bf59077be751dfbf581d0f5fcd,0x5792360a235bae6c17cd829dff3ac103feb0513e53d60a2e3c02b9d457fa8a77fea2a048ceebd60a232baf50f582898f5cfbcff1cef79e3ef67d82fd477ebf,0x19b01c688e2eb9cdd97eb03c5f3acefd7f36077fceb051ff3ac10248f5eb0511bdd736038d11b5d7ac1446c7])
def n42d7_4:=F Wd 415 (Y n42w 431 512 [0x19eb0305e73ac0bf725eb05123dd79bb051225d7360ff3760a2423af5828902eb9b07f9bb03d6088a2e3d73ac1447675cf1eb0511d5d7a0a23a3ae6c144717,0x87ad4de5f3ac0fbe6c0fdf3ac111fcd80e3feabf2fd69ef03d61be1eb03c39b03e1eb0821eb29f17e6ec38d40ce6c1fe6ec0f5822289f9eb05311e7ac14c27,0xe18d97ceb252e3f9d6068ffadaf607acd9c5fac0f07aa39eb0df14cf79cd83fcdd829f19eb05329e7ac14c879eb9bd8298ef3cfcc339b87601e19d71a1ceb5d7,0x19b04453b9ef79bb057e339cdd81baf3cdd829b8f3d9f60ff3760a6cbcf55f94d779ceb07f9bf7ae6f607a888a68bcf3f30ce6e19])
def n42d7_5:=F Wd 415 (Y n42w 431 512 [0x3fe6ec0e57a9cd83fcdd829c6f39b07f9bb05389e79bb05381e72dd0e6d75e5f3607df36088fe6c0d1fe6c011ff360efffaafcbe5bf791fb0eabf03d674453b2,0xff9f9f79e7def647de48d81eb0117ceb1a37ecfb21ef7eb20efdffe7581eb03c3fdffd9f607ac2087f3ffa87ac1b1ff581d6ffe6ec17eb077dd0ffe6ec0e77,0xb765fac0f0d1ff2ef60893ffac20887bffac10e7ff7bc31b0435ffd6085bffac1097ff58210ffcfb9d6083bff92360833ff3ac1057fe7370eb8c011ff3ac1017,0xeb254f7e59f59297bf59287be78f5911dfbdecfb238f7ceb236f7cf1eb234f7e48d91571fce])
def n42d7_6:=F Wd 415 ((U 512 56 [0xafd1a75a2ca57e8d37d1663295fa34db4594afd1a69a2cc6973194afd1a67a2ca6972960afd1a65a2cc69b295fa34c74594c4d7e8d2cd1652bf4695c51c8b7,0xcc652bf56d1e5321a5ca632bf53d1e52bf4fa368b315fa35174594c8e97298cafe93295facd1a89a2cc652bf46a0e8b295fa34f74594d2e52f75fa34f34594,0xcc652d5a4cc652d3a4ca5a34998ca59f4994b36932965d2652c7a4cc58b4994b0e9331a5ca6374b94c6582bfa3cc697295faf68f3194c65774798ca57eb3a3,0xd266313a4cc65311a4cc69b29a5ca6330da4cc65307a4ca63303a4ca5ff499dd3663297ed2652fba4ce69b37a6cc652f7a4ca5eb4994bc6932970d2652d9a4,0x65323a4cc643499bcc6973d94d2e531d8cd2663298b]).take 243)
def n42d7_7:=F Wd 415 ((U 512 56 [0xcc606bf468a6833194afd5a8da1cc653235fa3451c8b7]).take 20)
def n42d7:=(((n42d7_0 ++ n42d7_1) ++ (n42d7_2 ++ n42d7_3)) ++ ((n42d7_4 ++ n42d7_5) ++ (n42d7_6 ++ n42d7_7)))
def n42x7:=(I 256 (I 128 (I 64 (B n42d7_0) (B n42d7_1)) (I 64 (B n42d7_2) (B n42d7_3))) (I 128 (I 64 (B n42d7_4) (B n42d7_5)) (I 64 (B n42d7_6) (B n42d7_7))))
def n42d8_0:=F Wd 415 (Y n42w 431 512 [0x10f87ac110f5915717eb0445efd6038dfac011dfac1dfaff581dffac147feb04094f580906f3d60a200cf582898e7ac145519eb0511467ac0558809d7ac144007,0xaf582880eebd6038d1019d73ef3760bf580e35feb054094f5828868f3d60a228cf5828ab102baf5828808ebd9f60fe7de6fde48d875ae3c3ad6de07aca1b87ac,0x7de6fdecfb03d64e5c3d64b5c3d6461c5fac10a7bf583bf453d60a2639eb051146b15eb05108dd7ac1441e75eb0514f58288a21975eb051039d7bde6ec144087,0x1d04457fac14effd60aa3ff582a04a7a0a200cf41455128af5828856ebd60ff582884ceb9d60ff67c39fe3ccbf1ce])
def n42d8_1:=F Wd 415 (Y n42w 431 512 [0x1b05111dd7ac0f581f1444475eb0510fdd7ac0f581f1443e75cf1eb05150573ac15feb053bff582a04a7a8a263a8af582885eebd60a2173af370cef7b3ec14451,0x24015ea288ceebd60bf580e3456fae77bd9f60bf51dfbf581e4f5feb053bff51547feb05325ffd60a812635eb051169d7ac1445975eb05fac071a22c3af597e,0x6088bf580e37eb00477eb077ea067ac144fcf582fd60efd2fdc97ac1448475eb05171eb9e3d60a247af7bd9f60a2373af580e3446d75ceb057fac14effd60a81,0x3863607ac96b87ac94b8aa39eb053e339d60ff3fc7997e39e3cabef79bf7b3fdeb8d875adbc0f581f0f5])
def n42d8_2:=F Wd 415 (Y n42w 431 512 [0x8a70bce6c1fcfbcdd81eb0445fac011dfac1dfa773cdd829baf3d60a6d3cf5829b2f3d9f0ceb05361e7ac14d179ceb07f9fe3ccbf1cf1e59f7bcdfbd9f60aa32,0x64cf7eb22ef7eb22ce3f9d6068ffb3ec10f7ff5820effe6e19d6008ff9def67d83bffeb03d1ffd60793ffac0e87ff581ccffeb0395ea7ac14e379eb05389e7ac,0x1c7bc339b8723f0e6f3e1d9187601e1c31875c61d67787589e1c91a1ceb5d70f55f0f5a9b87ad49e5f3c7ac0fbf59d1bf7bd9f6106fd64d9efd6406f9d608dfac,0xe7e61cbbc39e7f79a7d0e])
def n42d8_3:=F Wd 415 ((U 512 56 [0x3295fab519c8b7]).take 6)
def n42d8:=((n42d8_0 ++ n42d8_1) ++ (n42d8_2 ++ n42d8_3))
def n42x8:=(I 128 (I 64 (B n42d8_0) (B n42d8_1)) (I 64 (B n42d8_2) (B n42d8_3)))
def n42d9:=F Wd 415 (Y n42w 431 512 [0x1b046fd64b5c7fac011ffac1dfa9eb053b9eb05361e7ac15473d60a8125eb0510057ac144c6bd60a2a8af58288a2bd60a2ac57ac1440675eb051015d7ac144027,0x67439b8767d97e])
def n42x9:=(B n42d9)
def n42d10:=F Wd 415 ((U 512 56 [0x3295fa3451c8b7]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 11:=by
  have f4:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 3) rfl rfl
  have q4 : L n42T 4 n42d4:=(f4 n42d4 (U 2 512 []) (by decide +kernel))
  have e4 : 3 = n42d4.length:=by decide +kernel
  have f5:=S n42cfg (nx:=n42x4) q4 e4 rfl
  have q5 : L n42T 5 n42d5:=(A (f5 n42d5_0 (U 1024 51 [0x221cb2219909a338d232476321284d1344d1284d134771291e128777151d1344d6444d4584d7edfd7edcb221fd]) (by decide +kernel)) (f5 n42d5_1 (U 1024 51 [0x481211e1204a2308b12a341284f8d2348cdce73462188627ec777147722088]) (by decide +kernel)))
  have e5 : 109 = n42d5.length:=by decide +kernel
  have f6:=S n42cfg (nx:=n42x5) q5 e5 rfl
  have q6 : L n42T 6 n42d6:=(A (A (f6 n42d6_0 (U 1024 51 [0xb206c547c04806c54070488d04b8d0431284bbf48f2388dbf21b250a2bd174bd0a25cca2328ca134b11344d1344d2fc4f14c0d8cc4b8c84bc00521d0524ec4f,0x23a082394302367c7971c798fc20134741344d1344d621881bc791347971c4d4e5c77711e0805e08d1e15048178248e1f0436361205e8d6eb080208d6a908006,0x1e6aa1e6a88f864]) (by decide +kernel)) (A (f6 n42d6_1 (U 1024 51 [0x24508e499084a080540fe441f45a4917370dda910237c1f090e482d9ff90e477f1f37f84a12848758801f85433e0390a4115048a52976884898c482fc4812187,0x1ab6ac941f95a75c060887e21c1c9324aa09fa9324b7fe7a92dfc9d8870724a7fa009242348454916361224891e387e91e919c476d1e08173919cc764e01207c,0x3f93c4a0fc3f3144a314c5304c1310c13044a310c409024304c43151114cfc67a4e0924d0009513d35229cf2289c174a275c236adab]) (by decide +kernel)) (f6 n42d6_2 (U 1024 51 [0x1901344d4598f1618d16006634581604d13d871bc5a1cc1b1345aa292106c5413650030265d01b019d8761745d05a14c6f5cc6f1bc6f14c4a1286f14c4abf910,0x2095c54072574f41b0989c174a21d6c21d6c11b19b1d46c70c759597313474135941344d6543d1bc751347570c5a0804d4de53134746344d6358d6359013651,0x13c95c53478539604f4925b1284f13c4f1344d1344d1344f1387a13c4f1504f1c44d1344d964787184d4e2591684f1d9c4168200804d4da5013d3a13cbd13454,0xc1be5d1e25d168531d85a9725c1607206c530325a1c4711502214c4f0f51f96c4f1c9759683d4f17d14c491ec401ec3d088221ec4013d211504f14c4f4f853,0x14e5e0186614c3f0fc4a14c531286f1bc6f14c6f14c240906f1bc24]) (by decide +kernel)))) (A (f6 n42d6_3 (U 1024 51 [0xbf2fe602fc4a46c7446c742fc741244746c741d18a1f84f13d8d1604f160204318d13449135956503d1344d9444d1604f13e5f1444f1344d1343d1344d97871,0x20990201501b06c260997414c24af01b28ca3b358c15173152579881b1188f09a61a4a619b1ca729745d04a1286f5cc6f14c6f14c5a14c6f1bd8a1f91b13c4f,0x26906e68a21801ea671e854a1a670fa621284a998711284a128200802008020128461284aa6c541504a1284a06c1b0804a9984aa4a8e12a65a344aa6665a2d80,0x2839a826098200826c1ea6b9147a1284a0802008020080201ea6a8d8a006c1b1284a080202e52296122080b90802008020080204841b0fc483fd201284a08020,0x2779bd8d9b8230199d9b59c06c4d94d344146f41593415056485822675226749ce729c494668899c26d730899be6e3801b2744a08020080200802028c1b0fc48,0x76baa799d020a018d9cc630827c178580827b42a7225841aea71080762dabb9c04b9e020160587107608281]) (by decide +kernel)) (A (f6 n42d6_4 (U 1024 51 [0xdc37217370473721619a37854dc8425211e338f67f954248f27e1b001002328ee7d950248ea7c16001196399ec01a0a7a9d9fa1e2799e1c61e2771daec2da75,0xb06dc4aa701b06c4a128c1304c1304c1128c112a86a1684312cb06c8e22e6c292859ae6a06c4aa101ba6a841084306e3fa0656991737405406e3ea006c46022,0x5406e65a117399c5406c265d0545941b6fc54a268906e8703042695bfa1da56961a6944286a1a868a201853030ff5d91e9a41ba76664a8a26e1b812a861e84a,0x2910f68ea2c3da344fa2e8c150481501b1501b75d73759735cd736fdbf5d1749a289751d474973749d2749d274dd31501b6d01b14c5406e9e151b43fe855cdd6,0x9738a92]) (by decide +kernel)) (f6 n42d6_5 (G 1460 n42g (Y n42j 562 2048 [0x1e6f784bdfcc12091d6720885a9e82f7aa767afed4e4100894dcfe1d3fa9a8154fea660e5ddd50c1d3f8b4fea6227f52d3d356f3afbd01e75d01d4ac5aeea527d,0x13951d0e6e78af16e092418125190e424124bf7bc578b8ddfdfcdefe6393a8bbef3a9cfbcea12f7f35cf15e2dc12493024a3651848e424727a6b924281296d7,0x13eccb6653952b02472bcf31926123996c5d1745d1745d39174e531c96d4a4091ca272ddc97e048e65b24ed3cf39b65b96cbd4f4e6de2bc5ba8de2bc5b8e530c,0x65bbba75e6bba75e6cc3f1429ba5b48514b4a324e5be6e6e6e64eabb66fb378ac54f4d7224e8d2d48acb7cdcdcdcd7754bc8adddbbaf65a324e69cd396cf3cf,0x4e7f94ac2f1bf86fe24e8e2b1596e2aa7625b9153cf3cffe1bf86fe24d1b45312eeddd96e5b3cf3cf2ffe1bfbcff2408f6596cf3cf3d9bbfc5a3a324eeeddd])) (by decide +kernel)))))
  have e6 : 364 = n42d6.length:=by decide +kernel
  have f7:=S n42cfg (nx:=n42x6) q6 e6 rfl
  have q7 : L n42T 7 n42d7:=(A (A (A (f7 n42d7_0 (G 1460 n42g (Y n42j 562 2048 [0x12b75cdb69b8f49806f82276eaae2b4947111bcaadfbb4bd2f7e4abdd56f824a39aaac84ded7eabd7c1bbd562dded9f0a5984fb6516562d91742d9656cd7ef7,0xfac49dbfb26c9a3a8725b27ef4c2612cb4ffd2ef654bb4c0c327ebebea96c9e24bc5be2dcf6b9e4d8f490061af9c306a71ab935db528d36adc11d63de7de7be7,0x1f343ba54adf4275e71947e850efe7c6fb92f2b6355305b82dcf6b9d7ceb1e9180c392406a71ab934afa7e9cac11d63ec3b0be77746f895d7a398eddb497e118,0x7fcf679e7e046f3fd72a4fe0baebed959ff47b3fef6b653c7b47933f9d9ff3f9f9fed3f067f48f0a9cff9fef63e773f97e5d75f4e328b7a6a9529f3a7cd27e37,0x5ab392241ef6dde35712d5fad37b3921c4a92660cf2de64ebc290a0f306127c24fa4d9659672419b92f24b42e88947d074792cbd7d9391fc1d234aa7fe791c4,0x342574365e32f96cb3cd0acdcaf4a5214b8b94257e59f256cd0e32b2750cc582d1f3a41c50ebe8fe15f967ce0a895d1c234a3d97b1e5fc465ccf0a24e3dedbcc,0x355d576ebf69e7ebe898ebae75ece071a572f4af4a90e2418b9d7d204898989698944a251289449aa4386ae4d2ba0ae6048948513fa21144b0ee0920c896fd7e,0x4ebcdc6d518177baf625de2624f4d72aac72a51cc89cfe77373737371ecd7b1af77113ff80a9aaeab38f7af9e79e78c3aebdc6bfaff27035afa3b8ef5fd7f5f,0x37c9eddf224e6cb3659b2d0ad94ac84f9971aaeab2a626273f9c8ea449e79e78c3afe65c6abaad1bc48b3663d9e79e78c3af987e2953558fffb3ebffe75e6ff,0x85942cb582c557abd5f03c5eea771ed39163da60f698fda76fed3c7b4da71b4038f69d04df27b6f6dedbdb7b6f6c123217769d00dc067b630f7caf9201af94d3,0x2ea624b9cbca8f2a3ca88c518b54628c51064628c518ac8c571bb6a9ca315c2b15c3c06499387084eed3d61585615856158561580eb1562f03cb14e562ae165,0xa04971a72a5b2dc544eacddb44210314009c749c0396fd2544993e93f2c9e06f7702755eaf57e2fa6fa7cbc5f4f01f4c77d3b7be9917744628c556dd156dd11b,0x6fb86893b36fd9b863a4e570ef0b])) (by decide +kernel)) (f7 n42d7_1 (G 1460 n42g (Y n42j 562 2048 [0x530e5ca4a50851b0b35ddd29c1bd71b38a747e34a716bb85ebeb595c8e65e6628759719130c9bca996fa126c66e2a56716cf0a97dd7c31ef0f35f96861d16cc3,0xd53b6f3aea9da79e79e7c82f55d53aac7aa6baebaebaeda722cf7982e0ae8e258895674dd3257982a568210310e5e0bd360a4e433ce4e2cf45ca687d7ee9b05,0x157d5f4b57fdeafabeafdef5abf823aa3a81c58b7d7adeaf045845775166bacdc43977e07048d6916f8c3683e65aa78d53c182a9baea9e0c154dd754da9ab060,0x1b7c0701a73939fe953a424b39e7392524a4945c0c59bf9649a3706804927b4924a79259cf46e9872e45cb24926a6f5374be6d30988cefeb4c6feaffad5f055f,0x12f3cf2f3cf3cf3cf733093b89372b3f89324dc9cfe24c93b7f89324d3c4b85b22db9c64ebbe301c07c245815eaf578bbdf18b27a49bc9f003403edb9eac5bcf,0x6f2be04011ef57fdeaffaf446257f9b1812ef9be1fdc37382469a689b5fc317ff17ddd9765d4ef0be2b774bd3b49765d9a65f34d3c42f7734eeecd3b65d976d,0xce493867f027308d34d1344ffaf90d34e6f43c89ff0bdb28b6acba4927d124f692091874ed2374fe60d12f9b0215f57c08f7de4c2639b57f9b57ef2bf795f,0x27b49bd45e249ed247cf1f37f8d99812d412694af92004cd304bdb7b6d5edbdb7b6f6c124992609d75aff20fe44ff9edff4d6091ac294f11afe44ef95f2193bc,0x1c6f51786ca7aae825b7119874948a49bff62ee094009c7604826f0271b41209b4138dad4f3f1d771cc2498e9b403a263c81f23e4096969f9f9fd7550237b449,0x66b453dc4712077b1f24198386f5c63274b0e3fea36a11569f7e3f3e20a840ded124f692d85120927b491f3c7d5d5741209e6911d79b5dbdf18227a49bc9f13d,0x27377f0e73633ce4071ed97d6a51017efe4f92f2ddf1db5e60f26dcdb3da8b36c266cdb9b66cdbd8a9e79b6139b783840336c19b736ee02609b89b89b22852ba,0x47e193dc4034d96f7106cff6191bc9f63bda4539aaf9ab52358ded0cb0fdfcedda7c87179ecbce770b785bcd34fd3932d9008030180cb0cd961dc9d9cbcbc7a3,0x4dcc6c6dd7b72dfdf7f7e2304ed829e3b0e2919e4b638f6a413517607d48d00d16921778117b0269ee1961f564b2fe66455a45053f4160b22d92b1656c8b196,0x14da528810534812e47e82967e8ebc6249276bd83eb535f5b2c2876bc76e79ae1960d5afea281b1ba280aa41c27d80e28a06c6f7f7e8a223dfdfdfdfdfe16dcb7,0x1501087a76eee814345293a795cdbf3f36d5da86896af827f5a6bbdd9285a05070f91a829a665a0a69404d850513fc5030f93bcf95e3e4a421f2665c3])) (by decide +kernel))) (A (f7 n42d7_2 (G 1460 n42g (Y n42j 562 2048 [0x5adcff2918fd22c5faf127f2918a2e52474b5250b515149c7e0a7a9281c589d2451112fce98bea1e1b8b11a433cefe2284981afc95c74c9761b89b89a55e000,0x3158aa9285ffffe5eedda86915fa5fa580700e01c03515148c4c122b1551f142c51d144c51b06db6d0dfffe5e5e7253915387a380777f0f00e2a7a5e9f4a3edb,0x14db400dabac12a2ddaa2dd4044094a357fcddf6f40d899507103f5253d71a778f8cd40a561a9ee20e9fa724a809292524a496066f406fa3da4d86c27a80929f2,0x14daa08d54f4414d0035335533bdaa753ac12a7529c8d46bd83b9acb5bc81aa9f8dc63fceeecde191194c486d773dcdd29bcd5945bb5afb85d853299ac340d429,0xa4d90c294a514ec4dec3b98b05293e29b8a5a29a8a5e299935ac14de0a4290a59b40a618c9b6868226b91541c6a31250125fb5a4a0aaf950c4eae159970cf935,0x15c5014b64fdec9e255537f4bf0b3631769771c9d3a4e9df471e09c8516f0d375ec09e9b65609a926a5c4d4a34c191de0983bce0b6034daaf94c4539029e16be,0x15ca9cfe72ab91369e79f21a5af263e713a565cba82d91cb4d554d23ddf9f8e151c759c5a6e3f2b8c49dbfb26c9aab8725fbd30984b2d3ff4b7698f5f564fd55f,0xf52bf888e2fc8165ce9d87c7c6d2ad9d4affd0542b3143b2a4dd4d73a60ab24c50e93f7eefc3e9cd3749a4ec740eb4f3da9e7ce29aee2bae9b1bf9131e40f4f1,0x21338bb5bed6fbfaae818430861dff7f1ddfc74308615add6b75b6b6c308ec8b53badbdfcf653729badb056dadb29badb66d9b1dc9badbdfd9329b8ea452db1d,0x39856526d45876696229adc7713cfe380a8e9d6ad02aaba6380f27504bd85f1ed5843c76209c5c6e0e282714e2e7fcfea29c5514138a714e2ac71716bd29f1,0x3111c9cac21c9c4088ac63018381911444e1a4cf114449dc0bc45110f6388a628751937531d4c26b71dc701e7eb0ea77ada752b3143bb147529d8ae32261937,0x4dd02cb345c701516eb91c701590138c36838019b7c23843a88ac667f191e5e5e5e11ca8f08cf846c54f3adbe5e11816db2abe44472b19111d11445806565222,0x9d630440de7b1ef39d781bc0d8cf678f4db2b04d491b89a946983231a61390a28213de7047e9acd69b0f4a73646d923ceba80271e1a778277aa0a28388e5dfb1,0x53634da9469a0d83dae9e395a43c726f6379c12ef3a994cd54ca6d869ed7ba07226794c88d346f740f6899ed9a9af75427b5690f1dae9c682046bb6a51a6769,0xe96a4ed5c1908e54a06fbd8ed03bca940df7b3a9e5655b6b6cbe2fb3fe7f46ee644ea89c4eb139b805f37958e02b7bbed71cb958e02b7b3a9e5650a9da4a452,0x23acc5f0f222445677c4f4f02749b7456dadb75515bce5e547951e52793753276adaf2104fb153ce4f7de6392568794f2b2936ecfe77195ac892f8bee6e6e627,0x3e5aec26f6001b553299abf0a74ab998a449aa9e3a4dea2f126aa78e92094f007e1f0bbff3d33d318be2fbfcbeff91122244488911220be9109df08df6673a22,0x1d7d6b2b91cc873965ce4ca2a574248b635f2651468d62c6be4ca2bc6e2d8d6ae2127cb5])) (by decide +kernel)) (f7 n42d7_3 (G 1460 n42g (Y n42j 562 2048 [0x2b3e2ce8fc66f5f2cb363fc53a3f1f52b37d93a9d4ea7fef4e69bd81a77ba075a79ed4f3cf6bb8aeba6d00e89ff482f3e2bd69acc99fc1b4f3cf90d2d7931f3,0x164d93f7a6130965a7fec9dc978931a9f5a5b27c3d7d531a9f7969ea54ea753fafbf53a9052cf6fe96affaf5297ea9698d483ef4b2d3d4fa53fafbf528d861d4,0x235b8d6e98d4a612fd75297a94bd4fbf53a9396cc84312e0bc4fda93993e097c7c7ea3097bfa5f1ea4e2cee6fd49caffacdfbd39935af37f4bdfd2d5f5c7014b,0x9e83516d43c8ca43e89862d58afe2d3904e2d1989fbb77b07b8f8f8f83268ae66a7d7c1dfa9f5f5b8ab8ad4dc505752a74b3d1a51a54b5b520b464fd7a94b,0x2121dd9eaea5878032f0dfd2d39ce0fe456107d7d61c438b0f0e10e31b0d87180e030ad84f41f47bebc2c2c9bf3ad98b3a2d887bd8e1c37f4b5af37f4be6e284,0x4f71bff57e77fb5fafd69dadb8a1a3b59f1dc55decfb3832832bb5cd1da5ad78ed2c24124c516b476b522c08ed68476ef6db4b3617a538ecbcf7fffeb84aea3,0x2b7a7a379bdfadf911232ed6c438a6bbe7eb7a327656b7fdfda2b45212168ab9d73ae768aeddbf3bf3b25a2e264b25a2e068ad150dc168bb7dd7f17db07307b,0x1871618716181b376170101f47bea15b0d84f7d61c5877fdfd5ff58d28d2c188ffd60a3991367afafddf5fddfbbebfbaedbddebf583e8f7d42beb3dfbbeb7feb,0x48570c76ed6cc770feac9ffab2efdafd5fae08ce25cd3133732f7e3f65a2e267132fc62c2b7e2db831eb8d3bc7c6cdb37cdae596140ab63fb083ebeb0e21c438,0xf908ffbc47d7e7feb1523b5d11ffae3f5c53a3f18eb363a4e98336e9df7f57d5ff5bf5bb16e4046946951d48a13d7d55f4bfbbf77eefafd7f77d6ffd7ebfbbeb,0x15dd0ec4f78dc027b06b4eb4c8030187a854e3dc58fa3dc4802ebf1265532a0cb8cb5a75a63a9698e2eb83abaa2c198afbbdf1b366a54988dbecf59bf3ea15,0x8eb363a4e983363acde3817741df5c6cde29d1f8c770500c15303403963abc22f298bd1bf05cc3363a0e20a2d79ef30a2e611c9503b8b3e94ecd84ebf1ed77c,0xaf585fc58c0f136926f35d62fd42a2fdb73d58c47abd8ed78c5111d9ef00cbca72577ce4848249922ed8ed7645851db9f8eddae989623bc133ae12090eed5dc,0x1021334bceb02015873d7ef5e9014b4c25f37c31736043ac0807d7eb57d2f44624b923312615f457939be18b9b021d6047ac1f582ef8688d11892d32cbdefc5ef,0xe884b64ed8993b6214f746d24de6def5a23d3af1361ea159069e9a094f64de022f011cd83ebe6c0875811cda3b896bde2f6896042bf7808bc97792f9b9c7bf9b,0x3b0a63dafa878ed74e34102341e9fa70749d630430ec2c7d81d46eef11d63181ebdd3f4f78f708135246b617a47d384e46d9209f6192c58815179be6da9a9df0,0x6755fcbed2fba51cbda2fdcb9957e4f8eee1197e46df17dc5fb116330ed2522926fa7bdd3dee81c7b5d3c72fa878e4da267bb004bd82994cd54ca6c5a23120d8,0x5df82f9a3c823463891f5faa9592b45b97979c5e5f158add2dd2cea7500e01afb8bf257f2faff5febfd7f8658656bd0bda2f2f2f8a97ff97b6585ebcea75473a,0x11f3c7f64b3a2ff906e1cbced8b3857f468e47f3704290bcdcdccce96a94c19b2b23bf05872399431f0b6753ebf63f46216e9719625a6251289448636b9ae4d89,0xcd6d6c3d4acc353a053b283d5a19bb475bb0083377ed2c727c8c062cf8c022f3af3a76946bfe51d1afe83f3f3f3eb39c5f705ed727fffacd8b2ebfa79a2d2,0x1dd2f3e0215aaf94c4d980c])) (by decide +kernel)))) (A (A (f7 n42d7_4 (G 1460 n42g (Y n42j 562 2048 [0xd146fefefefefd14447bfbfc2db96e36379e6ebdb96fbfbfbe429cbcebce310a42b04842b038c2184308610c218410ac2085c46fb2b62e99e693598851d84308,0x2db23f3417050d61514f8a747e36110df2d7cb540d7a07354db099b0899e006d54ca618ca53314a8ddde807e9acdd74a4094f006363745145078e60f0e1b1b,0xb0f8721239091cdbd6fad9377c4281cd88095bcc72751771073e6eeb7d6fcc6568ce5cbcb8e5c8c72128ce6ea3391d73adc736dc720b0f8dbe36d99861b1874,0x589cffa2e69719c00b109881c92ec4662be74f3c1c422bbae2682e1e1b460c7015c90ebc7015cec61b411badf5ba3eb7d6ee0928a81261d28fadf5bb8e57dc39,0xb4ed3dd46d3769e8ffe2bff15b9a769ee8abb6271dbbffff776b4ed3a88c4281cd88ffb79b10a07371dcd3769fc81bdd46e625da4bb4c9751d19d6e3e8ffd894,0x13cf77bbed7e79e7aebaec2e07a5b3c7a3bc59975ff86e0397e1cf3cf3e43b4f15173ff24bb188c2d698e79e7e37be3c4d4b52a06ae0fa854108ffb3cf62b393,0xdbedb7e0e9be49deefc58508aeea3e05c4437d411cbbf77e7ea7c1eab29d5efd5e0c61b7da0e0c1c3bf0ef81deefc18111b1b7eef778ebaebaeeebd75d7c180f,0xff0ee6a2ec620ebafa59d21485b4f3cf3cf3ce4f3ce73abaed1a31980b438d120b6e0e1a71df191342961b0e2c2def8c7c9c672cdc11c40d4e11ff6af57abed,0xfa9ea9ce5cbe78ef16a205dfb3ebebd4f54efe4587d46fa90a76d368f2a96f0c4290a37f90a42b459fea467fb448bfa10a429cafc872d1a1c848e7fce58d41d7,0x16145d1745d1745d39174e45d396642491fc6931686f38415b4386a48d6c2f229fc224647b948dcb7f7f7da906844715969121c4871724ab08ee120efd953fafa,0x4e63843d7116e703c78f62bb0a5f17d389c4e271383d383d383c79c279a4c689079e3192148564e5a3c091cb03872c2091cb85c31be1cdc048e4852166398c7,0x4de049dea1f5b0c4e44fcffd9ffae1fabff387e8f71fc34c63ae96c171eb61f553c70d4fcfcfcfac558a78bf34a8d1645d91560ffffec258ab14f1e5610f1c9e,0x1bdaede4a75d9ef2631dc3f5c2e158ad22384e5c3318ee11dc3f7f9cdc8bd3eac964e1ac2b0ac2b0ac2b0ac2b0fae1facb478d1a227318e925d63458c8ef1a92,0x1a34cadc11dc72efce4a682e260b71c0547c96596380ab4026a2a8a0c6109da0b41a0e170f52e95ef8c7c9ca72cdc4f718e206a7cb29eb439a45cca06a5886d3,0x3155ff0be2f8e8a9cd3e1cb5e72530ecec5e0ebff0ee720fb95d88c5d7ce97c5f5a79e79e79e79e7e7575f7ad3e31682d91f38d8c4232716e05a5cff068da64,0x1f5f5fac2a73529ebd7ebf478ef5fafd03ebd7e813bd60d36f4dbd8fd763f5face1835197b6b198519bd8ef2ad426e5ee93bddf4317c5f0dffb6cbe4c3ff15ff,0xa099bccde0f4fbb21102204408811022044088fbb2fa81a7c8470783b365f57fed91dc680e5b5072fc3ec96c45c8e5d1101c5f8bf0e8d25924aa779f12a6f537,0xf2f180e0380ca101f080e0380daa480ec246ed561ec0701c0722f501fa24fa61501b0a80d8530a614c29721f65f765b26b2a0d91cb6620d9236e3ec87d97dfe,0x8448c8f7291b96fefeff9bde3b26b8dacad65c70489aacd963c244d71e28db8eb3274922e3e32fc7b658cfcfcfcfc89a9cb0c8a869b022664449d7692981275d,0xb1d96ea56b1b91d5e682a5182965ad469ad4bbe2880bd376589d7f0172d47042f3b4fd279faf8b34ac5b22d990924811ac4916881d384d5e1a9235b0bc8a7f,0x9cd6e6db4a9791bee5d71d51d5d37e9b9d29528f26ea63e759b6177b4d9e73f3235a426797951c6531624])) (by decide +kernel)) (f7 n42d7_5 (G 1460 n42g (Y n42j 562 2048 [0x331e35b9aebad8682046b14943579bd4fe116f74a41914828a6298a629f78a7de29a1a13a5d239b1cb85e94038e8081c360972d63b0d94343809afc62511d2d2,0x1dcceae9d58cbc80302fb1da5e306010e8a9c7bd9d854db6d1c5e736385fc93dfcdfe6f34dc94e4cb771ce9691c8e40200c2db1da70c01c020409d6c4831b34,0x12fb82fe4eceb4c731cd3a33ae39a339f331d27499c8f3f3f3f68fda3f3eecbcbcbcbcee4b0885ed179797afa8ecbcbd30ff97979c5f9d59d53a9d7265b9d0f3a,0x97ffab89b6da2f2f2f8a97bb2f2f5690bce6cd0bdb042f2372379d4ea01c039d0f3adcceae9d30e8d1257f2faff5fcbebfda5f5febfc32c329cd2c735d9c968e,0x1b861f2f2f1fb4bc7e7e7c6ffdb6b2928985aff2fb82fdb7b6d6dc4c2b361cd861cb92e49de5d47473dbf95cbc8c55273dbee5a2c9f9fb47ed1f9f9f4ea2f2f2f,0xb4f8c3e34696a5096b3f89a23338a9232a8b1631e8c3231c85e5ed17b45e5e5f152f2f8aff9797b6285e736485ff17e2cea7574e869d7f4e87f33af33ab86,0x169e19e79e79e79e79f9d5d76d12cbb85b23b67954ab5dd2399726b0c14b6287bff4a73fdafc6031aec2f2f2f38bce8ac54e94e96e62b34b49ad41d3c473b189c,0x19d692ebe92ebc3592ca1979e7979e79e79e7e7575db4c36e16c8b86d3b4eab6dccfff15ff8ac369da7871539b443b93b3f97bb49ff6e57d218a4eafa4baf0da7,0x2d48e5bcff951776ea56fff4041a5d3f0a5a1bd7d694fb5dfef991ccaf4d7226d52089ae197ac8be1ac9650cbe2bfe5f0d64b2865e736985fc9d9fcd14e893d2,0x1dff1293989b64c40e206aa607ca9a9ea6237243fa8547a372128fecbf65b92fd787d0cdcdefc5efe6c56e2c40a7baf5a0597fdec54f384656ecbf5ff3da3523,0xb6d80efe195bb7fc49e6626d701c5892eedfee4b7232ea34be6d2ee4b052ee4bfb2a5dc97bf861f7effefe6f7f3027509fbcea0fbceb8bdfcc96984b0ca8656e,0x5a38e299947655a02010dd73bf437c086e86ed1415ce204e217d9ed841343709a8a86e130514ee27718efdb84f5f545f97fd7d77f7e7bb7fdfc1bb7f5fb01,0x1e31e00e4e9ee66ff597e8ed6a7641cc5c08271d1c94650df30895e76f9dbb2d4f96ce06a755910101065a9b533cdca30a71389c4e270d4e70d4d940714d2777,0x18c51060fa952be83319244dcdef0cd5699bbe5f3100c89b5822f30986b07875871369ec6908160b2424819071e1e46a4135176042721153a3eb8d4e9dc5ae4,0x1cea3b5f38d0431d8f4900616d8edbe76053a1d0e8726394e82a8c71df43a1d02c0b0c03741dfd39613087e80fd01ec7d0200c2c7d0b1fdb2ee578de58adaf5b,0x1835dc9c61578e070ae74f3c18c278380158ac40e4b108aeeb895b6bc79f840c701504ac40431fac28e070a8f6f57abc18c36fb4118dae6b935dbbe722ba22b,0x9e07d4b763f05de29ee8adc18f3fa826e6fd4eef38f3bcdf5354ea2bf51418c213b417e5f5b9198a7163002dce6207108aeeb895b06e1e75e731031c0542b92,0xc398e18000552dd49d26bd00a150ad5edabd5bd1fdef595eab9ef29db4ee05ba4c40e39e256e0c79f12e77e0e4a8dca4a3aa5b85b16c26a2a8a0c6109da0bbc1,0x6c2ef409bd85d2eb5d34a400daa9add4ad006a634ad9d381a59e8256be5392456bb1a5bf1fa0efea83d573a05395c3540001b353a8a2b340000d77f15cb6a726,0xb348fd95cb752b712c698af3f14f746c19bea5037a9d96c1990ef8143d4dea764de7ec9b752b716d8bd4d59ac36ace0ee36e76bf4df2d5af4f2d463294cc52,0x8e5df9f8e4732fce66f7c6948c35fa81faf51c82b7df9f5e7d101fd8ed3e7b4e187af9c5dd26ef5291fb37e14edf668c35fad54f1a9d74ba77d54faf1a9d34c,0x9ab66a8d76ef9c87001e4d2ecbad026b4ebfafb08ebb1d540502f9f6399])) (by decide +kernel))) (A (f7 n42d7_6 (G 1460 n42g (Y n42j 562 2048 [0x16645bc4924faa4fa24d7551ba0aeab6baad04b5d55d5f4d16d000c018b435450d7980001a00006e0aef3862b364c6800c700007917e45d8c00816d7eb4ed8e,0xce4c95ce456cce4c9591bb779fdff6dd53944b755add56df3b753754e5125083f1c7c404919afae324b54e8df5af1b56d5d1bd1b957036aca07a49a48c81b8c,0xb7888361bac99cb02c103728774300db0c2610ff47e6dc7e1f5354d865920ac64f163c63f1d04fbcb6af1e5fae36adaa7707d1f8e729c8abbdf1b565081924ab,0x1fac2feffb57abedb7db6f57a2dee4be98bd71ed8a751c4d5db5283f19577be36aca0b9249567ad5b256c9591bb79976589f40bd6989698944ad895b7cf128920,0x30525aca217d904b0fa8a011487d3c77b50c6f7c789428c93078180c82c82bb958c2dd947feffb3cf3cf3d63be3d372f1bdf1e250c1796491010c97a95854af1,0x49346b826f59059068dcb4a3e6ef77af0fa19b9b9b1188e64953d5eaf56303c4a10649b0d87162f5facd08a3837d46a9d22c9d71c6feafeffb4d73d5ea65b2d,0x169128542a150a85e8dea5614064161b0ab69437e9610899f4158e2c2cb708a764038dd149711f5c6dfa2771647bbb56bf1dbce31ddb7bb7bbdaa981f2a5083,0x1282489292f561f5eada41a114706c8354e91a4f19ea47ea404578eec8b752b4ee9dd3bbb1dd5533ec434e961f6675c3104447437ba82ea3d9ba7505cbb509b9,0x36abd5eaffad57c14ed79b148216410d3aca0ef2da3618d71b4a8a7a1aba9af74d590899bdd096b13ec6c1285136933e94059bf628db171286e75d0fc30a7ba,0x65dfe24e5d1e5dfb2efdc37c37c37c37c37c37c37c37977eae71d3115a6f7c72ef929ab937c255a75ab64ad92bf8bf165dc57268b04318c777dd7fedbf4db6f,0x36af68542a1359765d974937c11bbc3ba145fc49cba3ff1272e8f2e8f2e8e79e79f2e8e5780cf435f16562d916c95ebe2c6975ae9fef2f8637587743e2fc5fe,0x16415c52257280b378b833cf3cf3d54cf0d3a587dd83ba10deeff736ffda4828d05dc28542a150a85114b792aa54fcab7ed5b200cc9a5d975a04d690a793bdabd,0x4ad7280b378b833cf3cf3cab937536adafd8a2ae79dab2b621658864b26e3aece3868d0b685daf1e5acde26c8b143acba17d90c88ad2d7c960ca0559bdab641,0x8860b8294040de21cbe590f2c87099e768a665913b280b378bb7976b3889b674dcb65f0bf8865862c21a2e02338903bfe68434b51083283dd86f6f52465732,0x41a373128ca0ae9bc6cb6d4311cd503af30849ba988649fa7a8fdbe42b62ecb1792a372f28db017321788c47373735e99862c218d71fd35961e46fef22042130,0x12b60d960e497735185280b378b833cf3cf3c408426021710650b09bfd5eaf515b7f65bfc97afd7c994059bc5c19e79e79f11442130f25a3280b378ba85419059,0x183285c6fbb7bbd641641deb8d8b8e6f57739185280b378b833cf3cf3c421dc080b862e18839b834cd23743485da8ffc2115ba7e101010832825a86f6fb2a150,0x1287a37fa37fa80f9701f2d9e5b2fd97fcb7fc396cebe4450f46ff56f2ed3e7b59e4e590a21539f964288570108635c4ccb1ba196176bc7fc2115ba7e101010,0x379d66de35fd85fb7e86f0ad7991f990ebb752b59f44dd2f2a58cc22c88c8a3414e7786586dd29f9008dd6e81b1ca1045b22d96e90139d8204213010e5d2603,0x3335edd0d7b73f27f46fa5816096237f8a8f7806fe1fef2741e3b89f5da4fa9464a589be3358a9a3318b263238e867d5d4d7ba66f3648d2d7e711a93a8aa200,0xfd1be960584cfb1111cb9220c037f0ff793d8faed67d49d253c4e136199459519247453e9b0feacaf2cddb4c597d5d4d70c60a591f8691b532bc149b231fa45,0x12721098138d49287a37fad865fb2fd72c4050f46ff569f3da428856c10a2144286])) (by decide +kernel)) (f7 n42d7_7 (G 1460 n42g (Y n42j 562 2048 [0x15039921cd2a822a18522914936cc8b7ba131227d8d4224fe1120d84dbaf9aebaf890e366931e35b89b44dac4d8f7d4bdd4ca66aa653299fccc3434edc6e7e3,0xf92125eb2f375c17acae2ffe24ee592caea3a372d2e2f8ac54bee592caea3a37292e2f4fd1cec2f5cd22b157252d592cb696da3c45c5fcd882fc4281cd88])) (by decide +kernel)))))
  have e7 : 451 = n42d7.length:=by decide +kernel
  have f8:=S n42cfg (nx:=n42x7) q7 e7 rfl
  have q8 : L n42T 8 n42d8:=(A (A (f8 n42d8_0 (G 1460 n42g (Y n42j 562 2048 [0x189a86954ab4e02329a5de0543028a8a8b4c1e95d75d754ab49e7e93cf3cf3cf5d787065fe0e0707e859ec1938bdbbb760e0c64cc1c18f0695bdb0707e2d8383,0x11b49e7e93cf3cf3cfc57aac75eabb974c107aad7aad2fc1eab5eab90aad7aac65c5bd355ae318f9847cc23e611f308f9847cc23d5631e6bd570f4c3d2a9569,0x13b93b3ae47114e6973ac679d894e370151c35de808e120d0567bb1ef9d7a609de6f796a38595f91b482748c09048da627ff48c09048da4e46934f2767181209,0xc49e996811d4362624d89a4bf2ad2cafd11ddea3986ebcfb3ef5d7c459128da7995e654a89272afc2edde93de939dc2de16e71ed1ace49ec8040180c053dd525,0xefd7ea1df91df2c5262764ecdf874ffffe976ed1bc89fa5fa547511cc89898989b75e8e2265c4c4a65a65a65a65a65e3e1dd7fffae4e467224e1ca98969789,0x106576edda3e8ed2d1e47696edd932932bb265265764caef1f0eeb4a338ef49effffd7777b115d8eecf265187642ed86c2198b1dbbf545fbb66f1503aeddcbaf,0xe3a61e95cc4e9ffd34974aeb91157312d36e96a90e1ab93624ada32dbf092146684890ac1241912dfafc68c7e74f965134a46868c6ed1ec46f1dc4bbd9f67065,0x12a472a526f7b2a4a93adeca92a78dad980dee037bbd5efd153701bdc06f681bda06f7bbaf7a4e5cc4c4dd2dd2a4389062e626275f481225a625128944a2512,0x198d95e631d798c643af318f318f31fdfd3fd3a3bdfe9ddff13ff1377e9fe9dd12ed24476effffdddbfa7fa785df10a073623fede6c4281cde4a92a4a92a5314,0x7eb85c3f7fdc2e13dfe8e27fa4b879c2e139204392643b93b3e2bcc63aebae98e2e92a0ebafa59d70b86d3cf3cf3cf3cf3f3abaf31475e631e631e631e631d7,0x4e893926c391e4e49dbd9f15d721d75d74c917bd95291e2ebe7765b2b4f3cf3cf3cf3cfceaeb8c0ebae43ae438477bf4bae43ae43ae438477b3d5d721d721d72,0x3fe93e60c09061c9421dc9d9fcd12fb95f4975f4975f0603cf3cf3cf3cf3f3abaf0971a2a2a2a2a2a2a2fee8a8a8beecb65f7ff65b23b7ff13ff12f9df65b2,0x1d272579a7927bf9bfcdce3da5e9c93ddecebd8f4270e40200c2db1da70c060e80c0725201da9dfdf60d03b13704ef2ffc8d9c4f7df84f763df3b060c183fd1cc,0x572769ceacea3dae793af9da47d3b9d2d69b1e9200c34d8edd2306a71ab935d8f3a2665e11ccc8a7159a31f9d3e5cecd271a31823ac7bf7cf1271ef67c7c3ba,0x1c7ee977e1ffc77531cc7bab8b8eb8ef331d2749b0aaf57abdbeb71578db14c0218c00edc9476fb0688632c774df43f786ed72b93b938e987a5728fe3b5c9dbff,0x7cd151527e6df36f95490a1efff16b75a4e4b534f2767f3454549d1ee575e8d75d73cf3cf3e406dc3f257e68dcf2efc8ed1511de68993a93f36f9b7ce014f069,0x7cbba9a52a4276afc256fef0e8249f2247d9f77cf8f7d8e9392e4d3c9d9d524487bfff3454549d1ee74975f72bae79e79e7c843f37bcba79e5df97fe76e9de4e,0x2b989d2ed728ee69392ecd295a692372374a5127c5cc4c4dec7d3b9d2d69d7d25c89698944b4c4add3128944a24d529435726d2991294612653f896acd18fce9,0x1f0e9c7ee9f0f851ec3b789dd65c5725cb757171dbbdae57b1fcacdb93caf57b7d6e2af578c0a7b1618db149f957e4fe8533d0d1dd37d0cfb87a573ff8f861e9,0x7fd28cf0def75a51b4ffd3e1f0bbffe4ecfe68a93a35d7bddd7b1d75f48f3cf3cf90a5921f989f34aa79e5795f3ff03f0fafff2efcbba4fcdbe6df3e1f08a7e1,0x3e6df2b9c74e3a573e189ff5c9dd65d3f17e2eeb4ae47d23f9d3e74ddf75ffb6f5cdbedd36f57abfeb5866ae4d79934c389f2591356570ef4304df43b7c3f0c3,0x3e68dcf2e9e527e6df36f9d3bad30d72b989ff5c9c96669f34549e91f4ae47d3b9d23e9d2d7f3ab93f49e7c835a2d3e749a3197fd3e627ccaf257e6f7905e6d,0xa328f3a1b4ae5968d0b94b4158dd52849baefd7ec7bed2aa8bfd1b4ff4a7122c392e43a8a8b4afb9d25d7d2d2d23cf3cf3e41e8487e4635cc1d169f34aa7989,0xe95c9da4e89893a53a54b71284b924ca1a149d07469132c491126c5b2a4c96d25b692d25a4b49692d25a4b49692a254b7299ca6512c416cf9a12e4f257e4d,0x52945964870e4b70ee4ecfe68974aaf42baf42baeb2c79e79e79e79e7a5575f6bf34544f425152c9e6893be46df9a2a2cca8f456f9a2a214f747bff4673fd2ac,0x18371a8d649bdda51ac4cb34a3e9131297a0d06f06e35b72c751fd3cd88d3885039b10a07334b0d7031909b863b884dc426e2137109b484da42565965bfd1d4ff,0x23ebda17beeb3e26b70b0d53d190cd864f0d53f864f0c53f2cd0a8786b2de61af61aab61aaf24260ddaf371a60df4afc9c1bc1b8d75ed64c32ed31313a46837,0x380aeecae8f49695d3aabb6abb06ae93aba4ea4e0cae93aba4ea952a54897d1da8874435d5759f4f96efabed9b66d9b6611574937b952a1fa10fd087e843f42,0x1c27df09bd3070927c249dab0927c249d5d5755d574604a66809b87505dc61d73737326b988d0d50d8cd28d56f6fc6e0fd1186ca3a3a8c7ddc2ba6abb555d195d,0x1c4abc2709c2709e1c074363ae1c382679adbd5e1adb97f80a7baa151e0efe06651d17dfdc317cfb3ef823849b84f0c24f6137a60e1384fdbc27093b40e184f0,0x783409da04e75685ad0a2ee3ac474559565595629abd5eaf6ac749862d5c0cabe18a388ff737d89f780ab34abe59578956d4cabd8abfb11571576f2aede55ca,0x1beda0d068342e70a698e1b9df469a263c21aa1fc74326c83ae17b7fc313bbfcb2bfe6e6e63ecea7d9d5fb4243438340f34016832d01d4ed34176813b409dacc,0x6856ff2cb707285e5a17de85beefbbeefbc029b3788eb14db074cdc0efb1cb06eae1fd5eaf57b7c7de0bec02fb915f78df60df6cdf63b8df77392dd7ddbefbf7,0x1a1685a1685aa8bf45fa6a8363a96dc7488e911b8171374b9fdc2db9f689f7cbcbca8f2a3ca8d0b52a234293d0a4f450a4f42939b42d5a151a172951a1685a285,0x14d32e86d3b4f0d445094450944509445094450944509442f5a769d7aa23d4399e6799e6799de9499c62671b69d99e67701074eccf33ccebd4eccf338a7ba4709,0x800074c003b7d8200c80652e2003000c016f00f70086d3b4eabc30d3b33ccfb1b10da769e1a04cf13744031b0310deeb4ed3a66946d3d1b4f7274628da7b9a7,0x1fad2c318b865fe18c64f0d53f864f0f6ec3661b30d50f0c6335af30d7b0d55b0d55c77000000c029d4562680001bd3108e5e326c1bafb79be0057abf157e000,0x59cd96fd2f384857ee57ee57f61e955a552ad31313a552ad29be2729a538489894e316efabed3b9f4b5f5afad7d6beaa55a6843ebdd23f421fa10fd087e85f56,0x9b262786a9fc32786299b26359543c3afabef30d7b0d55b0d55145057c264ac679f5126934999933233c0c89d25d42739ef46f95efee5462c959bc23512b4685,0x7d322d988e8b59a0ae1c99549952a9370a4d443a21c98ad9934fa7d74354aa4dc2935d474745ca954997a57c2937bd0bde85eebda17bbebdf75ed094c99515c3,0x82d3af621d8846c6c846c868a084859a0859216573d143f688ce27889de10b5108d8dd146fef90efef90efefefd14447bfbf8b24ec93b220bad033d142d7e99,0x8b83cc20ebfc17e85fa17077a0c783b45c1da2e0f16d2325201d8e3c13d945d81181d86d81d81d814941bada81d81b413c5678154f3607168198bceb7584c1f7,0x49c5938b83ab07560eb0c1706c8b831e0ed170768b831a40d22e2e247aaa122e2e2403b48d81d815f935e441c85d75d7b8b89079f20f3cf04f3c11d75985c1c3,0xfa17e85c1b9f82e0d917063c1da2e0ed170632c0cb17170b12aa0b17170b18155613fc778156a180bf26bac41ac52692baebdc5c2c1e7ac5a79e79e7c82eb30b,0x575073b1efe0343f0b645ecd42c116200840160c00b7b500583002c0509013bc0a8602eba858c2ae0a0c12ebaebe0c008f3c15a79e79e7c82eb341dd06ef60b,0xbb6686a212164efbb657517b0b63d36762d916ef3211b81b1ca1a67806d8cd206d80315dc35b5606d819c18fdb35b0bd8fc03d81182601b80ef404702f3ad75,0x11637802c117010163dfc0e6f9b6a2121a86cd4ed43c2157dd90b26c9d9db2767632bb70d6d46e06cd43d2685d9fb707731e3bd9dbbf5f557dfa7f8ed5f99336,0x16c2d1768b8080db02a1b0caedc35e01bad58180728c9010ddf0202923d0d8c8040c0b6c76e01ec0a91302ae05548ef014e8bfc0c0aa301c06467c006f03785bf,0xec2dd8b7e2dd62ef41c1c1cca6568bb45dc3adde00d786bc6cd66a888edd756a0eb83e4db0836c171f0fadbc79f78fbc30b185de16ec5e28383bc2e0d9bc2db0,0x1e16935068e5d2b3264ee3cc9a4aaf9d3cf5ad3d2ba5a542ec2afc7bd43796b1e65329090b8b8213442c0db02e366ac083e4e6507321f0f973cf3cf3c61630b,0x3b0b373b45da2ee2ad40657461ae9350360f03036c0daf726f378379baf49347c79e79e78c2c617545924922ea02e0fd5405bb16ec5bcdde6f68bb45b4228c42,0x5424bceb16c8b69742f6166a8b956cb46abae45a1ab3f1bfe1adce30d635d4292d55ca6a06de5b00dc051705be173cf3ced5ad34f34f3c61630baa6f942ef0b,0x295a1b1f1a59a8bfa1affd435ee71a01eaf41e628e9bb73bc995dc30524236a0d557321672b6469147cbc3f0b685ec2f35170db76b7c1e5e3c6de29744652a4c,0x1db9b63ad74970c2d91740c2c61629eeae18bfdd4746da81ba9f533a8dee32e35f0a37da8525a5152e1b65b02edce955d75daff3542d5a4aa552b9d58f18f3cf,0x398d76dd6f31bcdcc65dee185c316d77c2c405d2f988d0d50c2068d553f4a19d7b0d99d46b78c5636c6dc6d415db8be35c15dc50d082413d4c53b8dd4edbade6,0x2b2d7170b2cef02a1803af423ecd75d75ee2e165ad68f3cf3cf3d75e0e0fd1b9c1c1c1c19b9da2e0e0f31ac6bcea0aedd57857600db9c5b42c616302548404fd,0x1d85192d6b131bf90241370d7f9003b7f935b7f920b7f97f2b7f97f2b7f97f2b212e31189304a8598926d2d5f20dfd71fd57e0dfd71fcf5dc6feb8fe596b8b8,0x320bb0b49d08b1f679e7948ffdff6bde5d6b5c7d9c82f20bafc9cccd4cd70d548404b540b28e8326680904dc35d86aa262ca360df5dc1209b86aa1a28f8d543c,0x1b7c4ab7c6d6f8f0c2a9283ecf291e50f787d879090cf3c6e1ff3cf12b1fcdcc8476c730aba928b8fb3cf3ca475e50ebde1d7d97598fc4db73ccf3cf3cf3d790,0x3546d96fca097c6d96e084ec6133b13c4e0939e100511bd9aa54a0473bd03e8e16097c27683684d96e0e79e205c73cf12bdb1373214adaab7d6e26f8cf3b7c4a,0xed88bfb62da2a9c53e7e8815ab135380ab008f044f404a4603319880800518080d91940cadb3078e52b0e80c0ab00ec6ce051cc04e70133d00cb79413ab0013,0x2881761be0ed4b476ec6dde21bc5c3bab97872d51beeae5c45f1beeac4efbab95df002f03739589919e52389d815d8179797baa56d8b6c4d4fd17fb238b32162,0x116383b03682363745145078e5330e1b1ba28dfdfdfdfdfa2888f7f7f3cd1373cd9cf3cfdcdcf3e16c0e63306e6ebd81df077c16670846a3c11e08e24716c8ca,0xaf79de0ec76c2c706c679d89a819144807638f48aba9e2b3c0e79254f3604dc5a0661d7404f65176c904fdc1fa0ddf595d5de0a4971fb66811f4835a9acd04d,0x4706c679ceddac0dac7aceaaefd6729b9a068089c7b098cb0e3700ddd03408b701399fb6703a068040200c3dec7ee77d1dbbe8db5f8efd6feabff59cb0b095a1,0x785b353f45fa3b1a8e79bada9a9abc6cedd823d8239d9ed4e43c71e38dc05490d77a0227034027b2010061ef63f73853dd00a3b93b3820495a15ef518347b0b,0x147823c0dcf29cf848ec8ca4761bcf35530d673e0ed50476ec6dde79bad1db878e5e1cbe06fc729be33cda86fc6cefc72bb])) (by decide +kernel)) (f8 n42d8_1 (G 1460 n42g (Y n42j 562 2048 [0x24b76a69be2a587b00d474046a9bb7a459143a94f404d211b2b646b234c373c0cfdfc7bf83cbc78dbc0c5770d79d6b0fd0441826b54adaae77871f96d85ec7f8,0x4f1ca721e394348d321545370f1ef75eefef89712e25c4b89712e25c4b89712e25d9ec4d9a9ad6dae01c551d0fee2752dd5447773614ac4d8eb1e6861cf12dcf,0x6888f7f7f7e8a223dfdfd81d81f46e798cc6642076077c1df04f6a5e1aa961b1262a688e808aa1899e45e8a5a2a09b29a8cc8a1d4a7e027b6aa662a88d760f1e,0xdbfc4a05aadfe01b7d8ede7622995aea218e79e79b53f05fed541cc5b1f87ed8705aad06db7f8059a27c3633d13ea284a739f5141e395443a8a06c6e8a37f7e8,0x1ba1dc21b34b353f45fa25fd8d990b668211b3259621355a3f68fb276cf3c7862c73cf015ed80dcf3214a05a81c4e55731cf3e4e239d7b038abf137c679dbfc62,0x48442e9f6995d32468cbf322fec8ed3266e67edccb6a2653e9f342288b32d9699348b4734bad87ee1f3acc993b0fed321f64a23ec9e51fda864fbacf89e3b43,0x7621ec36e9fa764f61d8327b064edd3edd390887a76a3485aba7dba7dba764f61d3f61b74e0502c4295511bdbe2b6e9f6e9da80a054ff2a817b0ec19328d216a,0x1685df5de9206804753d0af2a1f48793d52bd52858feaf51e89df621d887a7dba7d88485aba7aa43b10bfa88de2b18ac210b510edd3f4fb760c9ec19242c9dbb0,0x8fcad0af2a8f7b472858fbdde9f1dde43be462c4d48e22b68ef44bf1ca0ea5955ac37d5ea363b4f547594994ffd5ea77bbfa2bd5eae8a2ff451f7d147df457d,0x4f3eee0bfffc13b76ac26f5fe447315c48f515bc9ceff21bbdde9bbda4bfdeab48fd156b2251cc465deef5195195194fb4653ed197119b75fffe0811c9de6f4e,0x339dfec47515c48f515bcd8d87eeeada1f77ddcfb2a4548a9152d82a4548a91522a52904af5c7495a55c20c667410fee2836136813c440a560fc7c681a187d8,0x56769067e33f1ae2f0cc8cc8d7133795b851a850d7168d708ea44aad8aba203501a80dd89481fd25fab98aea20d86bb0d517e890effdde3cc52d102b1881fec,0x2b06351950caf23552f162c5891aabb9b0afe35df6e76a32cd5afad7d6beb5f4654335a1400c7e85351fa14807e8550a1fa154287e8550afab7d9985c3546ee7,0x2b0a2be8b2c090c657b16345961a1ac32cb7d6beacf89c3187e7e7d67fb3326e8957dc4659dac1900ce660ceaa0cd68961b931f1adb886d55351950cd556cd8,0xe0c0b2e637199dceddef1bde930a78f2bd5edf5b8abd5f03c0318acb9caec5b8d8a4fcabf27f58dc79fa23b8b7c7d9f76faf966ad2cd4654a902cb0e4319574,0x15eacabaeb31f89e79e79e79e79f9d5d73d5e93a108ef62d8b1de9c1c5b2708ef7fd93f868245d6b5d75e417905fc3e1c7ffc3e189c7ee3e1f0ac9876f139664,0x13cf3cf5f3abb0b49c35c23373cfd526a84749fec58f7975ad71f676af9d5d666163e1f08ffff13ff138dc3fc49cb361cb2a724edecf8aebaebaeb3a2f7b2a47,0x55f8abc9f013ec51da47362c0c75fd57e3a4ece23b8290c7f70edbc74fb1dcf3a855a855cf3e16c71b990aa1b1c3aeb3e2f9e79d2693491d75d73cf36dcf33cf,0x23b036bdf8eb2d7938e581851d6875a1d1c7574c75afb475af1c872c474721c962b15b5311c872c0796f45ab074f35f8e01dc1816bcc4e5b131ab29e578edbf1,0x2d7b5ed7c0a989cb762db98dc2d98735ed7835651b5ad01c55edf2e9ae9dbd74d629af6bd74c7415d346deba60dbec76f389c531d64749c723475af7a9074d,0x11bf1cb281d91d91f0084ec6133b12b86570f6c41cf3cf36a7e0cfaa8398b63f0fdb0e0b55a0dbb780716a6b7262390e43b8b5ed7e06bf022a6202b7e660756a4,0xf0b69150dcc852b6aaebd963cf1b4adbc78cf3478227b3cf85c2d9194901373cf32123281d91aa09e3971c3b3cdd8d9ceb75ec8ae18084e70133c6f8cf309f8,0xe383498557abd5edf5b8abf0601b789cc805c003b7251d381a3bec47f6fb7edf9e7280b573cdff447717245c533cc0b280be251e5e33ce578952bc4a95e2578,0x11d75ca9575d663f13cf3cf3cf3cf3f3abae32c57f2955d716c58ef560e2dd0583ff7fdafb7475e86935f3abe75759b01d8177cc7ee2ef1ffc6ec180ec6e39392,0x13cf36dcf33cf3cf3cf5f3abb0b49c35c7d9e79e523ff7fdaf7875e8458fb3b57ceaeb330b05c3fffaaf9febc26370febba1cbc61dc9d9f15d75d75d7945e15c,0x279eef77dafcf3cf5d7a07315e931b70d75c5b16397c716df847ebe9708d74a847ea3af20bc82f9e7ff57feae79f0b638dcc8476c70ebaf38be79e6baf7875d7,0x485a8851f5f54b7ebde2296cbfa37f7f72dfdfc4d0b9990bac8059a0753b411bf6623b5961309deef77bbd11b1b1b1b7eef77aebaebfafafa8ebbf1d75cf3cf,0x1452e8e03bc3110b510a3ebea96fd7bc452d9f5a28dfdfdcb7f7f7f133899917ed8cf429d4ecbf1d6bf4fd988ed9f1ed867c4babf66877c1937ecd1c077862,0x3a9d4ff3dc525a6193fe74c7f3a5bbd4bbd4faf53ebd4f57a95f112fd7afa6011da5af7897ebd4f5e29da5e36f715a9f7e36fa94786c8aeab9d9a1df0452d7c4,0xa3c896c062fd897eb4b5f712ce4bd4a5c8d923225afc8be625fad3fc4b62317d44b92f24c4392d7fcd4af7897ebebebeffe7f7ff3fbff9feefbff9fd7effe7,0xbf5f31da5e2a313b765d45d4ecba8ba9dfb9757bbbc466dd024ef1d823dffff8fcad0af899b99a3c43ad6ecf0eeefcefcebfa7af5276a4eaba9f5ea6afae004,0x3450ef87afab008fddd1ebebbefe23df77fbefe266e67edfdb7ecd03bf65f9efab344463eceffbfab08ef7aef67d9ddbb607383b64f83b2176c3a10bbf5f54b,0x3986573b278e60b0e6a6aa280511b5ef01dfdfdfdfdfa2888c1dfdf07df7e23a28a28a3d234514447450ff86cfd755cecd0ff83fe043b3f21f5f5f5f57ef14ef,0x766a47d269c2121217643b555f73df52f764b276aac9d99234d2dc33ac8eae6de8dfeab3f66f252d594ecd439be85927b5357dba28a1759f661197501476051,0x1e3f559fb2bd63236f1769d54ef16a9e23d68d46182cd898a3f0e35b80e7db9e7dbf04e1187ce0ef6ab3062355ffabf615184cabb7dbfb6fd978a60f362121f8a,0x66041856306195ed197ecbc5308989dbb41b0308182ce1c383b607383b50f269c18186030617ece1c3df52f7c1582b0560ac143182b0560ac15829d6c75d317a,0xb36cde23b8e01dc0ecf78bb778abd5eafc55f82fbc59004f3310060068bec9f11d39c96e3adfbf6f76ed5dc2161f08625462111187feafd85c6190606062624,0x1a108dbe8462b7d08b7bbc04ecd938eb389b893dcc15ebcc46e0b8e027c15919c749d9b1f17ac17d621f05a118adb7db6fa1182e05653163811c960e9b163131,0xe2cdb36cd8ee01d5673a648a1de9b11d4714712389148a6bd8b44606cc5db1b8c666370c5e3b76914d7b158ef10de2c55edf508a116fa11d35bd229afa11cb6f,0x190cc81e4352330cc247bc8b64679f0b69c533ce01447f190c64133cdd7b31f92bc4a3cbc679caf0d5e3c4af12bc4a02d5cf394d40502d5f12a54af12b1e998d4,0x410205bd05fe0805021c13409704682368c11a08d8a415a09b4d990ca4a7c902324922d12c670991c35246a256c6db0bd23dca46fee5bfbed4e47d90924643f,0x5369b40d5035a5bb598a3a6d64d8036b6b50470205bddec04890632693a23259aec048682046ef4ada3bd6452864734a41914828a6298a629f78a7de29c4143,0x3a55e457b0a4522926d12b68a0d86645bdd09cf1aa9989bd880d35d80d121c64d274464b137b089b249efa97ba994cd54ca6533a88ea6148a4b148a436f14daa,0x37961f0b63f7adbd8806380ac100a8ac0018806601d3632b19360653315df2f37c00af57e2afc001880000074c003a00080320194b8800c003005bc03dc0121c,0xc3a129918b66f2532319e87ecd0b50a532335a5ae23a2d668d9b669ad158bf708ab2d35baf62f88b2391c8da91ad89ad3f7a7e7c6bd75e194d668bbc697ef4a,0xd1e5adbad2e96b88e8b59a2f48ef48d1a34646eb91b3751448e45a24745033ecdb348c7e91b48b48acba8207fdc7fde47ef79d7231fdf1fdfa2888d67c4f1668,0x47f655b22a86c6c6786cd1451f6e8a289f2ebbe11766b66916915d410b503eabdc7f7c7f7c7f7c7f7e8a22359f13c68f2c8ca1b3425342ea94b233d0fd9a16a1,0x565961d354aa77453519845ed197459665b3be51316659165995c59f13863f3f3f3f898c9a1d31b78cee9e556e9a8cf663572d3617ac5a628ecae795a847cf,0x16fadc710a07362315bcc09d427880473d6614c166ef389b460bda971a0b898e2251bf06abfba8c15d74a83b352675bad04fb81af95f45b689921a2b32f90e77c,0x6f66dd46f6e5c6e92ed6a5ccdccdd464e11defd5c4ef74eb71e7dc3ffdbb05c3fe2569313379801bb032280b3880e2071023fe93399751f263e96969023ee57,0x84fdc1c7e8fef75eebddbb07fef7ff7b8dc3fef5db3b8eddffffbb1ff499e4ba8f931f4af654dcbe96937d6e3885039b11ff6f362140e61cf08f1277ba4f77a,0x754aefc75d73cf3cf3cf779e09e782baebc8482e8e49de0e633198cc2f7998779c794e3bf1f3089ebecf0300097e026cccc3f77fa53a9ddea2a21347248db92,0x11ffbfed7d25d7c180f3cf3cf3c13cf0575d790905d84c27fc1f9e7fea7feacc66331985ef117faa5f823aecfe2ebaea753aebaec2938e4e3ae2d8b1dee41c5b,0x17f9277fa53a9fd29d4e8e487047a14544268e491b72413f707060c183fd5acff68730606470168901c40ff82baed1662baebaebaebaccb8b62c77bb0716d9f4,0x9b8879f30d85ece40b9038ca4039c891b21390a2ec0c809db20109fb8398cc32ef9f342e064028c8a1de71e7eccf94e3bf1f31427874f0300097e026cccc29d1,0x4741c979c5af30c7196487616809a8aa2e48276e4827ee0e290da7b48492ea09e91f642498fcc492d52fd240c838f5ea2f481e40e3290d483dc2073493979201,0xc86993390d83f91bf3bb20ee9dd90776d91b1dd3ecee9f6775906e64168d31034486148c4d07e0e48f6d3a1e381a2ea104719034380187b761838805c0062725,0x177bbe71389c4e2d9c5a7a7078fb9c1f67a4249f9e687d9092f548d924b864805a6c90cc84971a7c53a5643bdd72ce0e95b4386a48df5125ffab3903c81de34,0x6e7ed06848614868340f1e656b43c0c594f3209e3cd421e69314e39e1da943d42ef46ec07a1c4de19ec762dc6c59b1381ee56abf3c7b01e1c747ae50f1e1d85,0x1cec824bec8fb2124d0e0fd240b323e9e903c81daac90d4875bac53dd1a92373903c81ebac91f7391c3c9645f5b0bd23bd38494e2d91389c6c7bece2dff5a0d0,0x642e95e4c7d21f87c2f30366ec37ca4aaf9d5ad3cf3f3b20c2612efe1e47ed1e488201c90ed52481d75d7db931ebb41f484941af2079b707f50f7875cf3cf3cf,0x1903d6bb99fac82fe819da3490926643233a4c8d5a50d0c8b44b485794ad1248b78d6a351b2d119ef516b3b96fefee5bfbed7d6beaefd4ed3488cac0a5642487,0x15da8ef7a359b938d02557cead69e79e7a56873b20bfd91f64309fb41f9eb8f330403925d798ae11d75dc2bee566bb7344bae563d7683f01c7772be74f3cf3cf,0x68a170b86e6681d364f0a7baea636dd4d1eea3a33dd45acee5bfbfb96fefaff64352184fd4ed34a973498cac0dc734955d75e8686868565e8474da59bcd270c7,0x1a1a1fae16af1c3f5d777d9db2efa2e18eabe8ff4796b31fb0d57dc4d19efc366d44fd2bebadd76dd88e6e6e6fa75b7fd641da43321fb427d451732baa2ba5ac7,0x19d9061ed746a9079bd380fc19fc4aad6b589dadf9c2e16fd585adf9bf5adf9bf5adfb85adf9bf5adfa716b7e3c3f56e7f56e3a4beb0a47d90fda0fda5c641641,0xe773abaebfd59a9c61385abc709ee0b35187934c70b85a843dc15b4e0d3e32cae34ba3c7813bb85c2d3a1e6490f35687b81ee07a7ac1d39e9313cbb85a2cc57,0x279e7e764306019866c1ffbdffdee0c1bd39adc397cce4ee9ecebaed7230abaebf2bca8ebaeb32e2d8b1df0c1f6e57675175ad75d7c182d3cf3cf3cf3cf905d7,0x685fad638542b69e7ad69f9d901da33960e4560f42afeabfd4fa44f68aff88ea75288ebb628150abf1c2308d791f0776107bc397c70a855de3bf5d75c2a153cf,0x108d7379be57263d8b83e585858835d607379be4ec1cbe39bcde79e79e7e764366d9960e6960f42afda5bd6a752ba542a15692a955f7349df4a64397e64150abf,0x161309758f4ffd7568bf44e5f52a8ed8e2c7a])) (by decide +kernel))) (A (f8 n42d8_2 (GX 1460 n42m (Y n42a 562 2048 [0xcb2868a9f78fe3f39738b8b8b962e58bbf8bbf8b42ba15d2c83248ca27aafb95c176969693da4f6160827e43e14514347f64ad85849fa7e67b0b0d055b5a5c,0xd8ba7b7b79374eec29edede0b0f9705d26bcba912912da5a5a4b692a4e5572a4d26cd923ffc7f1e7d9217a762a6b74aca59577ba67c934f2cf6592bc7f1f28a,0xce6d82dcef8ab76f6f27a9c52d3dbdbe82b387c172197285a16bda57b4fa50a44823429a4a419a99aafc8d1e96e44d042f46010cf6f6e668fb2cccbd0ac1a27,0x1d1f0f08c234ac5c06940520294b926029014b3333bfb4b5396a77f53bfa9a5d7b442d3e8419244c34944f53355fb1a63dae547fedededede427fc974868faa4,0x1923335cc463aec87892a06203149caef35c0c4062cccc45605abd4d62be809c2d0cb4228522517d21192a4d267fc422102901485cc953192a2cf1e150b77966,0x49859930b46669a332611a664c2261664c22614e4bedc25f4f69695fe9695ed08a1485728b99aafe959ffae216cb086b81880c4657955195f3cc4a158ebcf5e7,0x128114084221a2750cb429b9b25a180c69a0d341a4ae89752b66647496216b965fb4633db39b1d3dbdbdbca0a4d53b6299fd82ae573261084424c2263664c2,0xe4bbb40e619311fc7e623f9fe609747c311f92e8c47f1f988ff218e573311f9f33311fc7ec15c4f47d042d9610e82345b9081a683410884d0d34692996426d86,0x1a14c8125d1f27f9f1b353fd5c9ff91b459181590f84ba3e64b85b4c83286a0a7fdd78c94332192073e85cf3347c19f1414a027c91f039ff78620f94e4a4f84b2,0x7342ec87e0cb2e59b6ce8e03018f941ea1a0cd1cb7184d5091d0656dc7e73ffa82b7156663ec71f8fe8b7d16e3756c52d6f19ede82a0b6e0b21b7b96d5ca1685,0x165736497172051bc6f9faa278de234f47a3044192c976050b3b8ca382a382c3f7fe0db7f913149c4898979989139d79d595dede6b24cfa3ef2ded1f8ee6244,0x453c6d2f2e537cfddd1e6ee0f47a25c61a06d1e6ea1c77319be775df37bb21f7d2c1b6fff8475d1ab88e74a235711eadae460616cdd291e7db653a385d3d869e,0x377dd3ee2bafbb87317db09b6df0dd0f5e1cbc7cb91247c573a70fda62bbd5d9bdd9be2e05319bbbe6f8ebf19bbbe6fceb8cacdf3f7679bb2b75ec88165fac7,0x4c2b356e92cfdcbe5f6ef55d5ebc0d55d4e1e1c9c7001fc8d4dbb34c345043ef28a0d9cbfdfc755133efe7adff7eff5a539d4e21b91926a9fca6a6389274dba,0x3afeecac36b162c64100b161258a2c59aac2fb78aaeab20b5923ea1ac5818003e97536ecd47ac9d63eeb0c47ac47af7d63c34459dfcd65ff7eff5e397f0b6685,0x1d5bb4b1b9cb209493e6f55349b8cf5c16b24782506b1607c71e91c747ac9d63eeb0c47ac66f1175a1c8d27c7eac3f4fd587ee6b0fd3f75f3f75f3f4058b162c,0x1319ec67ba67bb1436db475093e58367771f2b5b99c576d123c7250b33c56678a3c51e28f1478a3c51e2afcf0d7e78658b1614668536b162ce3ac0162c5c52c,0x16eb6a061770dffbff7feffdffbff70d8f9c2ce1306709ecb84899c3e1f832c7b32b8567bcc25f289de28dca58b166ab35e3f1e09c9426fb5389bac7fcf2504e,0x5bbd7098a169dfa4286796599ae53b39b2ccd16c1572b99b08d8599b08d8599b0891d99b08d8599b08d8599b08d8539c1b70e0d3a17b628ade28dc622325b5,0xeb709b4bc92f35c2fb8a6d82f2c63d1e8c1752c9760dee2c7cbe6db7643efa5836dffa0e6f912384dbdc48e5711239bd4cb6136f332694e4df66f1303891c48e,0x1e394e398c6671f56ff6a06178027011bba53d6f5bd774ab848bd7f0608c3dbefa3beef47ac8a5e4d89760c5f66c7b90f87df4b06dbfdb7163c5b7163e5ca4d79,0x7163c5671ca2cc58f159ab81960185e009c146d81667c50b2f357086b11e97972599f33475863d1e89793625d81438b1e2b20ab2ec87df4b06dbfebb1d7c8d14,0xfd95fec318ccc8d1f27f9f27f98c664ffc8e0ec990f87cc9140f1390ffa829184ffd42ecc64fc389a0a19e2bdb5d588978630c7742b9d5ceb3c4f2bf662b0dac,0x35fecae85c2cddc99b772eb772eb9d57fb2bfd95d0c93163c5b7163e5ca4a3cab8a0789e3daf2c6491892227f0e26ba0079132442f6dbdc58f9730db72eb9d57,0x3786bb95ceb22c608bb95dddcb3c4f2b9f6fb3e2dd7b6ae5bbbdb572da9d9c356d8257770b02bc2a1fea00ae389054c92312444fe1c4d742e141942de389b644,0x71ec6591324227c244dee3772e5cc36dceaeeee59e2795fb0c01f22d916a4ca4c0df46445244503f12cffa829484ffd42f0d77613c9d63db35d7b6bbb7c244,0x227292c9c5c6d964aebe8d14bd5588e0e0e1e0e35b0c0d5f97cafcbdc5eedbcbdce05eecdc332f536e2938b6d25f4e2da6398f140fc4b285e58c92312471393a,0x182d9fd567bf2f95f9e98f4c7a63d31e98d0f4c7a63d3667aaccf547a63d30d1938ce52aaf0f041fc8572b8524524b271f1a7071cd1a3ce243e33195c2523607f,0x9fc834343495975491492c9c84697eeec16bb9a4acda948db9fc4e525938d8d66a4d4dd0299d6da959f356cd182d77ab56aeaddeabaa8caac4686956adbd5b7,0x603011380c065b4cc7d8e3f1f643688f9a688f9f5add591eaeade2abac7eef7bd5b6bceb705db42ddf95aafdffdb7ff6cd5d9dbc9517d5fc70e523889f39588,0x2a3b0b8fac935dfb7b15c7136b33a9bcb528fabab98b551c0b51db6e9d15cc75eab094d25fb6dd3b5470180c7e501f4ba34956e9e92ee135b71f7315dd9a4cd6,0x9b3e3e3e2114cd773939b9902e25e0502bbcae6fd39fa205f397a05f397b3846640a6262f3601560c4cf160c4c62634c4dcac1898d361898bf32f3657efac57,0x14335d53f885413ff630cc15ccb331998f802978159c8f19029b00b026c81029b0d80560d726f2e3a3437bcbe92f0c0a1814d979b0302ce0a6fc6c20bd5906c,0x1b6c4ebbb8daf1cde6d6128d84db0c44ab1508b058a5aace639537732ccc66633ec65e6b9e081374724ddbc729eac460f38fb12f331a74b41fbb1039ab51a2e2e,0x1e4ce45f485f092ff092e65384a63bf90be90afc5f351f31d84ac0f01eb026e22846c81374b1ba490b7af1df5eaa7e74d3089c8592e16f33c2b18a799d6de2fb2,0x98c75db4cae657f8497f867bbf57ca131df877edb7aace9c2528f98eafbfd7e58f965f2342fa42bb371565a40deeda48a911517bb36a3e8caf9c2f4e2f8c6349,0x497d0dd9f4cbcd76a873756bbb662a530618a9988b8b3117c989743172e660fb9988b94c63ea2efcc72adb2b1cadb766e2acd3796bb222b8fa36a3e4863a8fbd,0x294a6f55349b8d1fbbdbacfadc176d0b77bb4fb5f2b56beffede4aad9abb3b6ffdc127920c225225225665cf333c3094395c1850e5bc352618f8e2c7d11926,0x6b998962ba5291ac196150180c063e40f48d255b8fe85d92edad91b71e89c060324a66dbad8e3f1fd16e5225bb84a252a0a3eb92b6b8e7e75b7935b82b48f056,0x1a55e5fb0c2399aeee67713309c55c255fd15ff423b0cf5c8abe7af92bb8576708ccc24cc545615c25615abd60cc5473583312bf3583316c2b0662705833164,0xf39ebf5c3eaf79017b1607c4255c256f5bd6f57c0c25a6ad5f090d9cf5bf3d5e1c24384e7adf9fb08709f8f8f8672646613915c2722b57abdc8d929d8651caf,0x875aaf5f2f32f35b5bccb5b5b296fb997997994c7ffe1ebcc70eb7200eee02b75f5a02b3eb5f8023ccfc91e67d79f79c8bd8bc95abdd72b62d59f57b179f2bd,0x998908510fd92b6160e026e8e6132bbb252e5c5da86b4b4b442d10b042c2c33fd982b8f66633ba1735bcd6ab9724b48ac95bae4b5acf39fce7f2cf21d698faf,0x2e2a4130c65888cbb45685a5d7aeec64b820d2230618a9da47f44c2bb430d3311fd1ccc47f1fe6623f8fcc47ee0623f8fcc72a65e6b95a4d123604713b7e243e,0x1bf8b973bf3ee77f172dfe3ea2f7f8bbf8b576865a5130075768d369da3322ecf333c30a410769ef6f256d2f0ce09343ab4dbed1854d369aba5c0892752e04b2,0xb328670ad850ce2ef24c639c1c4b9123894e2ed85c93067129128728749f60c49567833728e36f3885b4a0591967948cb39f724d7f177f167117177f16717e7d,0x103f35ca2a4345d7aeec64a0e9069518633b988fe3f311fe83069a0c47e699988fe3fccc47f1f988fe3f311fc7e63955670ace254d501670ad8538665cf973e5,0x16a318e54ddc7b3319dd0b3ed13663d0cbe46b42b9b41a5df23591a0f462ab27e33c483d178641f31d0db42a19e1da185c69a0d341a52bd2216954bc28964e32,0x314637a08db91c4e648d9a2ba8d084343af3246cd1934b78bf2addbdbb2f84dd2c6e8a4c32345eb2d39e54e362237bb584a3a42dededd034b7b7b7b740d0d20b,0xb377266e4d9fd9a4eb975ce889a4e6d8a07e25942f2d8a4e2db776c4bccc5b69fb282873479566591324237762263772e5cc36e7f6693ae3d73afb00f58709e8,0x205ddbbf34db03c1dfb6e6a3e63aef5a62c2560795ccf75f0a279ffea1a0eff50a9030d1a4abbb2b9a1514f1ed14fd94140d2ee6970a0c89e244237762235290,0x1c6dc176d0b686841a9c6395377728f98ceddcbb3ecdb766e2acd3bda6ea405e4845dfb1bc5f15a21528f55306d25e5aef1f58e28332569e4cdce6df8497f8497,0xd508f3aa2773aa2a8cea8aa33aa2a8971047018089db8fb1dbd415baecc7d8e3f1fa227a0ddde3f77b7cb706e8b56de5d6d554faab6848e26df2d6147d0b685b,0x244ebb79db48e76751e2c78d2c9e2b143fa979f17b9a91aa39e748d86d3b3ae4ab85e846e78df3e1e3c91e7c508f1b59664fd8f1dcaa2a8dcaa2a847543f33,0x309315e62b31c0cc877633be67729f2bf33b94fb618494fa89dd5c24eead5e7729f513b94f9c0ee53ec87730ef530f16303e37c4da36346a1c58f1227622d112,0x801abfeb0e12af37096384e2fb2341c27e15e1abd5ec30969abd5c24f8c67ca7612b12be95797ec309c8ae13915eafc909630dbd28d9865fb57a028d8612acc,0x6eeb43adada6b79bbadada4b7d2f263e401eb4021cfbe50e67e6b75f5a01f40d4506f7ebdbfc99dfaf79ceff5f5abde6ff9adbf572dfaf62eff9bb5eefebdbf,0xee083841db820e10754107084b310754cc41c09cc41c20ecc41dce620e5ecb9f1c9be4df2cebeb79ada724d925c81d6abe43975f5aaf9979ad0dc3757cddfff,0xe240261f50f62012efe77d5404826a6224ee797a9a5afff41b12a2a7b5ee5ea9c827970c531d3dae9ef5a3d4cf876225d4cfd893d48614e099eecfca7e20ecf1,0x6cbced5a67d5cf6961614672294ee09f913b3c77089c44edc227113ad089d47357699b4f322751cc89ce19913889d2e7c626eb9b7c1336ba8f7ea8a1c536409,0x1b8f5cebecd277c626eb9b7c7336bb45768a1c5a7cbda11b00e8915768d3a2aed3123338634b8110e2a5c1d0ce82b4dbed188cd369abc53253db39f15a3da11b0,0x771273caf18b30dcb308584297300426ca1925e595c2102389325b592f0c29fb283fe9494795780213650dede584e8e255a0dc625aac833772673c4f2bfe986d,0xf2722fc06b033207e3e16060b142ae10039063c08c59c7e3ac572901e931d1462c5493e59630eb8fc7727060287e900fa3accf878f2599f142cc6d636a07cd9,0x4cc5fac9ca7dd54490107dd3ef315627362721a8b83a3af572f1f2e7aa9e93a4b12c4e7ffa3e8f2996b652020fb42c4e67dea8b91f9f399cbf906fce6b28e1c,0x13802ce03382250e556c29c1c30a7129c01605c1a92bcf9a6e9212fb95096794e36f3802c0b8b8b8b8bcd85ce58b94e22e2e2e2ce00b8b940b8b962e2e2e2f12f,0x186f63d852cdba9d47d6ca8633648fc4d5abf906fcfb47da3ed667deccfbc7da3ed1f68fb47da3ed1f68fb5f129b94dcaccaace159c4aae502c33831c3614e00b,0x16698cb1658d2c4837dd06f2e0e294fbe5511f5a5e3e578726ea93da13c5a1e0d4b30a9e92c474d588592a335b8faa8adb98aef07a3c941e92dcdf6a7137590,0x131828726580e420471264b04fac151f314c1bb60a8f7b66089b050bdb5cbb3fb349cc1b97306e4ca398a48896e3c7538e4e841f85f44fa67cf32c69d23629e,0xdedad89db42f6d9fd9a4efaeddcbaddcbae7444cf173fe89ffa87d6420471264fd605e62af9d7ce225edaf6d98acfecd277d772eb9d28e629224503f12c996c1,0x4bd8dd24194947957c29b9f24c6d5d7df054c6770ce36e6728e6728e6739cce1c9700f13c40fb66ed90811c4993f5dbbbdba7eca0a1f5db54b3eeadb0faeee52,0x78314df05c146e76333836d4855cce0db33835f82d96ae6706bf05abd5feb3bb1f07826edbfa5ca3bdb2e53fa5ca7f4b94fe9729fdae77e0f04ef5db68b1ab6d,0x105629be0a3c5cae2e02bc1360a9b75b1bc598f83c1376eef6feb14f31f07826edaa69f7d6d8857772b1b])) (by decide +kernel)) (f8 n42d8_3 (Y n42h 562 2048 [0x16666becbd2db65536cccd0821033333342f78420b4bb6fcedbb5b333317bb6ab821082101080600cccd080bdc0430808420372101080]) (by decide +kernel))))
  have e8 : 193 = n42d8.length:=by decide +kernel
  have f9:=S n42cfg (nx:=n42x8) q8 e8 rfl
  have q9 : L n42T 9 n42d9:=(f9 n42d9 (G 1460 n42g (Y n42j 562 2048 [0x9dbb4738e7b4738e7b4738e71c739e39c7f5e922433522c4653cae3891a1be5bd44873d79aa76c9fcadd47f065e5a648136ef9ca68ee0e39edf1e7c5a95bf9,0x13b6a92143b68d61db4833acaa91f446f11a448f11ec46d0ed9db4793cd124890d1dcdca3383a499a48e25db94750749bddb947333aa97b68e71cf68e71cf68e7,0x2aa8576eedaf6edd55e89aaaf6ed8997b76eedaf6edddb5edcbd3ad5819a4f035c909e062681add2781ad484f0358d09fd13ac884f03bb64f03f04f03faa9224,0xe66e939ab74dcd6ac37358b0dcd64c3733cb33cb349b15552781c0e07d5f566dbaa49f2aa4c89425513756265f32e8694643a34972eab755b84d70b6f724e8bd,0x8b3734a76f817e2d4a62c433cf394aaae7995aa4a50dcc852b6ab72afb9e777dbbebaeefabd54bd37c679af7c4a5ef894bdf1b2f7c78fb72f7ec477373ccdd,0x8750e98272694ed1ad29f8b5299b6a53ab6a534a76a534a76a534a79d906fb0646505b8b8325a82f3f267898a39989867a17d5a5982dc944bd0642da64bf12c4,0x137357b361907534db258895e55bdbc78f1b55b648d699a1a324b9546ca4dd191bba65835a5b898e1a9727569760c8ce0e9a226483e166a67898a66c3a0f547,0xa5b89ca1ac367569be0753526e9e2adf8ab66d5bf1e2ad9be2add5f156eadf8ab6d556d93e2adf8ab6dfa6db76f4d6eecc66318854d3a4d96ccdaaf57b26b85f,0x1029b98152b4aa054d72a817d5502a599540be257895c2a531c86b33994a4c95598435364ead38c215e9eccbe1a9b61a9d26c690aaf57b17d7ac469139c4e10d,0x2ce61a9b27566ea7780502d55ed11ac4f513ccca4dd02caaa43b97cbe9e24ae152b851bc2a54a3765016570a952b8517e570ae152b854ae140527aa056353ab,0x7de84d14277e84fbd095bad2a13b2e3234d9b759212568cae59b1ac89946c47ab65a65133d32b2e28c8326684fbf867c7bd0964dd3765014dd3740b997d2ca5f,0x44c8a779544c8fdb36dd96932ab3f6eaed544c8d56546c457bc46d147c517364b91474d84c261b51504cf1542889ef427de84fbd0964fbd09dbdc4c8fbd09e5,0x15290dcf291bab7a85273dfc7b9e5e33cfdfc23efe397dfc51e37fc7bf85ba6e6e36679e66ee66ee654f3698dcd6643733cb33cb363b3669f3613222645a5c,0x4643219675addad6ed6b6d6ed6b6d6ed6b7aa6d6b6d6ed6b6d6ed6b6d6f3b21e076b76f8b5ad8f9e68d546ae79b256cb5486a6d99e794b233d5457c446f14ac,0xea9d52a822ff88e60eab62aa83b1383aa783b1083ea91c6432190ed334cd33468d166dd1d6eaa98a7e0f9abc4b1075cd153416da946a33fbabaa54f41c6432,0xdb716db8b716db8b56d1355b6e289adb8b716db8b7173b21e07b8b6f8b6e28ec2559152cd5293a6a9549354a789aa551c8b2c59555c545149c4dd15445431444,0x44d544d544cc0e23a83ab88ad60f547565073d3daa26aabc875610767f19f4271dd0c56915741f294b3075cf158c34233d6851a0c190ed32af8a7a0467b6dc5,0x17530dcf3ccddf469bb9b3686e6d31b9a53cedf169e5e33cedf12adf12adf1b5be3c6764333c8f2cd84ade75626aa26eafab66dd9b756d1b2caa9be2b3955454,0x1b729e53b729ee9db94f29db94f29db94f29e7643c0f94edf16e531f3ce5016ae79f0b66cd0dcc852b6aac160eaea0fb3cd5dcca47943de1f61d95c65533cd784,0xa8b9ba7ba6afe2fc98a3b83ac48e122c3970c3e969696969656ebf2626dc96a0eba65c2da9c977f756e55d075372e190ed35ca7e0e39d1dc1dbeb71b729e53,0x145a6454f453b39592f2b25e564ac979592d5e5130db25e5e564a36c9797c72b2547c22c97979592f2b25c7edd82e1ff74d3ccdd358331b87f52913845851604,0xc4dd16c32aa25f47ab51b11aa8d51322d22224f1375ba8b5f8d7a1a8a6b85f5d711ca44ca3623d5a2bf623c8b3a2bf9552ec59b2a8986c4cbc86d504f4bc943c,0xe626ab9e756f35fd11ec59f1604cf302caaaebd950ccd43435a637395e251e5e33ce578952bc4a95e1abc78ccf23cb395e257863d2ab8e955113222646aa3551,0x11fb87cea3f3a6c91f9d3d87e74d11f9d3e5f03ea656bc353a73f3a744e9fbacf89e79ca02d5ca73cf85b36286e79ad0994ed2b6eada3c3735bb9e79a929573,0x3b2346dde225f476dbad24a972ee8d2ddb8d693b4d976c6885b5d546ab4b5a0cf732db22eabacfa7c32192e8451153046b669169584190c9a19343265a6699a6,0x4852b6ab9a8386a8286af286ae186e6c0a2418b5e2c199e6059557d1a9fe1ab7e1b9baf65472578947978cf395e254af12b33c8f2ce5786af1e257895e1934a3,0x2d2a783f70f9d7c0fa995af0d67e1f373f781fcfc68fe7eaa3f9fb3f0fe7ecfc3f9fb3f2cf89e79ca029bb9e66eb4086939ae821b9e794e7c2d9b243538c373,0x14a698a55a36f13abdaeab4b6e2da9949baa5de8db6c53114bc1934bb634d32d286a728baa1aa3a756b36349265ceca6cc6e79a67898a1aaee1ad55695946b30,0x26a638baa1ac460dab399850aa27b953f72a7e3dca9b3e192a7ee6953f1ee54cdf72a68fb953e5f72a74153df2a7ee54d79c6929cb977c69c44b993c36e3533c,0x595badfe32486bab86a74956f64528445ba4aa8a568cd5656e4472944d6729596d30dcf34e93635684359aa8d59f308891e2ec8b0a3168c560c995db196995f4,0x16251a18695c456b262b5315a55b1554f03ea656bc35ebe7fd7aaf5ebd1ff5febc7fd7faf1ff5e303febfd78ffaff5e3febfd78ffaf5bd78fedd652ac4a91d74,0x154de63768309ea0c2d78a6629a8326977469a65a706d8db54dba36b8a562738bb22cf8a3e0c0c2ce8c26656ed3098d24890d624709161c1153444c91d94695d4,0x1491073c34f713e435a5df3855c5194c64b21af190dbdcaa31b5d5696ec5bd06128c])) (by decide +kernel))
  have e9 : 19 = n42d9.length:=by decide +kernel
  have f10:=S n42cfg (nx:=n42x9) q9 e9 rfl
  have q10 : L n42T 10 n42d10:=(f10 n42d10 (U 1024 51 [0x24d8e63690e3f8e02b0ae3e916329123d91e3590a3c9182b0ae3b0b82e9023a0a4290a4290a4290a4290a4290a4290ac2b0a4290a4290a4290a4290a4290a429,0x2488d25593c2b8cc2b9382b8dc2b904380e253]) (by decide +kernel))
  exact AF n42B q10 (by decide +kernel)
def U0:=0xfffefaaa33733222
theorem B0 : baseOK U0 n42R [(0,0,1),(1,1,3),(2,8,12),(3,4,12),(4,0,16),(5,3,35)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0 : LowN true n42R U0 11 :=
  Bn (show Ag true n42R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],false) from mkMap (m:=0xcb9753) n42B n42L (by decide +kernel))

def raw : Nat:=18446456732670702114
def wit : Circuit:=⟨[⟨.or,[3,0]⟩,⟨.or,[6,1]⟩,⟨.and,[7,5]⟩,⟨.not,[6]⟩,⟨.or,[1,5]⟩,⟨.and,[9,2]⟩,⟨.or,[11,8]⟩,⟨.or,[4,0]⟩,⟨.not,[10]⟩,⟨.or,[14,12]⟩,⟨.and,[6,2]⟩,⟨.or,[16,13]⟩,⟨.and,[17,15]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,CF legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact BE (T:=raw) (Tp:=U0) (V:=13) (p0:=16) (p1:=18) (p2:=22) (p3:=23)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_130318__k13

theorem PEqualNP.Outside.V_meta_130318__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446456732670702114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446456732670702114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130318__k13.upper, PEqualNP.Outside.V_meta_130318__k13.lower⟩
