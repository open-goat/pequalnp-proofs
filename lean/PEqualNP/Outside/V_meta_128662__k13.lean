import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128662__k13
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
theorem hh8 {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a:=by
  rcases hh8 h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bin,flipOp,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem hh79 {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d:=by
  rcases hh8 h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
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
private lemma hh3c {u target k S} (h : Live u target k S) : ∀ a ∈ S,proper a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma hh7d {u target k S} (h : Live u target k S) : S.card ≤ k + 1:=by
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
theorem hh7f (a : Sig) : nrm false a = a:=rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false:=by
  cases h : bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a:=by
  cases h : bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem hh71 {a : Sig} (h : proper (neg a)) : proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem hh72 {u} {a : Sig} (h : proper (nrm u a)) : proper a:=by
  unfold nrm at h
  split at h
  · exact hh71 h
  · exact h
def prime (d : Bool) (a b : Sig):=if d then a ||| b else a &&& b
theorem hh22 (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem hh80 (d : Bool) (a b : Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,hh22,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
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
def hha (w : List Sig) (v : Sig) : Prop:=v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop:=hha w (nrm u v)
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
private lemma hh2b {w : List Sig} {a : Sig} (h : hha w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a:=by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b,allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : hha w a) (hb : hha w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    hha w (bin d a b) ∨ witness u w (bin d a b):=by
  have rz : hha w zero:=Or.inr (fun h=>h.1 rfl)
  have ro : hha w one:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases hh8 hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases hh2b ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases hh2b hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem hh3e (a : Sig) : nrm true a ≠ one:=by
  intro h
  have:=nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem hh60 {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)):=by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold Repr
    simp only [hh7f] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=hh80 d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨hh3e a,hh3e b⟩)
theorem hh1e {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=hh72 hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none=>exact hh1e (Or.inl rfl)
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
      cases d <;> [simp only [ite_false,Bool.false_eq_true,hh22,bit_one,Bool.and_true]; simp only [ite_true,hh22,bit_zero,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (hh1e (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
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
          exact hh60 d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact hh1e (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l=>exact repr_neg (get_rep w i)
private lemma hh61 {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : hha w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=hh3c h z hm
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
    have rep' : hha (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=hh61 ht rep' hs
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
      rw [hh22]; exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [hh22]; exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l=>exact bit_neg _ _
private lemma hh58 (gs : List Gate) (i) (w : List Sig)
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
def hh2 {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs,hh2 u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b=>b = roots
  | p + 1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R),Reach u roots p bank ∧ hh2 u bank a ∧
      hh2 u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : hh2 u bank a) (hb : hh2 u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank,Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : hh2 u bank a)
      (hb : hh2 u bank b),motive p bank h →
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
theorem hh27 {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem hh5e {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem hh19 {R} {a : Wire R} (h : Constant a) : Constant (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a:=by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a:=by
  have : Constant (inv a) ↔ Constant a:=⟨fun h=>inv_inv' a ▸ hh19 h,hh19⟩
  by_cases h : Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x=>h (this.mp x),ite_false]
theorem hh13 {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : hh2 u bank a) : hh2 u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (hh19 h))
  · exact Or.inl h
theorem hh4a {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem hh4c {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : hh2 u bank a) (hb : hh2 u bank b) : hh2 u bank (combine op a b):=by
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
theorem hhc {R u} {bank v} (w : Wire R) (h : hh2 u bank v) : hh2 u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem hh6c {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : hh2 u bank a) (hb : hh2 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh2 u next (combine op a b) ∧
      (∀ v,hh2 u bank v → hh2 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,hh4c op c ha hb,fun _ h=>h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost,ca,cb,hh4a op ca cb,ite_true]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a:=fun h=>c (Or.inl h)
    have cb : ¬Constant b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>hhc _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem hh4b {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : hh2 u bank a) (hb : hh2 u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ hh2 u bank x ∧ hh2 u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,hh13 hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,hh13 hu ha,hb,cost_inv a,rfl⟩
theorem hh65 {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : hh2 u bank a) (hb : hh2 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh2 u next (comb d a b) ∧
      (∀ v,hh2 u bank v → hh2 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=hh4b hd ha hb
  rw [e,← cx,← cy]
  exact hh6c roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem hh3b {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ hh2 u next goal ∧ q + mass ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p bank with
  | stop=>exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,nc,ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=hh65 roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=hh5e a (kept kb b rest) ka
    have hlen' := hh5e b rest kb
    rw [hh27] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [hh27,hh27]
    omega
def observe (a : Sig) : Wire Row:=fun r=>bit r a
def table (f : Wire Row) : Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem hh14 (f : Wire Row) (r : Row) : bit r (table f) = f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem hh1f (v : Sig) : table (observe v) = v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact hh14 (observe v) ⟨j,hj⟩
theorem hh51 (f : Wire Row) : observe (table f) = f:=by funext r; exact hh14 f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a):=by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b):=by
  funext r; simp only [observe,bit_bin,comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f):=by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup:=by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k; rfl; exact List.toFinset_cons ..
private lemma hh1b (a b : Sig) (U : Finset Sig) :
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
      exact hh1b a b U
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
theorem hh82 (f : Wire Row) : table (inv f) = neg (table f):=by
  rw [← hh1f (neg (table f)),obs_neg,hh51]
theorem hh69 (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [hh14,hh22,hh14,hh14]; cases d <;> rfl
theorem hh1c {u} {bank : List (Wire Row)} {a} (h : hh2 u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply hh1e
    cases b
    · exact Or.inl (bit_ext fun i=>(hh14 _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(hh14 _ i).trans (bit_one i).symm)
  · have:=hh82 a
    refine Or.inl ?_
    rw [← nrm_neg,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem hh47 {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (bank.map table).map (nrm u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (roots.map table).map (nrm u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,hh69] at sub
    have rep:=hh60 d (hh1c ha) (hh1c hb)
    obtain ⟨k',S',hk,run',sub'⟩:=hh61 (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w:=by
  have e : w.map (nrm u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw:=List.all_eq_true.mp h a ha; simp only [plainWord,Bool.not_eq_true'] at hw; exact hw)
  rw [e,List.map_id]
theorem hh73 {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : hh2 u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots:=by
  have hm:=hh1c hit
  rw [hh1f] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=hh47 h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots:=by simp only [List.map_map,Function.comp_def,hh1f,List.map_id']
  rw [e,nrm_map nR] at hs
  exact hs
theorem hh15 {u T k S} (h : Live u T k S) {r s : Row}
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
theorem hh34 {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S,v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots,v ≠ a → bit r v = bit s v) : a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=hh15 h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem hh28 {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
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
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (observe T) → L ≤ p
def hh6 (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k,k ≤ cap → ¬Live u T k S
def hh42 (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem hh31 {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots,hh42 T roots a)
    (noRun : hh6 u T L roots.toFinset) : Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=hh73 hp nT nR h ha
  have he : roots.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact hh34 run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem hh1a {v : Sig} (hv : proper v) : ¬Constant (observe v):=by
  rintro ⟨b,h⟩
  have hr : Repr false [] v:=by
    apply hh1e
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
theorem hh24 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p:=by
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
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R,hh42 (W T) (rootsW R) a) ∧ proper (W T)
theorem hh21 {T R E} (h : baseOK T R E = true) : BaseP T R:=by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ rootsW R,hh42 (W T) (rootsW R) a:=by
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
  · have : bit 0 (W T) = false:=(bit_W 0 T).trans h0; simp only [plainWord,this,Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false:=(bit_W 0 _).trans (by have hp:=pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh,bit_zero,bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh,bit_one,bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : hh6 u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1):=by
  have b:=hh21 hB
  exact hh31 b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem hh5c {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem hh78 {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,allowed u d → ∀ ka kb,a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      hh6 u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    hh6 u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=hh3c tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let rest:=(ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show rest = (ws.erase a).erase b by rfl,hh5c (hn.erase _) b,hh5c hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j; simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U:=by
      rw [kept_fin,kept_fin,er,he,her]
      exact hh1b a b U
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
    have sc:=hh7d tail
    have len : (childTwo ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool:=u || Nat.blt o 2
def bl (b : Bool) : Nat:=bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig:=W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool:=l.any fun x=>Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem hh4d (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset:=by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem hh6e (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem hh6f {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem hh7c {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length:=by
    rw [hh4d,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,hh6e]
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
theorem hh76 {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd : l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws,hh6 u (W T) k (s.map W).toFinset
theorem hh6b (u T k) : LevelN u T k []:=fun _ h=>by cases h
theorem hh49 {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2):=by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma hh10 {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false:=by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem hh5 {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def hh4 {R S : Type} (rows : S → R) (a : Wire R) : Wire S:=fun r=>a (rows r)
theorem hh52 {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (hh4 rows) = kept k (hh4 rows a) (ws.map (hh4 rows)):=by cases k <;> rfl
theorem hh2c {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    hh4 rows (comb d a b) = comb d (hh4 rows a) (hh4 rows b):=by unfold comb; split_ifs <;> rfl
theorem hh5a {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (hh4 rows goal) s (ws.map (hh4 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,hh52,hh2c] at ih ⊢; exact Run.two op hd ka kb ih
theorem hh3a {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (hh4 rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (hh4 rows)))
    (hl : ∀ q bs,Reach u roots q bs → hh2 u bs (hh4 rows goal) → L ≤ q) :
    L + mass (ws.map (hh4 rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=hh3b nc (hh5a rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def hh20 (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,hh2 u (roots.map observe) (hh4 f (observe a))) ∧
    ¬Constant (hh4 f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (hh4 f (observe (W T))) → s.2.1 ≤ p) ∧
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
abbrev RF (f : Row → Row) (v : Nat) : Wire Row:=hh4 f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P,hh2 u bank (RF f v)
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
    (h : av u d P v = true) : hh2 u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := hh13 hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : hh2 u bank (RF f a)) (hb : hh2 u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ hh2 u next (RF f (nb o a b)) ∧ ∀ v,hh2 u bank v → hh2 u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,hh2c]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=hh4b (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>hhc _ (hP v hv),?_,fun v hv=>hhc _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : hh2 u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem hh7e {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next,Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs):=by
  induction cs generalizing bank p P with
  | nil=>exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>hhc _ (hP v hv)⟩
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
    hh2 u bank (RF f v):=by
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
      have out:=hh13 hn.1 got
      rwa [inv_inv'] at out
    · exact got
theorem hh2f {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat),cutRest u d P l acc = some s0 →
      (∀ v ∈ l,hh2 u bank (RF f v)) ∧ acc + sumc d l = s0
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
        obtain ⟨ih1,ih2⟩:=hh2f dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add]; exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=hh2f dom hP vs (Nat.add acc 1) s0 h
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
  | cons v l ih=>rw [List.map_cons,hh27]; exact Nat.add_le_add (cn_ok dom v) ih
theorem hh5d {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l):=by
  cases ka
  · simp only [keepC,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (hh4 f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (hh4 f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (hh4 f (observe (W T))) → c.2.1 ≤ p
theorem hh77 {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    hh6 u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none=>rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1,hs0⟩:=hh2f dom hP rest 0 s0 hr0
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
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ hh2 u bank' (RF f (nb o a b)) ∧
        (∀ v,hh2 u bank v → hh2 u bank' v) ∧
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
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (hh4 f)):=by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)),hh2 u bank' v:=by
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
    have bound:=hh3a f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map,hh27] at bound
    have m1:=hh5d dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=hh5d dom kb b (rest.map (RF f))
    have m3:=sumc_ok dom rest
    have m4:=cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(mkPool u (initPool s.1 s.2.2.1) c.2).map (cutNorm u s.1))
theorem hh57 {u d} {f : Row → Row} {bank P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP : PS u f bank P) : PS u f bank (P.map (cutNorm u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cutNorm
  dsimp only
  split
  · rename_i hn
    rw [rf_xor dom]
    simp only [Bool.and_eq_true] at hn
    exact hh13 hn.1 (hP x hx)
  · exact hP x hx
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,hh20 u R T s)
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
  obtain ⟨bank,b1,b2⟩:=hh7e q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using hh57 dom b2,lo⟩
def rename (f : Row → Row) (a : Sig):=table fun r=>bit (f r) a
theorem hhf (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a:=hh14 _ _
theorem hh74 (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [hhf,bit_bin]
theorem hh75 (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [hhf,hhf,hr] at he
  exact he
theorem hh35 (f : Row → Row) : rename f zero = zero ∧ rename f one = one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (hhf f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (hhf f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem hh66 {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=hh75 f onto
  obtain ⟨fz,fo⟩:=hh35 f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,hh74] at fresh ih ⊢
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
def hh64 (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem hh36 : ∀ (i : Fin 5) (r : Row),hh64 i.val r ∧ sig i.val (sig i.val r) = r:=by
  unfold hh64; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v):=by
  apply bit_ext; intro r; rw [bit_W,hhf,bit_W]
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
  rcases (hh36 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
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
theorem hh5f : ∀ (l : List Nat) (_hl : ∀ i ∈ l,i < 5) {a b : Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi : i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b):=hh5f l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [hhf,hhf,(hh36 ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem hh70 {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : hh6 u (W T) k ((s.map (permN l)).map W).toFinset) : hh6 u (W T) k (s.map W).toFinset:=by
  simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l,i < 5) (T : Nat) (s : List Nat)
      (h : hh6 u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      hh6 u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : hh6 u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset:=by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)):=by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T:=rfl
        rw [e1,e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i):=fun r=>⟨sig i r,(hh36 ⟨i,hi⟩ r).2⟩
      have r2:=hh66 run (sig i) onto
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
theorem hh25 (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y:=by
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
theorem hh43 (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=hh25 (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem hh23 {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem hh17 (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=hh43 b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem hh40 {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem hh54 {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0 : v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem hh41 {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← hh54 hv]
  rw [hh17,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem hh11 {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
theorem hh32 (N : Nat) : ∀ (m x : Nat),x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [mkRep,Nat.zero_mul,Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=hh32 N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (mkRep N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem hh33 (N : Nat) : ∀ (m x : Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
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
      exact hh33 N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,packU,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=packU_lt N w ps
    simp only [List.map_cons,packU,List.length_cons,Nat.succ_mul,hh24]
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
    simp only [List.map_cons,packU,tb_lor,hh24]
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
theorem hh29 (w : Nat) : ∀ Q : List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=hh29 w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,hh24]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem hh3f (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,packVraw,tb_lor,hh24]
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
      exact hh3f w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj)
theorem hh45 {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    hh6 uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=hh11 hlt hne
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
  · obtain ⟨v,hv,hvp,hvq⟩:=hh28 run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=hh15 run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W,bit_W,hpi.2,hqj.2]; decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W,bit_W]; exact hw0 x hx
abbrev Index (α : Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs : List α) : Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid : Nat) (left right : Index α) : Index α := .node (.inr mid) left right
def hh46 : Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (hh46 fuel mid (xs.take mid)) (hh46 fuel (Nat.sub n mid) (xs.drop mid))
def toC16 (l : List α) : Index α:=hh46 16 l.length l
def get16 : Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>nth xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then get16 l i else get16 r (Nat.sub i mid)
def Index.flatten : Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem hh2a {tree : Index α} {i : Nat} {x : α} (h : get16 tree i = some x) :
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
def hhb (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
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
      else hhb true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else hhb true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else hhb true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else hhb true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else hhb false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else hhb false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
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
def hh26 (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : Index CutV) (kwms : Index KwM) (perms : List (List Nat)) (nx : Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs' => hh26 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts,CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def hh53 (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p=>Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts,CutP u R T c) (h : hh53 T t = true) : TabsP u R T t:=by
  simp only [hh53,tbF_eq,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem hh6d {u R T t k next o rest a b ja jb i} {ct : Index CutV} {nx : Index (List Nat)} (ht : TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn : ∀ s ∈ next,hh6 u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx rest a b (nb o a b) ja jb i = true) :
    hh6 u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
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
        rw [← hh4d]
        apply hh70 l hsym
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
              exact hd.1 ⟨y,hy,hh5f l hlt5 he⟩
          exact hgen _ (hh7c nk)
        have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le hsub hcard]
        exact hn s (hnx ▸ hh2a hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg : get16 ct i with
    | none=>rw [hg] at hi; exact Bool.noConfusion hi
    | some q=>rw [hg] at hi; exact hh77 (ht.1 q (hct ▸ hh2a hg)) ho4 nk hi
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
theorem hh4e (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem hh9 {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem hh12 {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1]:=by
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
  have hvw : vw < 2 ^ (M * N):=hh32 N M (packVraw w (Q.map (Nat.pow 2))) (hh29 w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu : u
    · simp only [vw',hu,Bool.cond_false,hall]; exact hh40
    · simp only [vw',hu,Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [hh33 N M (packVraw w (Q.map (Nat.pow 2))) (hh29 w Q) i j hi hj,hh3f w Q j hj]
  have hlt_idx : i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu : u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,hh41 hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte]; exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,tb_land,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,tb_xor,etu,etv']
    simp only [↓reduceIte]
theorem hh63 (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_=>hh4e u P Q
  | x :: xs,hxs=>by
    have ih:=hh63 u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=hh12 (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [tb_lor,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact hh9 hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using hh9 hx ih
theorem hh4f {u : Bool} {P Q : List Nat} {z kz : Nat}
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
    · exact Nat.and_lt_two_pow _ hh40
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [tb_land,hh41 hv_lt hlt_idx,eu,ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
  · rw [tb_xor,eu,ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
theorem hhe (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset:=by
  ext v; cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn : ∀ sx ∈ next,hh6 u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    hh6 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hh6d ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact hh45 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem hh55 {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn : ∀ sx ∈ next,hh6 u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : hhb u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    hh6 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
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
    rcases hh6f hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold hhb at hchk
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
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (hh9 hkR hkz) (hhe (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) hkb; rwa [List.append_assoc] at h) (hhe (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) hka; rwa [List.append_assoc] at h) (hhe (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) (hh9 hka hkb); rwa [List.append_assoc] at h) (hhe (prefWs ++ bsWs) a b z true true) h1
theorem hh67 {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn : ∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a,ua,va,kaM)) (hb : WInv u t.mts t.xts (b,ub,vb,kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    hh6 u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    hh55 ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (hh12 ha) (hh12 hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
        else hhb false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01 : o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=hh10 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=hh4f (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_land,tb_lor,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land,tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=hh10 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=hh4f (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_lor,tb_land,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor,tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else hhb true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else hhb true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none=>rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else hhb true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none=>rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=kz_cov (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only; rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land,tb_land]; exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=kz_cov (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only; rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor,tb_lor]; exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@hh23 ua ub _ ha.1) (@hh23 va vb _ ha.2.1) (fun i j hi hj=>by
              rw [hh17,hh17,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@hh23 ub ua _ hb.1) (@hh23 vb va _ hb.2.1) (fun i j hi hj=>by
              rw [hh17,hh17,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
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
      have hsuf:=hh63 u P Q tl htl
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
        have hkR:=hh9 hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none=>rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs,tlWs,Nat.lor prefK sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=hh9 (hh12 hhd) hkP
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
              have hc:=hh9 (hh12 hhd) hkP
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
    (hn : ∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs = some hs_out) :
    hh6 u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=hh21 hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=hh76 ha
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
    apply hh78 ndW hTm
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
    have hpairs:=goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (hh4e u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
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
      exact hh67 ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
      have hfl:=hh79 hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem hh30 {u R T E t k next} {ct : Index CutV} {nx : Index (List Nat)} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn : ∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    hh26 u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold hh26 at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs with
    | none=>rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hct hnx hn h1
      · exact hh30 hB ht hct hnx hn ss hs' hl st hst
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
theorem hh3 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hf : Index.flatten cuts = t.cuts)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts (toC16 (t.kws.map mkKwM)):=by
  simp only [cfgChk,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem hh39 {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms} {nx : Index (List Nat)}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : (Index.flatten nx) = next)
    (h : hh26 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact hh30 hB ht ecuts hnx hI Wpart hs h
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat:=if T.testBit 0 then T ^^^ full else T
def hh7 : List Sig:=rootsW [0,1,2,3,4,5]
def sample (r : Row) (i : Fin 6) : Bool:=bit r (hh7.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6=>hh7.getD i.val zero) = hh7:=rfl
theorem sampled (r : Row) : List.ofFn (sample r) = hh7.map (bit r):=by rw [← theList,List.map_ofFn]; rfl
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
theorem hh62 (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩=>exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩=>exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩=>exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩=>exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩=>exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem hh81 (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he : sample r = fun i : Fin 6=>r.val.testBit i.val:=funext (hh62 r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,hh81]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates hh7).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false:=by
  rw [← b_read,hh58 _ _ _ (fun g hg=>(h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem hh5b (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [hh62]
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
theorem hh68 (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i; rw [hh5b]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem hh6a {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates hh7).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x:=by
  have heq' : (execute C.gates hh7).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← hh68 x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates,isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k hh7.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b:=hh21 hB
  have goalEq : (execute C.gates hh7).getD C.output zero = W T_raw:=by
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
  have out:=get_rep (u:=u) (execute C.gates hh7) C.output
  unfold Repr at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=extract (u:=u) C.gates hh7 legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold hh7 at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = hh7.toFinset:=by
    ext a; constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact hh34 run hh7 a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0,1,2,3,4,5] E = true) (low : LowN u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k hh7.toFinset:=by
  intro k small run
  have nd : hh7.Nodup:=(hh21 hB).2.2.1
  have steps:=list_run run hh7 nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=hh3b (hh1a (hh21 hB).2.2.2.2.2) steps (hh7.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem hh7a (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem hh18 (gs : List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact hh7a g (hgs g (List.mem_cons_self ..)) a b hle hj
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
private lemma hh38 (gs : List Gate) (h : gs.countP isNot = 1) :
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
private lemma hh2e (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
private lemma hh2d (p q : Nat) (hle : p &&& q = p) :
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
private lemma hh50 {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma hh1d (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma hh56 (gs : List Gate) :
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
theorem hh37 {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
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
        hh18 C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (hh2d p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=hh38 C.gates h1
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
        hh18 pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (hh2d p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        hh18 pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (hh2d p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        hh18 pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (hh2d p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW]; rw [hh2e,hh2e]; simp only [x,List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW]; rw [hh2e,hh2e]; simp only [x,List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false:=by
          by_contra hv2t
          have h2t : gval p2 = true:=by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have:=hh1d g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false:=by
          by_contra hv3t
          have h3t : gval p3 = true:=by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have:=hh1d g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23:=hh50 l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply hh18 post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true:=hh1d g hgop hpre01 hv1
        have hstep01:=hh50 l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply hh18 post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum:=hh56 C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=physical hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: hintWord base n (Nat.div w base)
def hh7b (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)
def mapCode (m i : Nat) : Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def mapValue (c r : Nat) : Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else tbF (xN (Nat.sub (Nat.div c 2) 1)) r ^^ tbF c 0
def mapRow (m r : Nat) : Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if mapValue (mapCode m i) r then Nat.pow 2 i else 0)) 0) 64

def hh3d (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat)
    (vs : List Nat) (m : Nat) (fl : Bool) : Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=mapCode m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>tbF (xN i) (mapRow m r) == mapValue c r)) &&
  (List.range 64).all (fun r=>let q:=mapRow m r; tbF d q && ((tbF T q ^^ fl) == tbF G r))
theorem mkMap {R T R' E' G d k vs m fl} (b : baseOK G R' E' = true) (lo : LowN true R' G k)
    (h : hh3d R T R' G d vs m fl = true) : hh20 true R T (d,k,vs,fl):=by
  have bp:=hh21 b
  simp only [hh3d,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,tbF_eq] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f : Row → Row:=fun r=>⟨mapRow m r,Nat.mod_lt _ (by decide)⟩
  have hd (r : Row) : bit (f r) (W d) = true:=(bit_W _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ rootsW R,hh2 true ((rootsW R').map observe) (hh4 f (observe a)):=by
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
      have av : hh2 true ((rootsW R').map observe) (observe (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e : hh4 f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ tbF c 0)
        rw [bit_W,bit_W]
        exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_false,j,tbF_eq])
      rw [e]
      cases hp : tbF c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact hh13 rfl av
  have e : hh4 f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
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
    · exact hh1a bp.2.2.2.2.2
    · intro hc
      apply hh1a bp.2.2.2.2.2
      rw [← inv_inv' (observe (W G))]
      exact hh19 hc
  · rw [e]
    cases fl
    · exact lo
    · intro p bank hp ha
      change hh2 true bank (inv (observe (W G))) at ha
      have hh:=hh13 rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
theorem hh59 {R T d k vs fl} (h : hh20 true R T (d,k,vs,fl)) :
    LowN true R T k:=by
  obtain ⟨⟨f,roots,_,hs,_,hlo⟩,_⟩:=h
  intro p bank hp ha
  have liftAvailable {src dst} (h : ∀ a ∈ src,hh2 true dst (hh4 f a)) {a}
      (ha : hh2 true src a) : hh2 true dst (hh4 f a):=by
    rcases ha with h1 | ⟨b,rfl⟩ | ⟨_,h1⟩
    · exact h a h1
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · have hi:=hh13 rfl (h (inv a) h1)
      change hh2 true dst (inv (inv (hh4 f a))) at hi
      rwa [inv_inv'] at hi
  have liftReach : ∀ q ws,Reach true ((rootsW R).map observe) q ws →
      ∃ dst,Reach true (roots.map observe) q dst ∧
        ∀ a ∈ ws,hh2 true dst (hh4 f a):=by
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
      · have eq : hh4 f (combine op a b) = combine op (hh4 f a) (hh4 f b):=by
          cases op <;> rfl
        rw [eq]
        exact Or.inl (List.mem_cons_self ..)
      · exact hhc _ (hv a ha)
  obtain ⟨dst,hr,hv⟩:=liftReach p bank hp
  exact hlo p dst hr (liftAvailable hv ha)

def U (b n : Nat) (ws : List Nat) : List Nat:=hh7b b n ws
def WX (len b n : Nat) (ws : List Nat) : Index Nat :=
  toC16 ((U b n ws).take len)
def PX (radix len b n : Nat) (ws : List Nat) : Index (Nat × Nat) :=
  toC16 (((U b n ws).take len).map fun w=>(Nat.div w radix,Nat.mod w radix))
def hh16 (w : Nat) : Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def C (stride len b n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) :=
  ((U b n ws).take len).map fun w =>
    let s:=Nat.div w stride
    let a:=hh16 w
    let d:=hh16 (Nat.div w 256)
    (Nat.div s 8,match Nat.mod s 8 with
      | 0=>[]
      | 1=>[a]
      | 2=>[a,d]
      | 3=>[a,d,hh16 (Nat.div w 65536)]
      | _=>[a,d,hh16 (Nat.div w 65536),hh16 (Nat.div w 16777216)])
def JC (base : Nat) : Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let rest:=Nat.div w base
    let gates:=(hintWord 256 count rest).map hh16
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
abbrev Z:=hh6b true
theorem A {T k d e} (hd : L T k d) (he : L T k e) : L T k (d ++ e):=hh49 hd he
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx : Index (List Nat)}
    (hc : DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp : L T k prev) (hn : nl = prev.length) (hx : Index.flatten nx = prev)
    (d : List (List Nat)) (hs : List Nat)
    (h : hh26 true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx d hs = true) :
    L T (k + 1) d :=
  hh39 hs hc hp hn hx h
abbrev Code:=BinaryTree (Option Nat)
abbrev V (value : Nat) : Code := .node (some value) .nil .nil
abbrev J (left right : Code) : Code := .node none left right
def hh44 : Nat → Nat → List Nat → List Code → Code
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let rest:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>hh44 fuel rest more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>hh44 fuel rest xs (J l r :: more)
      | _ => .nil
def K (len shape b n : Nat) (ws : List Nat) : Code :=
  hh44 len shape (U b n ws) []
def readCode : Code → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then readCode l (Nat.div w 2) else readCode r (Nat.div w 2)
def hh48 (tree : Code) (escape b : Nat) : Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,rest):=readCode tree w
      if Nat.beq v escape then Nat.mod rest b :: hh48 tree escape b fuel (Nat.div rest b)
      else v :: hh48 tree escape b fuel rest
def Y (tree : Code) (escape b : Nat) (ws : List Nat) : List Nat :=
  ws.flatMap (hh48 tree escape b 512)
def G (base : Nat) (pairs : Index (Nat × Nat)) (tokens : List Nat) : List Nat :=
  tokens.flatMap fun h =>
    if Nat.blt h base then [h]
    else match get16 pairs (Nat.sub h base) with
      | some (a,b)=>[a,b]
      | none=>[]
abbrev hh0 R T (ss : List SliceD) := ∀ s ∈ ss,hh20 true R T s
theorem zNil {R T} : hh0 R T []:=fun _ h=>by cases h
theorem zCons {R T s ss} (h : hh20 true R T s) (hs : hh0 R T ss) :
    hh0 R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem zAppend {R T a b} (ha : hh0 R T a) (hb : hh0 R T b) :
    hh0 R T (a ++ b):=by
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
theorem hh1 (z b) : Index.flatten (cutIndex z b) = (Index.flatten b).map (mkCut true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [cutIndex,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd : Index Nat:=WX 461 18446744073709551616 32 [0xaf000000af000000aaccee00aaccee00aa00aa00aa00aa00a088a800a088a800504454005044540050005000500050003200320032003200300030003000300022002200220022000e000e000e000e0000ffcc0000ffcc0000ffaa0000ffaa0000ff880000ff880000ff000000ff000000fafa0000fafa0000fafa0000f0f00000f0f0aaaafafa0000f0f00000fafa0000f0f00000f0f00000eeee0000eeee0000eeaa0000eeaa0000ccccaaaaeeee0000cccc0000cccc0000c0c0a0a0e0e00000aaaa0000aaaa0000a0a0aaaaaaaa00008888aaaaaaaa000050500000505000000c0c0a0a0e0e00000000ffffaaaa00000000fafafafa00000000aaaaaaaa,0xaaa0aaa0aaa0aaa0a2a0a2a0a2a0a2a0a0afafa0a0afafa0a0acece0a0acece0a0a8a8a0a0a8a8a0a0a0e0e0a0a0e0e0a0a0a0a0a0a0a0a080808080808080803fc03fc03fc03fc0302030203020302030003000300030002aa02aa02aa02aa0222022202220222020202020202020200fff0f000fff0f000ffaaaa00ffaaaa00ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff00a000ff00aa00ff005000ff005000ff000000ff000000fc00fc00fc00fc00fa00fa00fa00fa00f200f200f200f200f0ccfc00f0ccfc00f000f000f000f000ee00ee00ee00ee00ec00ec00ec00ec00ce00ce00ce00ce00cc00cc00cc00cc00ba00ba00ba00ba,0x2222ff222222ff22222222222222222222202220222022201110111011101110110011001100110010f010f010f010f010301030103010300fcc0fcc0fcc0fcc0f3c0f3c0f3c0f3c0f0fffff0000f0f00f0ff0f00f0ff0f00f0f5f5f000000000f0f4c4c0f0f4c4c0f0f0f0f000000000f0f0a0a0f0f0a0a0f0f00000f0f00000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f020f020f020f020f000f000f000f000eee0eee0eee0eee0e2e0e2e0e2e0e2e0e0e0e0e0e0e0e0e0e0c0e0c0e0c0e0c0e0a0e0e0e0a0e0e0d0c0d0c0d0c0d0c0c0ccccc0c0ccccc0c0ccccc0404cccc0c0c4c4c0c0c4c4c0c0c0c0c0c0c0c0c0c000c0c0e0a0e0e,0x4c4c4c4c4444444444f444f444f444f444ee44ee44ee44ee4444cccc4444cccc444444444444444440404c4c404044443c3c3c3c3c3c3c3c33ff333330f0303033ff33330000000033323332333233323330333033303330332233223322332233203320332033203300330033003300323232323232323232103210321032103130313031303130310031003100310030f03030bafababa30f0303032fa323230f0303030f0303030f030301050101030ba30ba30ba30ba3030f0f0babafafa3030f0f03030f0f030303030303030302f222f222f222f222f002f002f002f002a2a2a2a2a2a2a2a232023202320232022f222f222f222f222aa22aa22aa22aa,0x5f5f0f0f000000005f5f0000555500005f4c5f4c5f4c5f4c5f005f005f005f005a5a5a5a5a5a5a5a55f055f055f055f055aa55aa55aa55aa556655665566556655555500555555005555505055555050555544445555444455550000ffffaaaa55550000555500005554555455545554555055505550555055445544554455445510551055105510550055005500550054fc54fc54fc54fc54545454545454545444544454445444515051505150515050ff505050ff505050ff000050ff000050f050f050f050f050f0505050f0505050555050505550505050f0f05050f0f050505050fafafafa505050505050505050501010505010104c4c4c4c4c4c4c4c,0xaa00aaaaaa00aaaaaa00aa00aa00aa00a8fca8fca8fca8fca8a8a8a8a8a8a8a8a888a888a888a888a2a0a2a0a2a0a2a0a0a0f0f0aaaafafaa0a0f0f0a0a0f0f0a0a0ececaaaaeeeea0a0ececa0a0ececa0a0e0e0a0a0e0e0a0a0a8a8a0a0a8a8a0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a02020a0a020208f8f88888f8f88888f8f00008f8f00008c8c0c0c8c8c0c0c8a8a8a8a8a8a8a8a88aa88aa88aa88aa888a888a888a888a8888cccc8888cccc8888888888888888808080808080808077227722772277227530753075307530707070707070707066666666666666665f5f50505f5f50505f5f5050555550505f5f4c4c5f5f4c4c5f5f0f0f55550000,0xaaffaaaaaaffaaaaaafaeefeaafaeefeaafaaafaaafaaafaaaeeaaeeaaeeaaeeaaaaffffa0a0f0f0aaaaffeeaaaaffeeaaaaffaaaaaaffaaaaaafafaaaaafafaaaaafafaa0a0f0f0aaaafafa0000f0f0aaaaeeeeaaaaeeeeaaaaeeeea0a0ececaaaaeeeea0a0e0e0aaaaaaaaaaaaaaaaaaaaaaaaa0a0a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a02020aaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa0022aaaa0022aaaa0000aaaa0000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa22aa22aa22aa22aa20aa20aa20aa20aa0a2202aa0a2202,0xccccffeeccccffeecccccccccccccccccccc0000cccc0000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc44cc44cc44cc44cc00cccceeaaeeeecc00cccccc00cccccc00cc00cc00cc00c8fac8fac8fac8fac0c0cccceaeaeeeec0c0ccccc0c0ccccc0c0c0c0eaeaeaeac0c0c0c0c0c0c0c0c000c0c0e0a0e0e0bcbcbcbcbcbcbcbcbbbbbbbbb0b0b0b0bbbabbbabbbabbbabbb0bbb0bbb0bbb0bbaabbaabbaabbaaba30ba30ba30ba30b3a0b3a0b3a0b3a0b0b0b0b0b0b0b0b0afafafaf00000000afafaaaaafafaaaaafafa0a0afafaaaaafafa0a0afafa0a0afaf0000afaf0000afaaafaaafaaafaaaf00af00af00af00aeaeaeaeaeaeaeaeaeae0c0caeae0c0c,0xeeaaeeeeeeaaeeeeeeaaeeaaeeaaeeaaee44ee44ee44ee44ee0eee0eee0eee0eee00ee00ee00ee00ececececececececeaeaeaeaeaeaeaeae0eee0eee0eee0eee0e0e0e0e0e0e0e0e0e0a0a0e0e0a0a0e0c0e0c0e0c0e0c0e0a0e0e0e0a0e0e0dddcdddcdddcdddcddd0ddd0ddd0ddd0ddccddccddccddccdd88dd88dd88dd88dd00dd00dd00dd00dcdcdcdcdcdcdcdcd0d0d0d0d0d0d0d0cfcecfcecfcecfcecfcccfcccfcccfcccfc0cfc0cfc0cfc0cf8acf8acf8acf8acf00cf00cf00cf00ceeeceeeceeeceeececececececececece00ce00ce00ce00ccffccccccffccccccfeccfeccfeccfeccfcccfcccfcccfcccf0ccf0ccf0ccf0cceecceecceeccee,0xf0f0f8f8fafafafaf0f0f0f0fafafafaf0f0f0f0f0f0f0f0f0f0ececf0f0ececf0f0a0a0ffffaaaaf0f0a0a0fafaaaaaf0f0a0a0f0f0a0a0f0f08080f0f08080f0f05050f0f05050f0f04040f0f04040f0f03030fafababaf0f03030fafa3232f0f03030f0f03030f0f0303050501010f0f00000fafaaaaaf0f00000fafa0000f0f00000f0f00000f0ccf0ccf0ccf0ccf0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f050f050f050f050f000f0f0faaafafaf000f0f0fa00fafaf000f0f0f000f0f0f000f000f000f000eeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaeeeeaaaae0e0a0a0eeee00eeeeee00eeeeeceeeceeeceeeceee0eee0eee0eee0eecceecceecceecc,0xfafaaaaafafaaaaafafaaaaaf0f0a0a0fafaaaaaf0f00000fafa0000fafa0000fafa0000f0f00000faf0fafafaf0fafafaf0faf0faf0faf0faeafaeafaeafaeafac8fac8fac8fac8faaafafafaaafafafaaafafaf000f0f0faaafaaafaaafaaafa00fafafa00fafafa00fafaf000f0f0f8f8f8f8f8f8f8f8f8f88888f8f88888f5f5f0f0f5f5f0f0f5f0f5f0f5f0f5f0f5a0f5a0f5a0f5a0f4f4f4f4f4f4f4f4f3fff3f3f0f0f0f0f3f2f3f2f3f2f3f2f3f0f3f0f3f0f3f0f2f2f2f2f2f2f2f2f222f222f222f222f0fff0f0f0fff0f0f0fef0fef0fef0fef0faf0faf0faf0faf0f0fffcf0f0fffcf0f0fcfcfafafefef0f0fcfcf0f0fcfcf0f0fafaf0f0fafa,0xff00ffaaff00ffaaff00ff00ff00ff00ff00f0f0ff00f0f0ff00f000ff00f000ff00ccccff00ccccff00aa00ff00aa00ff005000ff005000ff003300ff003300ff000f00ff000f00ff000000ff000000fefefefefefefefefefcfefcfefcfefcfef0fef0fef0fef0feeefeeefeeefeeefedcfedcfedcfedcfeaafeaafeaafeaafe22fe22fe22fe22fdfcfdfcfdfcfdfcfdf0fdf0fdf0fdf0fcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcfcececfcfcececfcf0fcfcfefafefefcf0fcfcfcf0fcfcfcccfcccfcccfcccfca8fca8fca8fca8fc54fc54fc54fc54fc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafa00000000fafaf0f0fafaf0f0,0xffff0000ffff0000fffcfffcfffcfffcfffafffafffafffafff2fff2fff2fff2fff0fff0fff0fff0ffeeffeeffeeffeeffecffecffecffecffe0ffe0ffe0ffe0ffd0ffd0ffd0ffd0ffceffceffceffceffccffccffccffccffcc5544ffcc5544ffaaffaaffaaffaaffaacc88ffaacc88ffaa3322ffaa3322ffaa0000ffaa0000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff50ff50ff50ff50ff505050ff505050ff500000ff500000ff44ff44ff44ff44ff32ff32ff32ff32ff30ff30ff30ff30ff22ff22ff22ff22ff0eff0eff0eff0eff0aff0aff0aff0aff00fffaff00fffaff00fffaff00fff0ff00fff0ff00fffaff00fff0ff00fff0ff00ffccff00ffcc,0xffffffaaffffffaaffffff00ffffff00fffffafafffffafafffffafaf0f0f0f0fffff3f3f0f0f0f0fffff0f0fffff0f0ffffccccffffccccffffcc00ffffcc00ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaaaaf0f0a0a0ffffaaaa00000000ffffaa00ffffaa00ffffa0a0ffffaaaaffffa0a0ffffa0a0ffff8888ffff8888ffff5500ffff5500ffff5050ffff5050ffff4c4cffff4c4cffff4c4cffff4444ffff4444ffff4444ffff3333f0f03030ffff333300000000ffff3300ffff3300ffff2222ffff2222ffff0f0ff0f00000ffff0f0f00000000ffff0c0cffff0e0effff0c0cffff0c0cffff0a0affff0a0affff00ccffff00ccffff00aaffff00aa,0xfffffffffcf0fcfcfffffffff0f0fcfcfffffffff0f0f0f0fffffffff0f0a0a0fffffffff0f03030ffffffffcc00ccccffffffffa0a0f0f0ffffffffa0a0e0e0ffffffff50505050ffffffff30f03030ffffffff0000f0f0ffffffff0000ccccffffffff00000000]
def n0T:=0x1a1a1a1a1a1a1a1a
def n0R : List Nat:=[0,1,2]
def n0E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n0B : Bp n0T n0R n0E:=by decide +kernel
def n0Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : hh0 n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t : Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 3 5 n0X:=hh3 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0w : Code:=K 23 0x7c9868 512 455 [0x8cbf9e4e93d99bbb3de6f3a4cd2]
def n0d1:=F Wd 461 (Y n0w 477 512 [0x2ff1c])
def n0x1:=(B n0d1)
def n0d2:=F Wd 461 (Y n0w 477 512 [0xa54dcc9bc8b])
def n0x2:=(B n0d2)
def n0d3:=F Wd 461 ((U 512 56 [0x4f5fcd2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 4:=by
  have f1:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 0) rfl rfl
  have q1 : L n0T 1 n0d1:=(f1 n0d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n0d1.length:=by decide +kernel
  have f2:=S n0cfg (nx:=n0x1) q1 e1 rfl
  have q2 : L n0T 2 n0d2:=(f2 n0d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 4 = n0d2.length:=by decide +kernel
  have f3:=S n0cfg (nx:=n0x2) q2 e2 rfl
  have q3 : L n0T 3 n0d3:=(f3 n0d3 (U 4 256 [0x27]) (by decide +kernel))
  exact hh5 n0B q3 (by decide +kernel)
def n1T:=0x1e1e1e1e1e1e1e1e
def n1R : List Nat:=[0,1,2]
def n1E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n1B : Bp n1T n1R n1E:=by decide +kernel
def n1Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : hh0 n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t : Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 0 4 4 n1X:=hh3 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1w : Code:=K 13 0x1b18 512 455 [0x4f7ba5ee6bf9a526]
def n1d1:=F Wd 461 ((U 512 56 [0x27b26]).take 2)
def n1x1:=(B n1d1)
def n1d2:=F Wd 461 (Y n1w 477 512 [0x70e23e5])
def n1x2:=(B n1d2)
def n1d3:=F Wd 461 ((U 512 56 [0x4f5fcd2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 4:=by
  have f1:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 0) rfl rfl
  have q1 : L n1T 1 n1d1:=(f1 n1d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n1d1.length:=by decide +kernel
  have f2:=S n1cfg (nx:=n1x1) q1 e1 rfl
  have q2 : L n1T 2 n1d2:=(f2 n1d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n1d2.length:=by decide +kernel
  have f3:=S n1cfg (nx:=n1x2) q2 e2 rfl
  have q3 : L n1T 3 n1d3:=(f3 n1d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact hh5 n1B q3 (by decide +kernel)
def n2T:=0x606060606060606
def n2R : List Nat:=[0,1,2]
def n2E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n2B : Bp n2T n2R n2E:=by decide +kernel
def n2Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : hh0 n2R n2T n2Z :=
  zNil
def n2C:=(BC [])
def n2X:=cutIndex n2Z n2C
def n2t : Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 0 2 6 n2X:=hh3 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2w : Code:=K 17 0x1d264 512 455 [0x13db19079b6c7f34873dd]
def n2d1:=F Wd 461 (Y n2w 477 512 [0x26e9c])
def n2x1:=(B n2d1)
def n2d2:=F Wd 461 (Y n2w 477 512 [0x27abf4])
def n2x2:=(B n2d2)
def n2d3:=F Wd 461 ((U 512 56 [0x4f5fcd2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 4:=by
  have f1:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 0) rfl rfl
  have q1 : L n2T 1 n2d1:=(f1 n2d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n2d1.length:=by decide +kernel
  have f2:=S n2cfg (nx:=n2x1) q1 e1 rfl
  have q2 : L n2T 2 n2d2:=(f2 n2d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n2d2.length:=by decide +kernel
  have f3:=S n2cfg (nx:=n2x2) q2 e2 rfl
  have q3 : L n2T 3 n2d3:=(f3 n2d3 (U 4 256 [0x93]) (by decide +kernel))
  exact hh5 n2B q3 (by decide +kernel)
def n3T:=0x2e2e2e2e2e2e2e2e
def n3R : List Nat:=[0,1,2]
def n3E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n3B : Bp n3T n3R n3E:=by decide +kernel
def n3Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : hh0 n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t : Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 0 4 4 n3X:=hh3 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3w : Code:=K 7 0x64 512 455 [0xeecf5fcd2]
def n3d2:=F Wd 461 (Y n3w 477 512 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 3:=by
  have f2:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 1) rfl rfl
  have q2 : L n3T 2 n3d2:=(f2 n3d2 (U 2 512 []) (by decide +kernel))
  exact hh5 n3B q2 (by decide +kernel)
def n4T:=0x1616161616161616
def n4R : List Nat:=[0,1,2]
def n4E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : hh0 n4R n4T n4Z :=
  zNil
def n4C:=(BC [])
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 0 3 5 n4X:=hh3 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4w : Code:=K 63 0x7694ad19b9327898 512 455 [0x9ec9a32f2b62a4c6fee70e7bb75b1f35a5cf86bc1c2b256aa1045e240cba11a5e1e47151]
def n4d1:=F Wd 461 (Y n4w 477 512 [0xcebcd16c03])
def n4x1:=(B n4d1)
def n4d2:=F Wd 461 (Y n4w 477 512 [0x19877a75e0d133ae419eac1a46067dc7a7970b586f666587bd13d2e3bed0])
def n4x2:=(B n4d2)
def n4d3:=F Wd 461 (Y n4w 477 512 [0x330e0308fcfbcf5d9f6a2dea237ab26fb9fbc031ea8f7a926f67d2e7d41ef578df7642c7aa7d2935449f4263bd486f538])
def n4x3:=(B n4d3)
def n4d4:=F Wd 461 (Y n4w 477 512 [0x7eeadea8f7ab1])
def n4x4:=(B n4d4)
def n4d5:=F Wd 461 ((U 512 56 [0x4f5fcd2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 6:=by
  have f1:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 0) rfl rfl
  have q1 : L n4T 1 n4d1:=(f1 n4d1 (U 2 512 []) (by decide +kernel))
  have e1 : 3 = n4d1.length:=by decide +kernel
  have f2:=S n4cfg (nx:=n4x1) q1 e1 rfl
  have q2 : L n4T 2 n4d2:=(f2 n4d2 (U 16 128 [0xe82e8e00287ed]) (by decide +kernel))
  have e2 : 17 = n4d2.length:=by decide +kernel
  have f3:=S n4cfg (nx:=n4x2) q2 e2 rfl
  have q3 : L n4T 3 n4d3:=(f3 n4d3 (U 128 73 [0x62c1441a93a704f881a28d8c3b16447014e8899724fdb1321a9311206484c101bf002cc82322d401241000c]) (by decide +kernel))
  have e3 : 25 = n4d3.length:=by decide +kernel
  have f4:=S n4cfg (nx:=n4x3) q3 e3 rfl
  have q4 : L n4T 4 n4d4:=(f4 n4d4 (U 128 73 [0xc820b7672c4f9e0f8e8d0a27c8411f3ce90823f7eddc04bf81c3284f3c773830c101075c1ae008a05304]) (by decide +kernel))
  have e4 : 3 = n4d4.length:=by decide +kernel
  have f5:=S n4cfg (nx:=n4x4) q4 e4 rfl
  have q5 : L n4T 5 n4d5:=(f5 n4d5 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact hh5 n4B q5 (by decide +kernel)
def n5T:=0x35a035a035a035a
def n5R : List Nat:=[0,1,2,3]
def n5E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false),(0x9999,6,[0,2,3],false)]
def n5Z : List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : hh0 n5R n5T n5Z :=
  (show hh0 n5R n5T n5z0 from zCons (mkMap (m:=0x6240) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n4B n4L (by decide +kernel)) (zNil))))))
def n5C:=(BC (JC 64 7 0x11e14584841840418))
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 7 6 10 n5X:=hh3 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n5d5:=F Wd 461 (Y n5w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 6:=by
  have f5:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 4) rfl rfl
  have q5 : L n5T 5 n5d5:=(f5 n5d5 (U 8 170 [0x30a092611092124d2090249]) (by decide +kernel))
  exact hh5 n5B q5 (by decide +kernel)
def n6T:=0x2e002e002e002e
def n6R : List Nat:=[0,1,2,3]
def n6E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  zNil
def n6C:=(BC [])
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 0 4 12 n6X:=hh3 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n6d3:=F Wd 461 (Y n6w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 4:=by
  have f3:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 2) rfl rfl
  have q3 : L n6T 3 n6d3:=(f3 n6d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n6B q3 (by decide +kernel)
def n7T:=0x24e024e024e024e
def n7R : List Nat:=[0,1,2,3]
def n7E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7z0 : List SliceD:=[(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n7Z : List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  (show hh0 n7R n7T n7z0 from zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x624) n3B n3L (by decide +kernel)) (zNil)))
def n7C:=(BC (JC 16 2 0x80))
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 2 5 11 n7X:=hh3 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7w : Code:=K 11 0x724 512 455 [0x1a5ddbf0867afe]
def n7d3:=F Wd 461 (Y n7w 477 512 [0x639])
def n7x3:=(B n7d3)
def n7d4:=F Wd 461 (Y n7w 477 512 [0x6c7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 5:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3 : L n7T 3 n7d3:=(f3 n7d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n7d3.length:=by decide +kernel
  have f4:=S n7cfg (nx:=n7x3) q3 e3 rfl
  have q4 : L n7T 4 n7d4:=(f4 n7d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact hh5 n7B q4 (by decide +kernel)
def n8T:=0x2ce02ce02ce02ce
def n8R : List Nat:=[0,1,2,3]
def n8E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false)]
def n8Z : List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  (show hh0 n8R n8T n8z0 from zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zNil))
def n8C:=(BC (JC 16 1 0x0))
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 1 6 10 n8X:=hh3 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n8d3:=F Wd 461 (Y n8w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 4:=by
  have f3:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 2) rfl rfl
  have q3 : L n8T 3 n8d3:=(f3 n8d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n8B q3 (by decide +kernel)
def n9T:=0x2ee02ee02ee02ee
def n9R : List Nat:=[0,1,2,3]
def n9E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  zNil
def n9C:=(BC [])
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 0 7 9 n9X:=hh3 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n9d3:=F Wd 461 (Y n9w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 4:=by
  have f3:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 2) rfl rfl
  have q3 : L n9T 3 n9d3:=(f3 n9d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n9B q3 (by decide +kernel)
def n10T:=0x246024602460246
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10z0 : List SliceD:=[(0xf0f,4,[0,3,1],false)]
def n10Z : List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  (show hh0 n10R n10T n10z0 from zCons (mkMap (m:=0x4062) n0B n0L (by decide +kernel)) (zNil))
def n10C:=(BC (JC 16 5 0x4714412312110))
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 5 4 12 n10X:=hh3 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n10d4:=F Wd 461 (Y n10w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 5:=by
  have f4:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 3) rfl rfl
  have q4 : L n10T 4 n10d4:=(f4 n10d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh5 n10B q4 (by decide +kernel)
def n11T:=0x1818181818181818
def n11R : List Nat:=[0,1,2]
def n11E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  zNil
def n11C:=(BC [])
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 0 2 6 n11X:=hh3 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11w : Code:=K 41 0x1cb9327c4c8 512 455 [0xfee6b4a911a74af1648238998c65ee74995239eef3ec73d]
def n11d2:=F Wd 461 (Y n11w 477 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n11x2:=(B n11d2)
def n11d3:=F Wd 461 (Y n11w 477 512 [0x11122deb3dc59e999e82cf5e67ba])
def n11x3:=(B n11d3)
def n11d4:=F Wd 461 ((U 512 56 [0x4f5fcd2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 5:=by
  have f2:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 1) rfl rfl
  have q2 : L n11T 2 n11d2:=(f2 n11d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n11d2.length:=by decide +kernel
  have f3:=S n11cfg (nx:=n11x2) q2 e2 rfl
  have q3 : L n11T 3 n11d3:=(f3 n11d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n11d3.length:=by decide +kernel
  have f4:=S n11cfg (nx:=n11x3) q3 e3 rfl
  have q4 : L n11T 4 n11d4:=(f4 n11d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact hh5 n11B q4 (by decide +kernel)
def n12T:=0x18a018a018a018a
def n12R : List Nat:=[0,1,2,3]
def n12E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,5,[0,1,3],false)]
def n12Z : List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  (show hh0 n12R n12T n12z0 from zCons (mkMap (m:=0x4602) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n11B n11L (by decide +kernel)) (zNil)))))
def n12C:=(BC (JC 32 5 0x879c4100))
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[]],[1,3,7,8],[0,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 5 4 12 n12X:=hh3 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12w : Code:=K 21 0x1cb270 512 455 [0x5f9fcd2eee4d7c74470779b3d]
def n12h : Code:=K 11 0x760 8 1365 [0x2b508]
def n12d3:=F Wd 461 (Y n12w 477 512 [0x3ca143e6])
def n12x3:=(B n12d3)
def n12d4:=F Wd 461 (Y n12w 477 512 [0xa78eae3b15c77971d6])
def n12x4:=(B n12d4)
def n12d5:=F Wd 461 (Y n12w 477 512 [0xf1d])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 6:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n12d3.length:=by decide +kernel
  have f4:=S n12cfg (nx:=n12x3) q3 e3 rfl
  have q4 : L n12T 4 n12d4:=(f4 n12d4 (U 8 170 [0x21c0b0ad]) (by decide +kernel))
  have e4 : 4 = n12d4.length:=by decide +kernel
  have f5:=S n12cfg (nx:=n12x4) q4 e4 rfl
  have q5 : L n12T 5 n12d5:=(f5 n12d5 (Y n12h 5 16 [0x554006ebe3bf550]) (by decide +kernel))
  exact hh5 n12B q5 (by decide +kernel)
def n13T:=0x3e003e003e003e
def n13R : List Nat:=[0,1,2,3]
def n13E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n13Z : List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x6420) n2B n2L (by decide +kernel)) (zNil))
def n13C:=(BC (JC 16 5 0x4614514214110))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 5 5 11 n13X:=hh3 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n13d4:=F Wd 461 (Y n13w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 5:=by
  have f4:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 3) rfl rfl
  have q4 : L n13T 4 n13d4:=(f4 n13d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact hh5 n13B q4 (by decide +kernel)
def n14T:=0x3ee03ee03ee03ee
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zNil)))
def n14C:=(BC (JC 16 4 0x47144108))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 4 8 8 n14X:=hh3 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n14d4:=F Wd 461 (Y n14w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 5:=by
  have f4:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 3) rfl rfl
  have q4 : L n14T 4 n14d4:=(f4 n14d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact hh5 n14B q4 (by decide +kernel)
def n15T:=0x1ac01ac01ac01ac
def n15R : List Nat:=[0,1,2,3]
def n15E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,5,[0,2,3],false),(0xf0f,4,[1,0,3],false),(0xff,3,[1,2,0],false),(0x9999,4,[0,2,3],false)]
def n15Z : List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x4620) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x6024) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x427) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n0B n0L (by decide +kernel)) (zNil))))))
def n15C:=(IC 16 (BC (JC 64 16 0x45410888921450c96741290494506047448612124841801041)) (BC (JC 16 5 0x4616345a45947941452)))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[]],[2,3,5,7,8],[0,1,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 21 5 11 n15X:=hh3 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15w : Code:=K 61 0x1d7264f261c57264 512 455 [0x5f9a5cfced39888e460d451d0c9a47a36414d8ed8fee74f79b9beee7aeb7071a489a4b]
def n15h : Code:=K 43 0x75c91999a64 32 819 [0x648b10692aa209c0f49693839ab]
def n15d2:=F Wd 461 (Y n15w 477 512 [0x275b61b55])
def n15x2:=(B n15d2)
def n15d3:=F Wd 461 (Y n15w 477 512 [0xbbc967205467cb41d5b9a77239273948247bcb7376ce4a8e41b6570d59cd83])
def n15x3:=(B n15d3)
def n15d4:=F Wd 461 (Y n15w 477 512 [0xbbcaba472dc95981aeff7d03cf9d53472f367fdf4d7375d82e475c4e41bd7375d76ce55e39cab473aeb8139570e72ad59d7583])
def n15x4:=(B n15d4)
def n15d5:=F Wd 461 (Y n15w 477 512 [0x3ca6835dfef2aeb9d75e39d7580])
def n15x5:=(B n15d5)
def n15d6:=F Wd 461 ((U 512 56 [0xbf4f5fcd2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 7:=by
  have f2:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 1) rfl rfl
  have q2 : L n15T 2 n15d2:=(f2 n15d2 (U 16 128 [0xf]) (by decide +kernel))
  have e2 : 2 = n15d2.length:=by decide +kernel
  have f3:=S n15cfg (nx:=n15x2) q2 e2 rfl
  have q3 : L n15T 3 n15d3:=(f3 n15d3 (U 32 102 [0x3d9e73d6cf3c1f5]) (by decide +kernel))
  have e3 : 14 = n15d3.length:=by decide +kernel
  have f4:=S n15cfg (nx:=n15x3) q3 e3 rfl
  have q4 : L n15T 4 n15d4:=(f4 n15d4 (U 64 85 [0x28830c41177da6d981d3cf5601800226000c045c00382238d7c31008422601de1c27476c11c76874c91d92491c37981802d64965c40d5]) (by decide +kernel))
  have e4 : 21 = n15d4.length:=by decide +kernel
  have f5:=S n15cfg (nx:=n15x4) q4 e4 rfl
  have q5 : L n15T 5 n15d5:=(f5 n15d5 (Y n15h 21 64 [0x14ff6df78ee3bfe87c6e2eadaa153ca423c4a4c3e17874c3b0e576cb254a83cab0bbc4a5853c2ff9df82a5eba499b4e5b62dbe81d799e5b7dbfa1b6faf73cb3ee,0x575666637ff43fdfed292a8ca9229fa4ef]) (by decide +kernel))
  have e5 : 6 = n15d5.length:=by decide +kernel
  have f6:=S n15cfg (nx:=n15x5) q5 e5 rfl
  have q6 : L n15T 6 n15d6:=(f6 n15d6 (U 32 102 [0x2a3c8c842106426883b0701186e120481]) (by decide +kernel))
  exact hh5 n15B q6 (by decide +kernel)
def n16T:=0x3ce03ce03ce03ce
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zNil)))
def n16C:=(BC (JC 16 4 0x23121108))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 4 7 9 n16X:=hh3 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n16d4:=F Wd 461 (Y n16w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 5:=by
  have f4:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 3) rfl rfl
  have q4 : L n16T 4 n16d4:=(f4 n16d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact hh5 n16B q4 (by decide +kernel)
def n17T:=0x3c8fa0003c8fa
def n17R : List Nat:=[0,1,2,3,4]
def n17E : List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,0,16)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17z0 : List SliceD:=[(0x55555555,6,[2,1,3,4],false),(0xaaaaaaaa,4,[3,1,2,4],false),(0x33333333,5,[0,2,4,3],false),(0xf0f0f0f,5,[1,4,3,0],false),(0xff00ff,5,[0,2,1,4],false),(0x11111111,4,[2,4,3],false),(0xa0a0a0a,3,[3,1,4],false),(0xf000f,3,[0,4,1],false)]
def n17Z : List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  (show hh0 n17R n17T n17z0 from zCons (mkMap (m:=0x86240) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x83641) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x68402) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x56039) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x80462) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x46200) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x63041) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x40062) n3B n3L (by decide +kernel)) (zNil)))))))))
def n17C:=(BC (JC 64 8 0x28818e10c08))
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[1,3,4,5,6,7,11,14,15,16,17],[0,2,8,9,10,12,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 8 11 21 n17X:=hh3 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17w : Code:=K 11 0x724 512 455 [0x2fd3d7f34bbb9f]
def n17d6:=F Wd 461 (Y n17w 477 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 7:=by
  have f6:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 5) rfl rfl
  have q6 : L n17T 6 n17d6:=(f6 n17d6 (U 8 170 [0x2bae18596524934932911b71850c4301082]) (by decide +kernel))
  exact hh5 n17B q6 (by decide +kernel)
def n18T:=0x256025602560256
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18z0 : List SliceD:=[(0x3333,4,[0,3,2],false)]
def n18Z : List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zNil))
def n18C:=(BC (JC 16 3 0x231211))
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 3 5 11 n18X:=hh3 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n18d4:=F Wd 461 (Y n18w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 5:=by
  have f4:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 3) rfl rfl
  have q4 : L n18T 4 n18d4:=(f4 n18d4 (U 4 256 [0x2aa4]) (by decide +kernel))
  exact hh5 n18B q4 (by decide +kernel)
def n19T:=0x37c037c037c037c
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,6,[1,2,3],false),(0xff,4,[1,0,2],true)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x635) n0B n0L (by decide +kernel)) (zNil))))
def n19C:=(BC (JC 32 11 0x232515284941491a4892429204a010))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[2,3,4,5,6,8,9],[0,1,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 11 7 9 n19X:=hh3 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n19d6:=F Wd 461 (Y n19w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 7:=by
  have f6:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 5) rfl rfl
  have q6 : L n19T 6 n19d6:=(f6 n19d6 (U 16 128 [0xa9008706543021220221221221221]) (by decide +kernel))
  exact hh5 n19B q6 (by decide +kernel)
def n20T:=0xee0ee000ee0ee
def n20R : List Nat:=[0,1,2,3,4]
def n20E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,1,9),(4,5,21)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20z0 : List SliceD:=[(0x55555555,4,[3,2,4,1],false)]
def n20Z : List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x63490) n6B n6L (by decide +kernel)) (zNil))
def n20C:=(BC (JC 16 1 0x0))
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[1,2,3,5,6,7,13,14,15,17,18,19],[0,4,8,9,10,11,12,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 1 12 20 n20X:=hh3 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20w : Code:=K 11 0x724 512 455 [0x2fd3d7f34bbb9f]
def n20d4:=F Wd 461 (Y n20w 477 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 5:=by
  have f4:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 3) rfl rfl
  have q4 : L n20T 4 n20d4:=(f4 n20d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n20B q4 (by decide +kernel)
def n21T:=0x35e035e035e035e
def n21R : List Nat:=[0,1,2,3]
def n21E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xff,4,[2,1,0],true),(0x9999,6,[0,2,3],false),(0xa5a5,4,[1,3,0],false),(0xcc33,4,[0,2,1],false)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x247) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n2B n2L (by decide +kernel)) (zNil))))))))
def n21C:=(IC 16 (BC (JC 64 16 0x22251506a2105851a2238486141c488306280102344851)) (BC (JC 64 9 0x189122220517141a5051724541c884945a4859)))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[],[0,2]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 25 7 9 n21X:=hh3 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21w : Code:=K 45 0x1e2f261f21a8 512 455 [0x737277e9ee772b633a9d083d1690a4501deef3ad99be873f3cfe]
def n21h : Code:=K 51 0x7c70fc9932624 32 819 [0x1012bcc01e2b49c5893da4e5dd4483722]
def n21d3:=F Wd 461 (Y n21w 477 512 [0xe3afc743eeab3d0d887ef7a1e])
def n21x3:=(B n21d3)
def n21d4:=F Wd 461 (Y n21w 477 512 [0xbb57f1a6109724bb55b1e9e5d03ee8133eee8d3ed591d03f7ba05ef6ab35433aa6e])
def n21x4:=(B n21d4)
def n21d5:=F Wd 461 (Y n21w 477 512 [0xb55b1d1aa3b340fba2e])
def n21x5:=(B n21d5)
def n21d6:=F Wd 461 ((U 512 56 [0xbf4f5fcd2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 7:=by
  have f3:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 2) rfl rfl
  have q3 : L n21T 3 n21d3:=(f3 n21d3 (U 32 102 [0x7027013a89]) (by decide +kernel))
  have e3 : 6 = n21d3.length:=by decide +kernel
  have f4:=S n21cfg (nx:=n21x3) q3 e3 rfl
  have q4 : L n21T 4 n21d4:=(f4 n21d4 (U 64 85 [0xd05c42200001e40048008259069054d4107907507c619f84274d34009d45214369c5826c26463010503c100d34d3413c13c05d75d83d7]) (by decide +kernel))
  have e4 : 15 = n21d4.length:=by decide +kernel
  have f5:=S n21cfg (nx:=n21x4) q4 e4 rfl
  have q5 : L n21T 5 n21d5:=(f5 n21d5 (Y n21h 25 64 [0x4100071c0826f0be134635f1618ddf59e29b76c2731be4fe4a40f9f06aca1a554c4f8aa2ee50ce528dfabf03ce294a5077bbdddddecddb7353dcdde66f333333,0x32f52d204d07c25b867a3a6e8551]) (by decide +kernel))
  have e5 : 5 = n21d5.length:=by decide +kernel
  have f6:=S n21cfg (nx:=n21x5) q5 e5 rfl
  have q6 : L n21T 6 n21d6:=(f6 n21d6 (U 64 85 [0x1427021487c509e21d6c21590e28050836822031c3]) (by decide +kernel))
  exact hh5 n21B q6 (by decide +kernel)
def n22T:=0x36c036c036c036c
def n22R : List Nat:=[0,1,2,3]
def n22E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,6,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n22Z : List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x2605) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x563) n1B n1L (by decide +kernel)) (zNil))))))
def n22C:=(BC (JC 64 8 0x462504923248420018))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[2,3,5,6,8,9],[0,1,4,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 8 6 10 n22X:=hh3 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n22d6:=F Wd 461 (Y n22w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 7:=by
  have f6:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 5) rfl rfl
  have q6 : L n22T 6 n22d6:=(f6 n22d6 (U 8 170 [0x1c24f3a0350c864021661]) (by decide +kernel))
  exact hh5 n22B q6 (by decide +kernel)
def n23T:=0x25a025a025a025a
def n23R : List Nat:=[0,1,2,3]
def n23E : List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0x9999,4,[0,2,3],false),(0xaa55,4,[2,1,0],false),(0xcc33,4,[0,2,1],false)]
def n23Z : List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6246) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n2B n2L (by decide +kernel)) (zNil))))))
def n23C:=(BC (JC 64 11 0x11c14626045251012105049418008))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 11 5 11 n23X:=hh3 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23w : Code:=K 43 0x73e2646e4c8 512 455 [0x27afe140950439eef47a1cfcdb4b9b93b1c9d7cb24e12c7f7e]
def n23h : Code:=K 23 0x7592e0 16 1024 [0xb2a976154830]
def n23d3:=F Wd 461 (Y n23w 477 512 [0xf652c76161bb6eecfd])
def n23x3:=(B n23d3)
def n23d4:=F Wd 461 (Y n23w 477 512 [0x22ebd0a8d794f5338ec958ece58ecbb8ecc58ecdb8ecbd])
def n23x4:=(B n23d4)
def n23d5:=F Wd 461 (Y n23w 477 512 [0x9d9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 6:=by
  have f3:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 2) rfl rfl
  have q3 : L n23T 3 n23d3:=(f3 n23d3 (U 2 512 []) (by decide +kernel))
  have e3 : 4 = n23d3.length:=by decide +kernel
  have f4:=S n23cfg (nx:=n23x3) q3 e3 rfl
  have q4 : L n23T 4 n23d4:=(f4 n23d4 (U 16 128 [0x870354b203610d201e210c3001c01a980]) (by decide +kernel))
  have e4 : 10 = n23d4.length:=by decide +kernel
  have f5:=S n23cfg (nx:=n23x4) q4 e4 rfl
  have q5 : L n23T 5 n23d5:=(f5 n23d5 (Y n23h 11 32 [0x16f5fa78f0a50bb9f877767977f0a]) (by decide +kernel))
  exact hh5 n23B q5 (by decide +kernel)
def n24T:=0x3de03de03de03de
def n24R : List Nat:=[0,1,2,3]
def n24E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xff,4,[0,2,1],true)]
def n24Z : List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x463) n2B n2L (by decide +kernel)) (zNil))))))
def n24C:=(BC (JC 64 5 0x18400808))
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[1,2,3,4,6,7,8,9],[0,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 5 8 8 n24X:=hh3 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n24d5:=F Wd 461 (Y n24w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 6:=by
  have f5:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 4) rfl rfl
  have q5 : L n24T 5 n24d5:=(f5 n24d5 (U 8 170 [0x92492648e40490441024c2]) (by decide +kernel))
  exact hh5 n24B q5 (by decide +kernel)
def n25T:=0x1a001a001a001a
def n25R : List Nat:=[0,1,2,3]
def n25E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0x3333,4,[0,2,3],false)]
def n25Z : List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zNil))
def n25C:=(BC (JC 16 5 0x4614514214110))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 5 3 13 n25X:=hh3 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n25d4:=F Wd 461 (Y n25w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 5:=by
  have f4:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 3) rfl rfl
  have q4 : L n25T 4 n25d4:=(f4 n25d4 (U 8 170 [0x23000440]) (by decide +kernel))
  exact hh5 n25B q4 (by decide +kernel)
def n26T:=0x6000600060006
def n26R : List Nat:=[0,1,2,3]
def n26E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n26Z : List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zNil))
def n26C:=(BC (JC 16 5 0x4614514214110))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 5 2 14 n26X:=hh3 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n26d4:=F Wd 461 (Y n26w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 5:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4 : L n26T 4 n26d4:=(f4 n26d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh5 n26B q4 (by decide +kernel)
def n27T:=0x25a0000025a
def n27R : List Nat:=[0,1,2,3,4]
def n27E : List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,1,17)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27z0 : List SliceD:=[(0x33333333,5,[0,3,2,4],false),(0xcccccccc,5,[0,2,3,4],false),(0x330033,4,[0,2,4],false),(0xffff,6,[0,1,2,3],false),(0xaa55aa55,5,[2,1,0,4],false),(0xcccc,4,[0,2,3],false)]
def n27Z : List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x84602) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x60402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x86246) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n2B n2L (by decide +kernel)) (zNil)))))))
def n27C:=(BC (JC 64 9 0x2881043650994165019200))
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 9 5 27 n27X:=hh3 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27w : Code:=K 11 0x724 512 455 [0x2fd3d7f34bbb9f]
def n27h : Code:=K 19 0x674c8 16 1024 [0x817954326]
def n27d6:=F Wd 461 (Y n27w 477 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 7:=by
  have f6:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 5) rfl rfl
  have q6 : L n27T 6 n27d6:=(f6 n27d6 (Y n27h 9 16 [0x404155403fefeffffef555b5834a90beff]) (by decide +kernel))
  exact hh5 n27B q6 (by decide +kernel)
def n28T:=0x12c012c012c012c
def n28R : List Nat:=[0,1,2,3]
def n28E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0xaaaa,4,[1,2,3],false),(0x3333,5,[0,2,3],false),(0xf0f,4,[1,0,3],false),(0xff,4,[1,0,2],false),(0x9999,4,[0,3,2],false),(0xa5a5,6,[0,1,3],false)]
def n28Z : List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x4620) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x6024) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x625) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4622) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n4B n4L (by decide +kernel)) (zNil))))))))
def n28C:=(IC 48 (IC 16 (BC (JC 64 16 0x41050814246291814642091908a4225071450514945450818200)) (IC 16 (BC (JC 64 16 0x4145288e141451487242451194541298511a412501121c485921851212045189)) (BC (JC 64 16 0x43c70474488872654049a48926144c88d94644851724445a08624345811526b21c8891)))) (IC 16 (BC (JC 64 16 0x6541c8890726923488d16a2369851e26345490b14122c9051424541091d96741488b121468)) (IC 16 (BC (JC 64 16 0x47c5851f24145c98117245c5191d24746499d0724140c88f16540c90107247850316822c98d172)) (BC (JC 64 1 0x1051f2)))))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[[]],[2,3,5,8],[0,1,4,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 81 4 12 n28X:=hh3 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28w : Code:=K 129 0x1fe39320fa9642dc86f4c793264772644 512 455 [0x12725e1ee772a3cb6430b5f2cb2afebf17ba466c7d8e9d499146ed9cee6f46270d81096cf269ec82c9488943f3d1a889c89435148903b97c9c5e01dde82451c48c4310ea712766da5cf]
def n28h : Code:=K 163 0x7b783cb4437e135647485ebe4c9c4e4c5e2646e24 128 585 [0x113962d2993c8d0118d427386a88a0006d984368747082c36549911c6097668d952e068862111f3d58ad526427054f9b322c282fde37663d92974ba02f487cc0450c49395a9c287]
def n28d2:=F Wd 461 (Y n28w 477 512 [0x371297f7d5e5fcfca5c4bd4bfbf15394d56dd6d4e5356a53d438a5c761453ba301294b893ca05464a39c0a584ae52fcf864bfc6a975f57fff593be8dca5bb4aa,0x14])
def n28x2:=(B n28d2)
def n28d3_0:=F Wd 461 (Y n28w 477 512 [0x15cfd8ba131741d0951bf577dd52aa5b7e89ca5fe0abfba0fce9d5fb615fb41ab5f4a32fde97053eafc0eff592a9ced82329478c577fac154b086060a5f82162,0x3ea0b252de0ae528f0ab84c0c978629fe5efa6a97bc49296df22afde56442ac29f564615fffd57841f00febfd64e781b94a35c6852dbe0fc8e578d43329ce922,0xbc151928e3aa9ea27b2f04ca539419c2e653076d26aa36e95b73aafc881abacaf47095b7695e8192b3a07f832d5455b4c25f651b4ba528fc5c294])
def n28d3_1:=F Wd 461 (Y n28w 477 512 [0xeda5cacb4a97429e5f91cafd9f54ba102340b37a56dda8947b55c289f325e74c14dd674914a3daa9bd2e8093f64a3c234a53d2a7a74114bd1d57ba29929ba36a,0x47a0fef83af83e8a5951e06997d5feff0ca3c0b1e8eca71e0f795f839f94c1f52fc18c14bf0762a51b55b41a77746538daadbb6a5ef53aa5b569a32c3149f9ca,0x2fdb4ea5dbc9aadbf5fd2fefae609e0f])
def n28d3:=(n28d3_0 ++ n28d3_1)
def n28x3:=(I 64 (B n28d3_0) (B n28d3_1))
def n28d4_0:=F Wd 461 (Y n28w 477 512 [0x5e781194bde0aa711dd04bb81305d51bc2ccf0a99fb15e78c54789eadddcc177f579eb0552f3c064a5ef055bc06060a5ef055e74812bc19505ca5e0babcf0162,0x6533c2bcff573c3f8a0a5e7fa27297bc157b683fcf0ade2315b41e083bbc675c7fb9969c1b63eab780c56f04d228cbf8f782a982ea99e1705c33c3fabcf592a9,0x2f7a82394bcf045297bce3e2979e06c52dbbeeaa5b738d0a591cac8e7564740cca5edc08de1ac5314acf0b9e1b15b77d5cf0feb9e354aa])
def n28d4_1:=F Wd 461 (Y n28w 477 512 [0x411fc358a37856f01f0c946f0af3fd2694bcff49852fc15618a757b703f043053c2b6e0783f5fe5e0782eaf3c1aa5ef055ff85d5ef03ff7857beab0b83787fac,0x5d7f03fdfe0f6d02368baa36832381ea8c2b6e6c56dc8c2579cca4b9cc84af3984beca3ceaf3a6174a51e7579d30b852c2e5a297bd4164a5ede09e52f782af6d,0x2eea4d06441b6e81b6e83ba971b4eb2a3c0f7f855b72d2b6e8712b6b455ea8aa3ba08ce832b99c2c729f1db4b8f3bc])
def n28d4_2:=F Wd 461 (Y n28w 477 512 [0xbcf073294bbc1ee7854cf98a99fb2d52db811bc464bcf06f2979e0d252f7a079d78546f98a8f11f546fd93d979e0ca52f3c184a51b55b4e94d6298a562fdb77d,0xca36823f898d2e1ac5317be36e754cf1fec92c79d1e52f7a9db25e784694b23a11652d3b9d1452c2e872946d047f0d62f7c6dd0af3e62bcfd8992f7c6dd07429,0x269e7cc97bc15cd13cec3292c79d8252982ea8de166788fcbcf0bd2964742eca5a773ae8a5ef055e75387e5e785314bcf09d294cf09a29358a62f7c6dce922])
def n28d4_3:=F Wd 461 (Y n28w 477 512 [0x1e3aff1d14b023f86997c1feff07b3e09bd03d1c207a3040f6d03d0c20470a207a1240f40c813404813053abcef62579dd64af3ba8a24d3cec52946d047e7cc,0xe0aa71dd0b8dbbd2bdef52bdea2a4adb9d4adb81e0a7d5ef5455ef052a36e811f741b73a0eea741e3de664b1c49638627c76e2e3b3171d94b86aeb8eae5c74a2,0x17831825783b14a98bdd154c5eda57969a2af41c95ddc14f28f047b6aa3f8fdb41b7c883db7595eda5f547f191])
def n28d4_4:=F Wd 461 (Y n28w 477 512 [0x5832395ef17c32fc5e0fa97e08765ef062a5e0a7e5dc09a0dbe441fbba0fd9d03afe57df0cc1623dc70c4f8fbfc7452c1547a3aa98bc0f073eaf06384a9821d7,0x2dbe474a3c0d628fe3f])
def n28d4:=((n28d4_0 ++ n28d4_1) ++ (n28d4_2 ++ (n28d4_3 ++ n28d4_4)))
def n28x4:=(I 128 (I 64 (B n28d4_0) (B n28d4_1)) (I 64 (B n28d4_2) (I 64 (B n28d4_3) (B n28d4_4))))
def n28d5_0:=F Wd 461 (Y n28w 477 512 [0x16dcf0aa979e05052f05d5b78eef1f7a94f71e0bc2bce0f3c7d28cbc17579e2552eee0782ea98a5ebde2db9e15e789eae787f579e0a22a97bcf018297bcf0172,0xbf7c7778ceb03dfe0f2d03cd1756dc08f71eff78579db3ecbef5e780c979e09a52f05d5f8b6e2eeee3c178579c1e78faff2f05d5e78ac979c7e52db9e3552f1,0x16f087294bd79e1325e783a14a62eee78579e03f6a979e23251f129e78579e23eaf3c364f65b72bc154c52b1])
def n28d5_1:=F Wd 461 (Y n28w 477 512 [0x5ef503cea0793e0f5441e0a789479d51e78cc97bcf0c329782ea98b6e788fcb6e785e14bc1757bcf01f94c5e75479e3b25ef3c240a5b73c2bce1f6c96dcf08c2,0xfa546d0477411fc3589abdce95ea626af52f7344fc52f5e9588f712cc5fbe1abd4bd4a78bba9378c8f1b6eb897af78b6dde3cef1a7703de2f823dc7bfc20f7a0,0x17bc194781eff0abc10eabc18a797b6832395ef055e])
def n28d5:=(n28d5_0 ++ n28d5_1)
def n28x5:=(I 64 (B n28d5_0) (B n28d5_1))
def n28d6:=F Wd 461 (Y n28w 477 512 [0x1782f298bf14a7c6de3bb81eff0782f12f3c47e5e780fcbcf0d92f3c5aa5e789ecbceaf3c7d979e1fe5e7828cbcf02a])
def n28x6:=(B n28d6)
def n28d7:=F Wd 461 ((U 512 56 [0xbf4f5fcd2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 8:=by
  have f2:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 1) rfl rfl
  have q2 : L n28T 2 n28d2:=(f2 n28d2 (U 64 85 [0x19d76ef62ca]) (by decide +kernel))
  have e2 : 21 = n28d2.length:=by decide +kernel
  have f3:=S n28cfg (nx:=n28x2) q2 e2 rfl
  have q3 : L n28T 3 n28d3:=(A (f3 n28d3_0 (U 128 73 [0x2cdc3381ab628e5cde6ad5cdf6ad293a6ad9db94466bd63066ad3a75080b162e935ab4690d1a3468d76d45d9b02eba2]) (by decide +kernel)) (f3 n28d3_1 (U 128 73 [0x2a1e3e67222324911fc353199ae60653aa61156c6672243e64ce144e9cbaa37dae07779ca4c17ac59327ccb532d5b12b8e9a07b64861f3f9711fb466edb]) (by decide +kernel)))
  have e3 : 116 = n28d3.length:=by decide +kernel
  have f4:=S n28cfg (nx:=n28x3) q3 e3 rfl
  have q4 : L n28T 4 n28d4:=(A (A (f4 n28d4_0 (Y n28h 81 256 [0x17ca7c203e1568ac454ab4af6e6a3aac5ebf00a979e03e73c002927e3d49941e10794f4e7c2a96c85473c01954e2aa71a8e2a950529ea65ed66e17977e55189d9,0x2d8e6c331498619ae705305882a1f05c97a5f9dcd5a96ec5c861af8c3f5717e848dc5eae2ed0335b9765f9c04b55940ff3b8b95cf1566578515146bc85df7177,0x13562931eed86835566305f06b61768876988ed36d1c8c57a2ab24cd364996]) (by decide +kernel)) (f4 n28d4_1 (Y n28h 81 256 [0x3636e8c778f94f7c0ab6c577cac1b22ae361c7df76cf31dda63bb5e5b746aaf28db9729beb8db1ae8ae116fae364df1ab9c6a6b613535569ba6c9c62db29cd91,0x5829e9fc9ea9fc3b4713e710f1752b1b63054b8e55fac17d9449c5f227929efbdcc5c1dee167e158aa53cc9ba3cdb8aaf1131bc44c6c1c07195ddba779afbc37,0x711358cca892cb092e31194558b39ad456583e2cc60d6c7fa02c40c4bf00fc60c6232c5ce53400607045ca22a514b01c4c0510f3ae0dec561a773020e000ba1c,0x5ce47c60be0d6c2f0d1c0e61688b09661d61f3535c586b663167806f9da3733bd96a]) (by decide +kernel))) (A (f4 n28d4_2 (U 256 64 [0x20f00079197000f5406018e039f0017008f9c8e06028d0c0000282804046288abac838b7d35353e06608b040f0fc4150f280f852dae0f2828aa0f288b5b09c4,0x117669aae433999af34997c070665300017654334ae34980700553fa99600001400ad131300001014027d037c64780078001764000f93010092000100630101,0x40394c9b1701b70614b2063596a001029f2801001213bf403fa901073407660000]) (by decide +kernel)) (A (f4 n28d4_3 (Y n28h 81 256 [0xab9879bbf8b2f94b26c6d74d50b0a4bf2ef6d939773d4272ea2b473b9bca2bcf0bf8ea829481655c309104f400167e7282b65ea480db64c2d13b3ec65279dae2,0x642f4f4d4d4dfdf99a76a7a75757dfdffff5cace570bda644a280ae057576e17bd2af750d3102560600000595430aeca098afd8bb5562e9b1eb6d8bed5444ae0,0x3633dd18e613d840c6a24a512357ccc6628ae89b2bacacb650534a14285157554a09b2d2ca2a2660e3efbb74951cf]) (by decide +kernel)) (f4 n28d4_4 (U 256 64 [0x128c2012828130606291313c1132b061e012206c012bf012a220629bebc2c1301229322b88f2401b6242406292222b5b42222220000060606b31084010614b2,0x14babb13047517001759041713b213171718091700001e1717b023091313c1be1317137718b01713c01313581371a7091700002800281e5e0928285d09c4281e,0x91769281414131474140404131379bb7c51b5b6b307b2191927ba1726131317b400005fb90909090973090917141413142800140072]) (by decide +kernel)))))
  have e4 : 285 = n28d4.length:=by decide +kernel
  have f5:=S n28cfg (nx:=n28x4) q4 e4 rfl
  have q5 : L n28T 5 n28d5:=(A (f5 n28d5_0 (Y n28h 81 512 [0x80117800d2f40638b2ff574b32c5969358c13364aa64aecb0b9697e67db7a654b7152d40d2ba54af952a9d8a95d2a33819f19cb2cad795e8426d1526558dacd6,0x119c34a49f28d25bf5bd7b924b24e96e19cc918e314d97625b1c2fdb6e9116a30c74b31a532cd963b2565a36e95bd2a5c8c117a000000192314001863e0003c00,0x4e560e70e75a18c61131862c231878594ce160e91d6d3c5e33a2de64b7ed799a635c493b99e34b4a6d8d9529a524729557873beed94ea544a53446aa96949277,0x440fba20f37fdcb876841c210221ed7f4fffb9a77ae0cf72e5c3a573cfb9eee3f37de798f527c3e09368dd7dc64b66e5cb970eb47e27d92cbe318c60ed6041c6,0x2d9fed465084e24048484084148384088216f44fdffd64b3fc8590d21e40da9fe87c8fd127d893edfa1628cc8c97b8e38f72e083d43883ad880e38f52891d07,0x12deb6269292d19e2491dce979cee749c5cfb94aacdb92471db9d12325273a5673b9cb31248e939ce6a4d74a34b6d27dbf63924bffffffddddffff6db6db6dd26,0xa86909e9afb0d4ddd405a9f93926c3609388f9696e64bf19345a91bd3d16add3747a27526f32597c17c17912139152bba6ec6205d0bc82ecbad2654aa6e2a559,0x9314b4891e89f053dfbbec966e9490380e152a4a8e3edf9288da392325ee3ee39a6dd25282df750dbc84dc5c71e1bd4227744df7b15237dfff76427e2a56448,0x1c58cdacb2891fb2cb3fecb2cb2c5cc5960021c624caa3b3d56007eaa2e22cb64db22bdc9a7e75b4de0afa2fa9f3965dd596595a53ca89532aaf4dd437ca6a448,0xb1d931c62ede0bafec17f3f9d9114f3976d9774a9977bbc2ea59c5f18614c0b186f186358c385309e6630e629536f0f0c767097321aadab1a558b5acb0b42b2c,0x2c9f625ce93126fa0924bebd0cd9d7e2fd965cf73062e7398737d09d085991c747435665dd0ebd61e1b6fa1e305f05f18c63184c233ec35f05d7961e1d76c2f6,0x96f182e5cbe0be20904842106b4d3a14ba992ee6c19ac66002ea61d0654da8e2716a4beb6ad28bd6f54b6d45618360e52f2b5425ed6d6d5a31765db6ebd5a6b5,0x18d44fb2dabfcc46edb0a8b7f159fb722cfc1228c9033526749c8ed61ad34ec222322b1a359e631eb0b42b18d62c6accbac4dc759953262492938925b7699b6db,0x2890838a71d4cee5a108c5bfbfb0d001cb45a277e6333ae48b7b1499de705d0e18bb1383d049d2c52eb7dbf25925be8ff44841b336e2e4daa108ddfbfff0ff3c,0x1dddd6db6dbc26fffffee7fffb6dc1db3ba77ce99d527eefabe58d0765075d086ffefeefc1db3255d16d615aba2b573c4bc2a936a49d6f7d1b49ef25925bb5dd]) (by decide +kernel)) (f5 n28d5_1 (Y n28h 81 512 [0x1f15f53a7ababe6757aa87c4f57550f79d4924924924d3627187185e9ed79e307f9e15222b145415a5ada84c6591f9949399b416de9365d4c16d5673395acecf,0x100010b8bb1e73257e4a93c992d86cb0b40e6cf069bddd6a65968eced4b79706a07397cf66124ee75757abd5eaeaf57574ca1f528714fc9b33f67ab8c7b4fbbc,0x718006aeaac6ab58c7aa006aea9003cd70ea1f11777865b9265df76cb7843b64a4ad9688dd96aab7a55b542e2f6800002a994000021940a07f80000027d482,0x259722458a9137bff44437fffc44daffff2cb62c216f08109da2f693bf99c97e966b37bb7489b6695b6dd2b32995a1a1a0cad0657544f1089dc74466dd128be6,0x1dd6ed559e5556def1c6db3556db6ecb555bd3352fb4ff9b3ceeff6de937edb3676db7676f75fa3e965fbbe79cc4e93058bf3b259f392777f77fe443f7644e2dd,0x15f477ff77777761f0f840bc62cb83cc99e63421f23a4948d4a0c9a8ebd7b3c4a3190c6ab7cf281165986865e78ca929794c47d27f165b26d904774fe6725fdd,0x2cd822daecf9aeb8ad135e7f35f653089a5e94293d175866745967eb7cb315e792c46514ce1456452cb70c9e5b367fef7496fc92c91b94cad01012597564975,0x36b448bb6db65db6ebf3769ad5ea1694d21d73fa256a5a90d425bfeeb928b7fbde2569c8d8995c83b5cf232d29b9dc3125685bbbbffbfffffbbbbfffffe5a26,0x155debba230e852cb0292f2fc2cb744858adf9f3fee6925f2392984d0db6db436dbf6eb57fffffffc361b087f97ac5970d997e85508378cfd5f3c5228e9db5b5,0x4c062cb89ce104424a69db42016abea884cfd2927cc757ff7f7ffe0904d87c0be62cbd560079e421e214f48e764ffbd7b5de90f535fbaec93768d3e2f5ed53a5,0x185de78d6a0b9a10fb9e37afcf37c72d339c179e3d56648c703c079e312f3d3fd375517c92f774904dd8428f51683f288c0049c99d085b2850242c214f4876d0,0x22b7ac5177454ac28acab3161f314cb0bb8bd382c1a145ddd9f5ba2eeeab24853da7536f5be38db6db7659bffd4dd4d435b349df241210a3d46a1fefda25182,0x134f88e49dc7adc39247b3d8e1ece70d2ce3a26ffefea1eda14a9be837a7e3cd47a8d51644b2c145ddddffffdfffffffdddd7948a9115b6a1d08bfffd3953d502,0x14824216cad5421065501c7dc7dc71c74b4394d43a662391f7dc741d2d10ed71d93637a8c7724d3e255b0fbef5cab16e39df7dec96f5525da6e965b7aaeea087,0x144455457ad759e50db9eab656ab71595616cb59a14db1b216c96e2a5e16c70e3efbee3ee3957c4a51aa555aa71aea8de790]) (by decide +kernel)))
  have e5 : 124 = n28d5.length:=by decide +kernel
  have f6:=S n28cfg (nx:=n28x5) q5 e5 rfl
  have q6 : L n28T 6 n28d6:=(f6 n28d6 (Y n28h 81 256 [0x3bffec97fea9cc36fffb1dfe217e5e99660845edffffe9fff457ffbf3e7dfaa5aa72ccb16ed2abdaab52ab54badb6db6d6e6db6b5365bf6dd31b68dba19b6db,0x2dbf31b6ff36df56e0e46dbd6ddacdbf6dd31b65b6deffeeffeeeb95bbf21c6fd54b7777f18e17c86e9b6739be91fff7b6ea6eed1dbbaf4e9d7bbffffffa218a,0xffc45fe8889e9fffff0b2ad0f435fffe888889bfff6d7fffffa7fbf3e7dfb74bf414fb222222242488f93809bdcdfa6907236cbd3ccf122222223d488ef36e06,0xb6e966db6f7777777616f3c9de7d6c96c9664a65de64b6df926ae24a126922492777632ddd4ddddd4444dddd538a722e8a9111113777f776aadfd4dd7a74ebdf,0x12498391b46f77672dddddd86aab37555b6f5b638db6db73b365b90bdb6e994c6db446dbc4a9a6db6dffffc556798acfffff2536db6dbf6db73337adbb79b65b4,0x3bffbfffffbbbbfffffe9e9f8d7d85fffbbbbfffe7daaf7f4cf3efdaefb3c59553cd76f982a8a9e257224e925ae24f9444c59111111b64ad4c99d9924ac99999,0x5131e44fffff44f4f9395ab2a6e32332536339abc96b2f48491ea44444259a24e97098efc2abaf6dc5dd15b7444c49250ff4565e56e64b2492dfb65fe64bffff,0xb9eb55eb8b7d7f5eb69891113324c5911b6e91249f3ac35cdb1b124943b6b716c3d6b655a92496f5b3aac9660664bd699a267b02b4b6be71992fc3acef4444,0xc45f0c3acef96a5e32b3d537d5328273f6accb15cd396eafeae155d7c20a79b2ea8a0888eb3b5ea5605797d4ce56b15835ddbbbbba89a9a8898f221949a8c6ea,0x2e732d9765457639316c8e448899922222241c89fffbbbbbffbff1d47c90c0afe48465b0c1aeed]) (by decide +kernel))
  have e6 : 18 = n28d6.length:=by decide +kernel
  have f7:=S n28cfg (nx:=n28x6) q6 e6 rfl
  have q7 : L n28T 7 n28d7:=(f7 n28d7 (U 128 73 [0x29d2c372b84c012b04bc12c51bf6972ebb64255a98ad84]) (by decide +kernel))
  exact hh5 n28B q7 (by decide +kernel)
def n29T:=0x1e001e001e001e
def n29R : List Nat:=[0,1,2,3]
def n29E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n29Z : List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x6420) n2B n2L (by decide +kernel)) (zNil))
def n29C:=(BC (JC 16 5 0x4614514214110))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 5 4 12 n29X:=hh3 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n29d4:=F Wd 461 (Y n29w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 5:=by
  have f4:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 3) rfl rfl
  have q4 : L n29T 4 n29d4:=(f4 n29d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact hh5 n29B q4 (by decide +kernel)
def n30T:=0x6f606f606f606f6
def n30R : List Nat:=[0,1,2,3]
def n30E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30z0 : List SliceD:=[(0x5555,3,[1,2,3],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xff,4,[0,1,2],true),(0xff00,4,[0,1,2],false)]
def n30Z : List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : hh0 n30R n30T n30Z :=
  (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6413) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x643) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n2B n2L (by decide +kernel)) (zNil)))))))
def n30C:=(BC (JC 64 13 0x2842a50a14642a91694585150a24541aa0418008))
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[],[0]],[1,2,4,5,6,7,9,10],[0,3,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 13 8 8 n30X:=hh3 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30w : Code:=K 21 0x1f24c4 512 455 [0x7779d6320f35fcd21cdb2fd3d]
def n30h : Code:=K 27 0x7e4c898 16 1024 [0xcba98765d03241]
def n30d3:=F Wd 461 (Y n30w 477 512 [0x31b9711f075])
def n30x3:=(B n30d3)
def n30d4:=F Wd 461 (Y n30w 477 512 [0xc4db835])
def n30x4:=(B n30d4)
def n30d5:=F Wd 461 ((U 512 56 [0xbf4f5fcd2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 6:=by
  have f3:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 2) rfl rfl
  have q3 : L n30T 3 n30d3:=(f3 n30d3 (U 16 128 [0x569]) (by decide +kernel))
  have e3 : 3 = n30d3.length:=by decide +kernel
  have f4:=S n30cfg (nx:=n30x3) q3 e3 rfl
  have q4 : L n30T 4 n30d4:=(f4 n30d4 (U 16 128 [0x228733efbade1101]) (by decide +kernel))
  have e4 : 2 = n30d4.length:=by decide +kernel
  have f5:=S n30cfg (nx:=n30x4) q4 e4 rfl
  have q5 : L n30T 5 n30d5:=(f5 n30d5 (Y n30h 13 32 [0xafd24b1c73d973c694ad641d294]) (by decide +kernel))
  exact hh5 n30B q5 (by decide +kernel)
def n31T:=0x12e012e012e012e
def n31R : List Nat:=[0,1,2,3]
def n31E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff,3,[0,1,2],false),(0x9999,4,[0,3,2],false),(0xa5a5,6,[0,1,3],false),(0xc3c3,4,[0,3,1],false)]
def n31Z : List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : hh0 n31R n31T n31Z :=
  (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0x4620) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4622) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n2B n2L (by decide +kernel)) (zNil))))))))
def n31C:=(IC 16 (BC (JC 64 16 0x22450b141051c942058d16a23a50712144869810c18200)) (BC (JC 64 5 0x118145050e941a68)))
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[[]],[1,2,3,5,8],[0,4,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 21 5 11 n31X:=hh3 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31w : Code:=K 73 0x1ed42ec8f1327e4c158 512 455 [0x126b612fbb9ee75fa7bcfa4bb1204fcd920539ac9dce5b1b88c2cea743916c9c24e86579afe691791dd1]
def n31h : Code:=K 43 0x77d261e11b0 32 819 [0x2883a725a8c74d1f1696a21b080]
def n31d2:=F Wd 461 ((U 512 56 [0x656e726]).take 3)
def n31x2:=(B n31d2)
def n31d3:=F Wd 461 (Y n31w 477 512 [0x14b53b3c3e9afa14efc14ef814c8fc496de13bff93bef925ef827f06533fdc9afd74d7cf6207b0f2e])
def n31x3:=(B n31d3)
def n31d4:=F Wd 461 (Y n31w 477 512 [0x16385c0c59cf66f2cf0f2ec1e5d030eec5984ec8994efc413b23f27643e49b22f27bd3a5d98277e1e4c0673b237277e1dac83bb30ae9df9e29d90e29df877642e,0x2cefa4818828bbe777d0c4cf7a7677ce97bf29])
def n31x4:=(B n31d4)
def n31d5:=F Wd 461 (Y n31w 477 512 [0x177e248181459cf7bcbbf213b2104ec8bc9d98276457])
def n31x5:=(B n31d5)
def n31d6:=F Wd 461 ((U 512 56 [0xbf4f5fcd2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 7:=by
  have f2:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 1) rfl rfl
  have q2 : L n31T 2 n31d2:=(f2 n31d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n31d2.length:=by decide +kernel
  have f3:=S n31cfg (nx:=n31x2) q2 e2 rfl
  have q3 : L n31T 3 n31d3:=(f3 n31d3 (U 32 102 [0x3545507]) (by decide +kernel))
  have e3 : 16 = n31d3.length:=by decide +kernel
  have f4:=S n31cfg (nx:=n31x3) q3 e3 rfl
  have q4 : L n31T 4 n31d4:=(f4 n31d4 (U 64 85 [0x231d890001789d0641da1dc09c1df88100278708200279b05e90c28332328302132058516175c00f6ce2cd34d35b56164330c60c06010c60c1cb040557001585,0x1059207]) (by decide +kernel))
  have e4 : 34 = n31d4.length:=by decide +kernel
  have f5:=S n31cfg (nx:=n31x4) q4 e4 rfl
  have q5 : L n31T 5 n31d5:=(f5 n31d5 (Y n31h 21 64 [0xf986c85f1f8f2ad8ed799b2f82be12a668b0d81818018d895d8b27bea5c6d13bedfec5ab77c69dccace059fffffe17f00000e18b6cd2a539e656dd8b7d438c9e,0x2bffecfebfffe0116d8b148ead7c4dc95e9d899777649c0eafeeaf2e3ab52a9269b9db7dfe2cc9627fb3f040ec9328d0ec7ed8c0999b976d715eeb5f175ad6bf,0x5b57aab7d59d1c95b09b]) (by decide +kernel))
  have e5 : 10 = n31d5.length:=by decide +kernel
  have f6:=S n31cfg (nx:=n31x5) q5 e5 rfl
  have q6 : L n31T 6 n31d6:=(f6 n31d6 (U 32 102 [0x2a4e92e1e0481d0700d80808003607b20]) (by decide +kernel))
  exact hh5 n31B q6 (by decide +kernel)
def n32T:=0x1ee01ee01ee01ee
def n32R : List Nat:=[0,1,2,3]
def n32E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n32B : Bp n32T n32R n32E:=by decide +kernel
def n32z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n32Z : List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : hh0 n32R n32T n32Z :=
  (show hh0 n32R n32T n32z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n32C:=(BC (JC 16 5 0x4714412312110))
def n32X:=cutIndex n32Z n32C
def n32t : Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 5 7 9 n32X:=hh3 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n32d4:=F Wd 461 (Y n32w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 5:=by
  have f4:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 3) rfl rfl
  have q4 : L n32T 4 n32d4:=(f4 n32d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact hh5 n32B q4 (by decide +kernel)
def n33T:=0x1acf1a001acf1a
def n33R : List Nat:=[0,1,2,3,4]
def n33E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,8,24)]
theorem n33B : Bp n33T n33R n33E:=by decide +kernel
def n33z0 : List SliceD:=[(0x55555555,5,[3,1,2,4],false),(0x33333333,6,[0,4,2,3],false),(0xf0f0f0f0,5,[1,3,0,4],false),(0xff,4,[0,1,2],false),(0xffff,7,[0,1,2,3],true),(0xffff0000,5,[0,1,2,3],false),(0x11111111,4,[2,4,3],false),(0x50505050,4,[1,4,3],false)]
def n33z1 : List SliceD:=[(0xcc33cc33,6,[0,2,1,4],false),(0x33330000,4,[0,2,3],false),(0x9999,6,[0,2,3],true)]
def n33Z : List SliceD:=(n33z0 ++ n33z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : hh0 n33R n33T n33Z :=
  (zAppend (show hh0 n33R n33T n33z0 from zCons (mkMap (m:=0x83740) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x48602) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x84136) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x642) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x8742) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x46200) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x46130) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n33R n33T n33z1 from zCons (mkMap (m:=0x86462) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x16402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6522) n4B n4L (by decide +kernel)) (zNil)))))
def n33C:=(BC (JC 128 15 0x8283521808e84431216142e24305040c00))
def n33X:=cutIndex n33Z n33C
def n33t : Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[],[1,3,4,8,9,10,11,14,15,17,19,20],[0,2,5,6,7,12,13,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 15 12 20 n33X:=hh3 n33B n33tp (hh1 _ _) (by decide +kernel)
def n33w : Code:=K 11 0x724 512 455 [0x2fd3d7f34bbb9f]
def n33d7:=F Wd 461 (Y n33w 477 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 8:=by
  have f7:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 6) rfl rfl
  have q7 : L n33T 7 n33d7:=(f7 n33d7 (U 16 128 [0x1e33d123212c215335b595a92295103018077060205040]) (by decide +kernel))
  exact hh5 n33B q7 (by decide +kernel)
def n34T:=0x205fa000205fa
def n34R : List Nat:=[0,1,2,3,4]
def n34E : List (Nat × Nat × Nat):=[(0,0,1),(1,17,19),(2,0,4),(3,0,8),(4,3,19)]
theorem n34B : Bp n34T n34R n34E:=by decide +kernel
def n34z0 : List SliceD:=[(0x11111111,4,[2,3,4],false),(0x33333333,7,[0,2,4,3],false),(0xcccccccc,5,[0,2,3,4],false),(0x3333,4,[0,2,3],false),(0xc0c0c0c,4,[0,3,4],false)]
def n34Z : List SliceD:=n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : hh0 n34R n34T n34Z :=
  (show hh0 n34R n34T n34z0 from zCons (mkMap (m:=0x64200) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x68402) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64012) n2B n2L (by decide +kernel)) (zNil))))))
def n34C:=(BC (JC 64 15 0x1ac96925149672594941258c9612488921248620010))
def n34X:=cutIndex n34Z n34C
def n34t : Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[],[1,3,4,5,6,7,8,10,17],[0,2,9,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 15 9 23 n34X:=hh3 n34B n34tp (hh1 _ _) (by decide +kernel)
def n34w : Code:=K 11 0x724 512 455 [0x2fd3d7f34bbb9f]
def n34d7:=F Wd 461 (Y n34w 477 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 8:=by
  have f7:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 6) rfl rfl
  have q7 : L n34T 7 n34d7:=(f7 n34d7 (U 16 128 [0x3ed332c2b2a240104104140104140131918171261551140041]) (by decide +kernel))
  exact hh5 n34B q7 (by decide +kernel)
def n35T:=0x3c5f3c003c5f3c
def n35R : List Nat:=[0,1,2,3,4]
def n35E : List (Nat × Nat × Nat):=[(0,12,13),(1,0,2),(2,0,4),(3,0,8),(4,8,24)]
theorem n35B : Bp n35T n35R n35E:=by decide +kernel
def n35z0 : List SliceD:=[(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,6,[1,4,2,3],false),(0x33333333,5,[0,3,4,2],false),(0xcccccccc,4,[4,3,0,2],false),(0x5050505,3,[1,3,4],false),(0xf0f0f0f0,4,[0,3,4,1],false),(0xffff,6,[1,0,2,3],true),(0x55550000,4,[1,2,3],false)]
def n35z1 : List SliceD:=[(0x11111111,3,[2,3,4],false),(0x22222222,4,[2,4,3],false),(0x44444444,3,[2,3,4],false),(0xa0a0a0a,3,[1,3,4],false),(0x50505050,3,[1,3,4],false),(0x5555,4,[1,2,3],true),(0xaaaa0000,4,[1,2,3],false),(0xcccc3333,7,[0,2,3,1],false)]
def n35z2 : List SliceD:=[(0x3333,4,[2,0,3],true),(0xf00ff00f,4,[0,2,4,1],false),(0xf0f0,3,[1,3,0],true),(0x44114411,3,[2,1,4],false),(0x88228822,4,[2,4,1],false),(0xcc33,4,[1,0,2],true),(0x50500505,4,[1,3,2],false)]
def n35Z : List SliceD:=(n35z0 ++ (n35z1 ++ n35z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : hh0 n35R n35T n35Z :=
  (zAppend (show hh0 n35R n35T n35z0 from zCons (mkMap (m:=0x86420) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x48621) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x65903) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x35816) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x65183) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x8725) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x16420) n2B n2L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n35R n35T n35z1 from zCons (mkMap (m:=0x64200) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x46201) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64310) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x64021) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x64130) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6430) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x16421) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86482) n19B n19L (by decide +kernel)) (zNil))))))))) (show hh0 n35R n35T n35z2 from zCons (mkMap (m:=0x6305) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x65593) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x4127) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x64240) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x46261) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x3635) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64620) n1B n1L (by decide +kernel)) (zNil))))))))))
def n35C:=(IC 32 (IC 16 (BC (JC 256 16 0x485008006810410170384611904018582028)) (BC (JC 256 16 0x69796131616b0a616a32414602416945413a21b169610a454102616832413961094171441180))) (IC 16 (BC (JC 256 16 0x6909450168318860a86a799846423a464202426945420242394271420178)) (BC (JC 256 8 0x306b09a06a31463946014539b0))))
def n35X:=cutIndex n35Z n35C
def n35t : Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[[]],[2,3,4,5,8,9,10,11,12,14,18,19,20,21],[0,1,6,7,13,15,16,17,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 56 14 18 n35X:=hh3 n35B n35tp (hh1 _ _) (by decide +kernel)
def n35w : Code:=K 65 0x1cf6497263c9866c4 512 455 [0x13dbf49c53dde96209625e7cb610722c1382bd1b659ec92e8599ba1cdcfb49fc210966f9d95]
def n35h : Code:=K 113 0x1ef92167249ed914cdc993c993898 64 682 [0x179c5514d04840230ac84d32b943e05277db5d2250f68818bcb1c2fbadaa89e692075b6585d6ce97ce287]
def n35d3:=F Wd 461 ((U 512 56 [0x9ecb9a412]).take 4)
def n35x3:=(B n35d3)
def n35d4:=F Wd 461 (Y n35w 477 512 [0x73e650e7d12890096e7d5fd35b3f140756c7c5bb1fd55e8dd14])
def n35x4:=(B n35d4)
def n35d5:=F Wd 461 (Y n35w 477 512 [0x73fa630eb273b3eb88fdae7d9710e07d628e07d5a39fc5ba381f468e23f5cffaa33ead8cfa374107d22883f524e830afcf25ff7143f894c3f8ad87f11b0fad14,0x1c4075cdcf8c0ff2c607fd8])
def n35x5:=(B n35d5)
def n35d6:=F Wd 461 (Y n35w 477 512 [0xe07e3102e064e7e7d73fee21cfe2a51cfe25239fc568e7f11a39f5a0bf894])
def n35x6:=(B n35d6)
def n35d7:=F Wd 461 (Y n35w 477 512 [0x1cfe2])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 8:=by
  have f3:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 2) rfl rfl
  have q3 : L n35T 3 n35d3:=(f3 n35d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n35d3.length:=by decide +kernel
  have f4:=S n35cfg (nx:=n35x3) q3 e3 rfl
  have q4 : L n35T 4 n35d4:=(f4 n35d4 (U 64 85 [0xe19638e159dc]) (by decide +kernel))
  have e4 : 10 = n35d4.length:=by decide +kernel
  have f5:=S n35cfg (nx:=n35x4) q4 e4 rfl
  have q5 : L n35T 5 n35d5:=(f5 n35d5 (Y n35h 56 128 [0x2e0b881e673aaad5f17cb61ad6c529d97e57b2f65ec6202b0d6b59f9d0695495a077745e1d07254f8e83b2a7a469c1421af382e49d99d9d94a51df3cf3fbab3,0x6c33f2be70984f8c48f7d34fedffabe5de015f1e9f1ee7a5d9763c7a9fbc27a9ff1c33db8bbb3a282717746f81fd37ba886b62f98338f62724e3c1273a01]) (by decide +kernel))
  have e5 : 27 = n35d5.length:=by decide +kernel
  have f6:=S n35cfg (nx:=n35x5) q5 e5 rfl
  have q6 : L n35T 6 n35d6:=(f6 n35d6 (Y n35h 56 128 [0x4183cf3070cc2314c439b19e6ccf31c7398cf31c7398ce887443ee4443a1d0e7439dd1725f978609c15402f8a9d953d2ad0000d0000500ac800000a00280000,0x1f51651b34dfb6fdfae8fb8eeee199061f95d0eefd7ebfbbb43dd9c6dd8fbbd2776e48bbd0b8eefe118c7d34ffffa5ff97bfc0ffbbff3dbe3fff5ffe0dc1cf337,0x7d7d639b30db4b6db773d366ae5a2fddbc292bf966fde3eeffe219e6a79e89fbfe9a7fffaffff1ff046e12b6e4d364d9ea29efdbbbadfb95d9374b76df4d3fff,0x72dd7c5f765baf8beecb1ebbcbd6fcfaffd777772cddba78a69187ed5a7762fca50eef2570e816e5eaf89bd3ddbf52a5b512a5a95326d5cb45f9b26ccb71e9f5,0x6c136a0430d00dadf7191106b586926da06418c6919e6dbb2ded96f96ee]) (by decide +kernel))
  have e6 : 11 = n35d6.length:=by decide +kernel
  have f7:=S n35cfg (nx:=n35x6) q6 e6 rfl
  have q7 : L n35T 7 n35d7:=(f7 n35d7 (U 128 73 [0x5b80e1db8b161c38b76ea0be162838a7ae45428029e0a7e2838c0e343871a20388181c6880e20607141c40a]) (by decide +kernel))
  exact hh5 n35B q7 (by decide +kernel)
def n36T:=0x1ea01ea01ea01ea
def n36R : List Nat:=[0,1,2,3]
def n36E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n36B : Bp n36T n36R n36E:=by decide +kernel
def n36z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n36Z : List SliceD:=n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : hh0 n36R n36T n36Z :=
  (show hh0 n36R n36T n36z0 from zCons (mkMap (m:=0x6420) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n0B n0L (by decide +kernel)) (zNil))))))
def n36C:=(BC (JC 64 13 0x11c1819d04241051c94745109614429821050008))
def n36X:=cutIndex n36Z n36C
def n36t : Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[[],[1]],[1,3,5,6,7,8],[0,2,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 13 6 10 n36X:=hh3 n36B n36tp (hh1 _ _) (by decide +kernel)
def n36w : Code:=K 45 0x1ec627c99388 512 455 [0x34897dde866f2bcd9ebfba39eb8592b10b7e1386a29e7f3ad97e]
def n36h : Code:=K 27 0x77452a4 16 1024 [0x27b5c964183a0d]
def n36d3:=F Wd 461 (Y n36w 477 512 [0x159b48ba9])
def n36x3:=(B n36d3)
def n36d4:=F Wd 461 (Y n36w 477 512 [0x3b04a783875515632d966f35fc1ca7c63d87f7329fe8ca7da])
def n36x4:=(B n36d4)
def n36d5:=F Wd 461 (Y n36w 477 512 [0xac382a7cca7f7])
def n36x5:=(B n36d5)
def n36d6:=F Wd 461 ((U 512 56 [0xbf4f5fcd2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 7:=by
  have f3:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 2) rfl rfl
  have q3 : L n36T 3 n36d3:=(f3 n36d3 (U 8 170 [0x3d]) (by decide +kernel))
  have e3 : 2 = n36d3.length:=by decide +kernel
  have f4:=S n36cfg (nx:=n36x3) q3 e3 rfl
  have q4 : L n36T 4 n36d4:=(f4 n36d4 (U 32 102 [0x20e01182d420f03214a52008]) (by decide +kernel))
  have e4 : 11 = n36d4.length:=by decide +kernel
  have f5:=S n36cfg (nx:=n36x4) q4 e4 rfl
  have q5 : L n36T 5 n36d5:=(f5 n36d5 (Y n36h 13 64 [0x69112103ac778ed13455444c39d9ce99c1a2c2a75caa23deaa21c6f8d1fcf3ccf5ad7ff3c8e142ab5db]) (by decide +kernel))
  have e5 : 3 = n36d5.length:=by decide +kernel
  have f6:=S n36cfg (nx:=n36x5) q5 e5 rfl
  have q6 : L n36T 6 n36d6:=(f6 n36d6 (Y n36h 13 32 [0x5a791e04f2f38adb6fb6fb5b6]) (by decide +kernel))
  exact hh5 n36B q6 (by decide +kernel)
def n37T:=0x35cf000035cf0
def n37R : List Nat:=[0,1,2,3,4]
def n37E : List (Nat × Nat × Nat):=[(0,12,13),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
theorem n37B : Bp n37T n37R n37E:=by decide +kernel
def n37z0 : List SliceD:=[(0x55555555,7,[2,1,3,4],false),(0xaaaaaaaa,8,[1,2,3,4],false),(0x33333333,6,[2,0,4,3],false),(0x5050505,5,[1,3,4],false),(0xa0a0a0a,5,[1,3,4],false),(0xcc33cc33,7,[0,1,2,4],false)]
def n37Z : List SliceD:=n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : hh0 n37R n37T n37Z :=
  (show hh0 n37R n37T n37z0 from zCons (mkMap (m:=0x86240) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x68204) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x64021) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x84642) n19B n19L (by decide +kernel)) (zNil)))))))
def n37C:=(IC 16 (BC (JC 64 16 0x68259c965251c945258c961268412488940849200818)) (BC (JC 16 3 0x6b96a9699)))
def n37X:=cutIndex n37Z n37C
def n37t : Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[],[4,5,6,7,10,11,12,14,16,17],[0,1,2,3,8,9,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 19 10 22 n37X:=hh3 n37B n37tp (hh1 _ _) (by decide +kernel)
def n37w : Code:=K 11 0x724 512 455 [0x2fd3d7f34bbb9f]
def n37h : Code:=K 39 0x6f0c6a7264 32 819 [0x1cc82926308a5183dcd62d49]
def n37d8:=F Wd 461 (Y n37w 477 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 9:=by
  have f8:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 7) rfl rfl
  have q8 : L n37T 8 n37d8:=(f8 n37d8 (Y n37h 19 32 [0x190b8ca64f1a382815adf5775739f563b1deac7faf7b]) (by decide +kernel))
  exact hh5 n37B q8 (by decide +kernel)
def n38T:=0x19a019a019a019a
def n38R : List Nat:=[0,1,2,3]
def n38E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
theorem n38B : Bp n38T n38R n38E:=by decide +kernel
def n38z0 : List SliceD:=[(0x5555,4,[2,3,1],false),(0x3333,6,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[1,2,0],true),(0x9999,4,[0,2,3],false),(0xa5a5,5,[0,1,3],false),(0xcc33,4,[0,2,1],false)]
def n38Z : List SliceD:=n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok : hh0 n38R n38T n38Z :=
  (show hh0 n38R n38T n38z0 from zCons (mkMap (m:=0x4260) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6143) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x526) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n2B n2L (by decide +kernel)) (zNil)))))))))
def n38C:=(IC 32 (IC 16 (BC (JC 64 16 0x42648504a41212884969202905920250492388106004205041)) (BC (JC 64 16 0x46e50488a46651594504851a10519a23851812241288896b21288518a4621288508a))) (IC 16 (BC (JC 64 16 0x6244298510a44250c942250f16640299500a21850094745148ca234529a48ca2325a488a)) (BC (JC 32 8 0x474b0a3a9192c28ca6145531a2a9152471))))
def n38X:=cutIndex n38Z n38C
def n38t : Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[[]],[1,3,4,7,8],[0,2,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 56 5 11 n38X:=hh3 n38B n38tp (hh1 _ _) (by decide +kernel)
def n38w : Code:=K 123 0x75b93279327262f93263a29bc915964 512 455 [0x2fcfeb1dcab34d93c55dce35f2ed648b439b8c45d2692c8e3f19880359d9ed520aab3b170b2391474737069608bbbcf3ae36e9cd6ea45041de859f26d2e74811c25e965b1f85]
def n38h : Code:=K 113 0x1df1c53387a87261b67932724bc24 64 682 [0x33063d0d2d52a82b5df6b7b89033c1c2368994cb0710841e5b2fa689e48db61244e35e74a595cb59a1178]
def n38d3:=F Wd 461 (Y n38w 477 512 [0x4a92f3bf1873bc8547bdb9d9dc0c59c549b1d64383])
def n38x3:=(B n38d3)
def n38d4:=F Wd 461 (Y n38w 477 512 [0xc1b710dcab2c78bd8738bd47d49c8f65cc796a1de93347bd90c8f7b21d9deaf708b3bdc230f72ac21e2b722dc406717cee0de932c77b7ea3db751ec863e7701a,0x25e938bd4ec17cf8de2f6fd6fd32ac7028f03708f70c9c207a4c7a4bcc141a881fe37372acf1e2f6dd6])
def n38x4:=(B n38d4)
def n38d5:=F Wd 461 (Y n38w 477 512 [0x97ceaff3512f78dc7b7138f6fd4dedc75be76e21bdc31e53ea2f6e47b710b5bd90e2f6e08f7b743c5edccef6e0cef9d45edc837cedc29f6e47b720358bdb883,0x4be68ff9b7b9563dc23d263b4d103c0525a6034c1d201ea])
def n38x5:=(B n38d5)
def n38d6:=F Wd 461 (Y n38w 477 512 [0x153a4bd5f3a8fa53b9bdb813dedc71ef6e21bdb96b7b7387bdb933bdb906f6e1a])
def n38x6:=(B n38d6)
def n38d7:=F Wd 461 ((U 512 56 [0xbf4f5fcd2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 8:=by
  have f3:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 2) rfl rfl
  have q3 : L n38T 3 n38d3:=(f3 n38d3 (U 32 102 [0xbdbf8]) (by decide +kernel))
  have e3 : 7 = n38d3.length:=by decide +kernel
  have f4:=S n38cfg (nx:=n38x3) q3 e3 rfl
  have q4 : L n38T 4 n38d4:=(f4 n38d4 (U 64 85 [0xa08269d73a0409fa05c6d7683f8264212af44702c05184703f4394ae170e5ce50fb5e50c3f257d609e5e5943cbb0e57d705704103ae800c211de5a0d73e50cf,0x20b9f95]) (by decide +kernel))
  have e4 : 36 = n38d4.length:=by decide +kernel
  have f5:=S n38cfg (nx:=n38x4) q4 e4 rfl
  have q5 : L n38T 5 n38d5:=(f5 n38d5 (Y n38h 56 128 [0x2c64adb0e27f232323ef83f1ff5fa23237b767ce2bb80f47dffd98a73be7a1dd6c0771c076bdbedf6ddf6ddc976bb56391add05de7bbc8e02ec6f9ec6f7a22c0,0xbb6db672b655fa38fa57ebf4d94affefbe94449de4d1f7dffeafab72250571c7fff57a81abfff07e40882488a237e5a4bbcef4926cefca779555555652854ad0,0xabd7e8e70ba317ac2e4936d296162c58bd407b2193f1fcb9fda3e3e3d49ff1f1ff9b6fee5d46db6de9d8b036d98bba1387eecbfba6262a3fdf09bfdbca491555,0xffe492cafffeac55555cfc7a02584e70cf7e94139c192fdf6d86f787ac3c3d86aaab276ef76637b63d31b1e63ef668a21dbb5ffffc36f61bd06faaaafdf3f13e,0x32924b692d2d2d2482c58b17b485cb337b919ed19e67b2db3d249304015c4f199b3d248f6f724310841158551502b155557ffe3078298a426ffffab6c2aaaaaf,0x2b2969294a4a52b224f44968a91152]) (by decide +kernel))
  have e5 : 33 = n38d5.length:=by decide +kernel
  have f6:=S n38cfg (nx:=n38x5) q5 e5 rfl
  have q6 : L n38T 6 n38d6:=(f6 n38d6 (Y n38h 56 128 [0x559c15ebad2ad4136aaacfffda224536e8be8e43c136ef47c8912245ffdb6b6c8b6ceda48ce8e43a135cd7af5cd7af5ebd7ae2aaaaec2abad535caf574aeb555,0x768a3e0408102db82fa186207afea0904cdb4f1b6575b605b6ffcffffe4912ffffc927ffa5a5a5a5effffaffa5ffdffca1dffff3737373737fffd57e17aaaaac,0xc28509562aaaac58c32ad31d575a55aa212aabf7de7e7e7e7b7f3f95557aaac5680572e95f355592492454a952a54aa2c8b0c31c2a954aba79e69a922a922727,0xff3f7a3ffd5fbfbfbfbfbffffaff7fffe38761b02687effaf5fb7edff69ffff6d249b75bfb6d6d6ac32deda4937fb68033ab8d30672dadadadc924921490a142,0xcfe10e0ffffebebc060e03ffff2077fef8e8511228fffe0c18306af823381e90d2c47828889a7a4d34f49c4d389a69a69a7249162c40fc3604d0a69a9a6fef87,0x7effffff]) (by decide +kernel))
  have e6 : 12 = n38d6.length:=by decide +kernel
  have f7:=S n38cfg (nx:=n38x6) q6 e6 rfl
  have q7 : L n38T 7 n38d7:=(f7 n38d7 (U 128 73 [0x1db987003870e1c3870e1c3877ae213f78ea0be0e1c387]) (by decide +kernel))
  exact hh5 n38B q7 (by decide +kernel)
def n39T:=0x354fc000354fc
def n39R : List Nat:=[0,1,2,3,4]
def n39E : List (Nat × Nat × Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,3,11),(4,0,16)]
theorem n39B : Bp n39T n39R n39E:=by decide +kernel
def n39z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,4,3],false),(0x550055,4,[1,2,4],false),(0x99999999,7,[2,0,3,4],false),(0x22222222,4,[2,4,3],false),(0xa0a0a0a,4,[1,4,3],false)]
def n39Z : List SliceD:=n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : hh0 n39R n39T n39Z :=
  (show hh0 n39R n39T n39z0 from zCons (mkMap (m:=0x86420) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x68421) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x60420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86244) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x46201) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x46021) n2B n2L (by decide +kernel)) (zNil)))))))
def n39C:=(BC (JC 64 6 0x40859a20200))
def n39X:=cutIndex n39Z n39C
def n39t : Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[],[2,3,4,5,6,7,10,12,14,16,17],[0,1,8,9,11,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 6 11 21 n39X:=hh3 n39B n39tp (hh1 _ _) (by decide +kernel)
def n39w : Code:=K 11 0x724 512 455 [0x2fd3d7f34bbb9f]
def n39h : Code:=K 13 0x1dc0 8 1365 [0xf4350]
def n39d6:=F Wd 461 (Y n39w 477 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 7:=by
  have f6:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 5) rfl rfl
  have q6 : L n39T 6 n39d6:=(f6 n39d6 (Y n39h 6 8 [0x9999ffffffaaaaaab7d50b16000]) (by decide +kernel))
  exact hh5 n39B q6 (by decide +kernel)
def n40T:=0x188018801880188
def n40R : List Nat:=[0,1,2,3]
def n40E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n40B : Bp n40T n40R n40E:=by decide +kernel
def n40z0 : List SliceD:=[(0xf0f,5,[0,1,3],false),(0x9999,4,[0,2,3],false)]
def n40Z : List SliceD:=n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : hh0 n40R n40T n40Z :=
  (show hh0 n40R n40T n40z0 from zCons (mkMap (m:=0x6042) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n0B n0L (by decide +kernel)) (zNil)))
def n40C:=(BC (JC 16 12 0x47146145144143142141140182112010))
def n40X:=cutIndex n40Z n40C
def n40t : Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 12 3 13 n40X:=hh3 n40B n40tp (hh1 _ _) (by decide +kernel)
def n40w : Code:=K 9 0x1c4 512 455 [0xfe69776fd3d]
def n40d5:=F Wd 461 (Y n40w 477 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 6:=by
  have f5:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 4) rfl rfl
  have q5 : L n40T 5 n40d5:=(f5 n40d5 (U 16 128 [0xba9800000076540000003321]) (by decide +kernel))
  exact hh5 n40B q5 (by decide +kernel)
def n41T:=0x358035803580358
def n41R : List Nat:=[0,1,2,3]
def n41E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n41B : Bp n41T n41R n41E:=by decide +kernel
def n41z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,3,2],false),(0x3333,4,[3,0,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false),(0xff,4,[2,1,0],false),(0x9999,6,[0,2,3],false)]
def n41Z : List SliceD:=n41z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : hh0 n41R n41T n41Z :=
  (show hh0 n41R n41T n41z0 from zCons (mkMap (m:=0x6240) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4621) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2065) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x256) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n4B n4L (by decide +kernel)) (zNil))))))))
def n41C:=(IC 16 (BC (JC 64 16 0x23050996144c90514a4145688692185059210604180108941248)) (BC (JC 64 7 0x1149a08d146651504a45648e1)))
def n41X:=cutIndex n41Z n41C
def n41t : Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[[],[0,2]],[3,4,6,8,9],[0,1,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 23 5 11 n41X:=hh3 n41B n41tp (hh1 _ _) (by decide +kernel)
def n41w : Code:=K 25 0x1e8ca68 512 455 [0x19b0ef767bcd7f34acc41b673b277e]
def n41d2:=F Wd 461 ((U 512 56 [0x33766]).take 2)
def n41x2:=(B n41d2)
def n41d3:=F Wd 461 ((U 512 56 [0x66f276c]).take 3)
def n41x3:=(B n41d3)
def n41d4:=F Wd 461 (Y n41w 477 512 [0x1233df34e99d0c37])
def n41x4:=(B n41d4)
def n41d5:=F Wd 461 (Y n41w 477 512 [0x99d78d6746b7])
def n41x5:=(B n41d5)
def n41d6:=F Wd 461 ((U 512 56 [0xbf4f5fcd2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 7:=by
  have f2:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 1) rfl rfl
  have q2 : L n41T 2 n41d2:=(f2 n41d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n41d2.length:=by decide +kernel
  have f3:=S n41cfg (nx:=n41x2) q2 e2 rfl
  have q3 : L n41T 3 n41d3:=(f3 n41d3 (U 32 102 [0xc65d8b]) (by decide +kernel))
  have e3 : 1 = n41d3.length:=by decide +kernel
  have f4:=S n41cfg (nx:=n41x3) q3 e3 rfl
  have q4 : L n41T 4 n41d4:=(f4 n41d4 (U 32 102 [0x5c10b4284a6ea4a0469c6318c95754a31829cf085cea51ce109ef]) (by decide +kernel))
  have e4 : 4 = n41d4.length:=by decide +kernel
  have f5:=S n41cfg (nx:=n41x4) q4 e4 rfl
  have q5 : L n41T 5 n41d5:=(f5 n41d5 (U 32 102 [0x21084318d93188520707d04e409024204e1398d5354c6310a42c4d93440300ed5ed6d58560ea3a8ebd30ea000018c631b9c3]) (by decide +kernel))
  have e5 : 3 = n41d5.length:=by decide +kernel
  have f6:=S n41cfg (nx:=n41x5) q5 e5 rfl
  have q6 : L n41T 6 n41d6:=(f6 n41d6 (U 32 102 [0xa9b0621485268b9214171f00300c0301003]) (by decide +kernel))
  exact hh5 n41B q6 (by decide +kernel)
def n42T:=0x1a6612001a6612
def n42R : List Nat:=[0,1,2,3,4]
def n42E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,2,10),(4,3,19)]
theorem n42B : Bp n42T n42R n42E:=by decide +kernel
def n42z0 : List SliceD:=[(0x55555555,5,[1,3,2,4],false),(0xaaaaaaaa,5,[3,4,2,1],false),(0x33333333,6,[2,4,0,3],false),(0xcccccccc,6,[0,3,2,4],false),(0xf0f0f0f,7,[3,1,4,0],false),(0xff00ff,6,[0,4,2,1],false),(0xf000f00,4,[0,1,4],false),(0xffff,7,[2,0,3,1],false)]
def n42z1 : List SliceD:=[(0xffff0000,5,[0,1,2,3],false),(0x99999999,5,[2,4,0,3],false),(0x22222222,3,[2,3,4],false),(0xa0a0a0a,3,[1,4,3],false),(0x50505050,4,[1,4,3],false),(0xaa55aa55,4,[2,0,4,1],false),(0xaaaa5555,7,[1,2,3,0],false),(0x5555,4,[3,2,1],false)]
def n42z2 : List SliceD:=[(0xc0c0c0c,5,[0,4,3],false),(0x30303030,4,[0,4,3],false),(0xcc33cc33,6,[2,4,0,1],false),(0xcccc3333,7,[2,3,1,0],false),(0x3333,4,[2,3,0],true),(0x33330000,4,[0,2,3],false),(0xf00ff00f,7,[2,1,4,0],false),(0xf000f000,4,[0,1,4],false)]
def n42z3 : List SliceD:=[(0xf0f,4,[0,3,1],false),(0xf0f0,6,[0,1,3],false),(0xff0000ff,5,[0,2,1,3],false),(0xff,4,[0,2,1],false),(0xff0000,4,[0,1,2],false),(0x990099,4,[2,4,0],false),(0x99990000,4,[0,2,3],false),(0x22112211,3,[2,0,4],false)]
def n42z4 : List SliceD:=[(0x22221111,4,[0,2,3],false),(0x88884444,4,[3,2,0],false),(0xa0a0505,4,[0,1,3],false),(0xa0a05050,4,[1,3,0],false),(0xcc330000,4,[0,2,1],false),(0x88882222,3,[2,3,1],true),(0xc0c03030,4,[0,3,1],false),(0xc00cc00c,5,[0,4,2],false)]
def n42z5 : List SliceD:=[(0x33000033,4,[0,2,3],false)]
def n42Z : List SliceD:=((n42z0 ++ (n42z1 ++ n42z2)) ++ (n42z3 ++ (n42z4 ++ n42z5)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : hh0 n42R n42T n42Z :=
  (zAppend (zAppend (show hh0 n42R n42T n42z0 from zCons (mkMap (m:=0x84730) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x53681) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x48307) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x84613) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x63059) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x50682) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x61042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x7284) n22B n22L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n42R n42T n42z1 from zCons (mkMap (m:=0x18642) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x58266) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x64301) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x46031) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x46130) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64284) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x86438) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x2570) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n42R n42T n42z2 from zCons (mkMap (m:=0x46012) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x46103) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x48286) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x64369) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x4306) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x16402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x63359) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x61142) n2B n2L (by decide +kernel)) (zNil))))))))))) (zAppend (show hh0 n42R n42T n42z3 from zCons (mkMap (m:=0x5062) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x7142) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x88462) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x462) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x10642) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x50266) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x16422) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x64204) n3B n3L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n42R n42T n42z4 from zCons (mkMap (m:=0x26402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x62416) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x26052) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64136) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x16462) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x74271) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x64163) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x46612) n11B n11L (by decide +kernel)) (zNil))))))))) (show hh0 n42R n42T n42z5 from zCons (mkMap (m:=0x66402) n2B n2L (by decide +kernel)) (zNil)))))
def n42C:=(IC 64 (IC 32 (IC 16 (BC (JC 256 16 0xe02818108020d8a8b80840300050584501)) (BC (JC 256 16 0xf8418146a92379f0e84845a945211a60c82219786601382119))) (IC 16 (BC (JC 512 16 0x651ca120488c2c4416200c82708081200cb10451c328e01213ca211432c029)) (BC (JC 512 16 0x89674d33064859316ca3a4518a32e51862c02240c6085c3302120b08a5a48904a0)))) (IC 32 (IC 16 (BC (JC 512 16 0x2264b3a0a091cc3404740b590b299c328a81650ca0b6505947482394104b49048c82c819)) (BC (JC 256 16 0x6141413141b9453968b022a182471a21a180451a23c923e160218d2342650942d9))) (IC 16 (BC (JC 512 16 0x38212a5a882843945421d20b26511e421a8c210d320063d1475084218a12e5883282a9)) (IC 16 (BC (JC 512 16 0x600cb000515924489882335889a1006b1090a058432ca41691cb4885884286c9)) (BC (JC 256 16 0x422142462247898d423a45d94147ca8e471a462169d12081631966419045231a45b92319))))))
def n42X:=cutIndex n42Z n42C
def n42t : Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[[]],[1,4,9,10,13,14,17,19,20],[0,2,3,5,6,7,8,11,12,15,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 144 9 23 n42X:=hh3 n42B n42tp (hh1 _ _) (by decide +kernel)
def n42w : Code:=K 129 0x1f68d964ae4c8b793272646f91c3a64c4 512 455 [0x1ce936db2bcfc9aa4bc09a1bfdbcdae90958e993e97c3c1c0982f3f7eeee431d8ac03559ac8613012e7e1086c2a1406735fdd3df238e99b135ff73d10eb7194be480900e7b097427ad2]
def n42h : Code:=K 289 0x1efc592c55360ed9e4c9c98f9250db0d6c8fc99306ad7644d1d9fc993927264f263278550 256 512 [0x38b843330736f504d002d26630e124219101d2c1a39160401210a148d8885817567664c45403c28271e6458544b486e1c5f894443080d24745b2b0b130c388f7f77723b717062615d56533e601f5e180702060f6d253a8c8a87826c3d2f515c1b15902211807d7c7b7a79766b69654a1786837e786857524f4e473f32312e2a296a5a55493736345941354623208e0905]
def n42d4:=F Wd 461 ((U 512 56 [0x19fbf3f9801b]).take 5)
def n42x4:=(B n42d4)
def n42d5:=F Wd 461 (Y n42w 477 512 [0xbba171f770e4f50bb852790bb87520e2ee1d589])
def n42x5:=(B n42d5)
def n42d6:=F Wd 461 (Y n42w 477 512 [0x5aa15816f622f87dfd5981d7ecc15ff708f091b3081c4d330fd98192216ae1fb30e4091b3001c6cc253f76052fbb0497ecde114b8bdecc75f766125fb3789712,0x4290bb85245d9850e3e9b303a17660438bb33255c5dc3a85b563ddd647bbb523eee065f77014fdef70d78e2ecc3071770c51f90b542b8be3ecc0b8fd9870e891,0x553b4d9f6d3a4f794c94f7c964a791cd87b6ab379eec91e4f7647727bb2219df773b73f54ec3db575901766fca917660a7c8bb029322e60c38b6ae])
def n42x6:=(B n42d6)
def n42d7_0:=F Wd 461 (Y n42w 477 512 [0x1c1122e77f5bcf661091766fc3eecc15d10b9ecc0122cbec3dd9bcf7bd987ddc23fdd9872fd98229717bd9becbe77bd813b37e1f7708ff766e5fb3045fb309712,0x7016e45ea7af653dee1f770d7fbb8628e2ecc248553b0f6d5c3eee11c9235eecdf6d509ee52afa7604ecde13b2019c7bb33eb23ee6175f76618beee11f90b9ec,0x8bb379edaa13decc35c5d983245d9825722ecc1485d986bdd0aa761edab87dd98696217bd981d0bb3030645b5427a73bdecc3eecc2ebeec1895c5d980bb22ec,0x2ecc1599])
def n42d7_1:=F Wd 461 (Y n42w 477 512 [0x94cd2536ab0f6d509e9d9bcf7647b3bef7b33ef3f7667667eecd65f7666ce7eecda902ecc1522ecc197917660642ecc2522ecc1879176602917bc09d9bf0d2,0x35ef7b30b68bc26d6f4fdfe67dc667d9e67d8667d7e67d5e67d4667d3e67d0e67d065955ecbca55f4f72b7f494dd253b494f0f9])
def n42d7:=(n42d7_0 ++ n42d7_1)
def n42x7:=(I 64 (B n42d7_0) (B n42d7_1))
def n42d8:=F Wd 461 (Y n42w 477 512 [0x2daa7bd4eaa7af6532f29ef61eecdfbeeccf7c817661a42ecc35c5d985d0bb30c42ecc0e5917660ae2ee11c5d981245d987217660885d984b8bb3012])
def n42x8:=(B n42d8)
def n42d9:=F Wd 461 (Y n42w 477 512 [0xbb30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 10:=by
  have f4:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 3) rfl rfl
  have q4 : L n42T 4 n42d4:=(f4 n42d4 (U 2 512 []) (by decide +kernel))
  have e4 : 1 = n42d4.length:=by decide +kernel
  have f5:=S n42cfg (nx:=n42x4) q4 e4 rfl
  have q5 : L n42T 5 n42d5:=(f5 n42d5 (U 256 64 [0x6d8b228b891d6d8b1d8990018b6d6d8a1d89908b6d391d]) (by decide +kernel))
  have e5 : 5 = n42d5.length:=by decide +kernel
  have f6:=S n42cfg (nx:=n42x5) q5 e5 rfl
  have q6 : L n42T 6 n42d6:=(f6 n42d6 (Y n42h 144 256 [0x1c6190c27272727546316bddeef7f4c1c2f77bbdca4a5eef77bbdc70bde5e5deef705bb4770990ca41ee98dfddfe199bc336cdca714edb6db68614b8cc538a76,0x7612cdd659baa149494a149494e54a4a4a40ecc0521e6bcd79af37658726db13e449f6db616db6d89c9c92727272786516ec84e4e4fb1393ec239861393f2227,0x7371b9b8dcdc6ed1a86517cde2f28bca2e862e862f9bc5c6c5e59bd6c53453b74a737ee29ce2929d394948914a4bb2be67572eee5dab56eeeedb000740ee030,0x1597025c0000000004b812edb6db99136db6db6db6aaaac00000000000241de3bcbacbcbcbcbb9705565e5e5e5e5e4b40025e5c13452da876a1da876a11b9b8d,0x76db4be79eeedb6dab313611981df6db4be97d2fbbb6d2fb4bb6df5bec9f6333b9db6fafbdef7b2789bc59f167c49dee2ebc4df5b6db6db6db72ee5dcbb97597,0x41686db6dc9b6d8d6358d6358d0ee350b8bb8bb8bb8ba18ba18ba45c6c5dbeb7d79eee7b4be97dddddb612e0740ee034bed2e9b2d662ed854b70c9b29b06f3ee,0xc5d0c5e517945c16db055b5055555416c10410415555040003000000025246d1820b555594800016805a0094a5246d1820b5555caa915024b65c0ecc2900168,0x7ba5e9cfa7ba74e96edde97a7afb9ccdea9e522727d394e9ca561da0cf03c56dd041eeffdfb7e9ef5c9708b5b6db6db6db6dc9b6da1dbb50c9c5db8bb8bb8ba1,0x7ba7bd6fbd44ef74f73e2ef7bd833b9fbdef46f7bdef7bd919ba71477d39f4e9d3dd38b4a697a533e9d3dd3a74e933656e3e99ccd3d9ccec77d3a5e7d29a7169,0x194e48f1bc589bcf8b1676db4d38b4bd2f4e7d3699a5bc4f136db7a5b6f4b7a5b190c86771753adf7ba7bdd3dcfd831bef7bdcfdef7a37bdef7bdef7bda2c5d,0x76db6da3bc77d867b6dbf7962c52fde4dcf8a4dc59ff7967949b9ff7962c5b22fdff794bf74df3c9a4c9b9c9fdf149b8bf7fddc9ecc59f2326c9ae5b9e4f921c,0xf54fdf9bf37e6f73b19dcfd53bebd9dcfdf9bdef7bd22d1f1c2ddbfd004aadba083ddffbf6f6f296e7dc0b767b652dc9a4b73cf776db653a9f6c37efc981dd,0x1076fdfbbbbb6c8a9c553d5482a9ca958553ea9ca953bef5e6ed63768d48bc5c6ce16346b6346db8d636dc6a0d1a358ccf9d4f9f3e7cff373fcdcfdcfd633b25c,0x11ac68d42346ac1906418028831b7bbdffd7f6538fb6d864dfbf03bbb6db6c42552110babd1d4fd1c7eefdfbfeb7eeeee85f42fa17d0be85f776d81e83d4d8eee,0xbd8f66c42b8570a11a8468e3471a38d1d708d1d08d1c68fb4321984b84a2385842384b84a238465b858585deec860c898d8bc5d06b1ac6b1b6e36dc6a11b063,0x3d041efa63dd5eebfbf2d16efdea71d004daa9f54e08208fdd4cd4cfdfb6dfbffd0b474c37efddc0edb6db6db62cc42854e87621498850ae142b850ec428760d,0x7df83d07b294b52ba955cb9b3177ef1b8de577c30b0b0b0daab4a5fb0076eca5b65db6d89c9f4a9bb6db6d1df6d698133c8d3384b56e6adcdae660a2a870a564,0x2a4e22a22a22b999999858591111111111111c2c2c2c26db6db6dbb76da142850b6db6db63dba1b776eedddbbb7436e5ccb75e6650d9e1596]) (by decide +kernel))
  have e6 : 55 = n42d6.length:=by decide +kernel
  have f7:=S n42cfg (nx:=n42x6) q6 e6 rfl
  have q7 : L n42T 7 n42d7:=(A (f7 n42d7_0 (Y n42h 144 256 [0x1025c112ea25c097412e0097a2e0025f3794a59bc9574976f3172aed2299629c538a57690e6d2180c060328c30d436902900a4148291814a81aee0a460539006,0x366de11ba7ffffffcbffffffffff1ff4fffffffffffffffffff59fffe929483ba2aaaaaaaa4a5e52970ef2e1de5d65d65f10000005000025c0a025c012ec097,0x8e38f9f221333e9c8c91d32962ae9247a6bf8e524d29be7a2d3459e5a5134bc8cb4c9193d237969f4f8a5e1d3e9c6e3790dc71b8decd969f4f8d9a8371bd9a37,0x1aa91e52578ca1e438f7cf7dff5b7fd7d57d7ffece99f83cfef8fdbbd7efff5fdffe92c58a499e58b12459d33cb3a1f31258934a4b4ca5a73e9099a648a629624,0x1faf1b8dd571387857dfb6bebf5d15b6aad416aaaa8b4050c52a58fff8caa1e43ec786a96b55377d7d7ffffd7d7d7d7ec95e9effbe0f7782fbfd710983d014315,0x11bc86f21b8df6195369b42d864b955b0a0dc6fb08df61bc237aaa6a222278dd3c6ff787f61fd87d40518a9e1592af8c3c3e3323294b52ba9545455556cc55a,0x2aaaaa92925cdf2df2db9aaab27c55900000000028025b800000026f8c000000810028135c000000190004a95369ab128483795369b24fffbc34da68dc6f5437,0x658ca48ad56a13939393cb4e53a72958764c71bba6200c536c8b8c7198aec4859ce39115aad46d1b9020832689f55fff88c754f3197fe494a5e5a8aab25500c,0xe7a2c499d259e5459d258b12448929226f9e889a2ce4a629624d9b3667c8d15164739391272345458911e2724c4899eb392962ade4a588972c8cb158709949e2,0x2abb397bc3343313b351d9b38efdb7ec06d774d296c5c66d9194bb99b6cbb676d89c9f4a9bb6db64db02fb0b9b0dab61b574d9bd9f76041db6db64962c5244a2,0x93a13f22e444f9cea511113524e9a9913ea65c8b532d4cb538c9f1eef708b1c5eef7c76124c45b2189b2f7cb1339d29cce7673b3b239d21c7be08b1d8ec763b1,0x126595cae572b531ca951344d66964240904850a02214109f3a9d4ac4ca13cb53a9922a93f22d4ea49c9f24e4f912727913c89c9d25a9d4e77495e649f24f9427,0xa924aa8e3aae55dfb7ffa8c2cb997fc480004812000091294a5292800050aaaaaaab4000022158d6358d634b4a00400300300020051e1401e00a1e2449333c,0xa28e146d1820b93e3dd5eea425508955484aaaac5aa4f55553075ee07070a8c2b28519577edea25aaa1dd54ea755979755212a290800aa8da30416a42555562d,0x17d6fb3fcd5ab2e79eee7aab56aa755bbbbb6cb2a854db7d6fba543cd55b4a9cef1d1f1b936ad4174ea540d3a9ee52c830c021428a10a0a25aab7356e6c44a028,0xa5034e96940083c30030002005002803c0143c5560350929b6e9bebebaa6dd0b4b5072a974a9b554dd55554eb64a47edf5bee05c17df5a9ba5f4da74fb5ab3eb,0x1002001800960000810005002803c0143c325d3f1bcb6ad41726e4c105ae72b20c12c537010a14527052f030001200800061c9c9b50000a15b56aae800050853a,0x6466e975db6f4d47349a6696db6db6db6f4b6f4a37a64de96da6ede9a26f4a3d2dbd2dbd2c00048020001872726d40002856d5aabcee00033b846d1820b5555,0xd7553953953f5bd53ea9eaa7d53952b0aa7ffedf95ea9a8e0f8e3f4b0edffff5e958d253a6ea8106abffeb1f5fdbbe3f77e77fda72bdd76db49491b6ebb4969,0xffe3f8fbf7efd55beadffffffff6f1c5b6d31c51d36db60b05fffd9ab0edfffffff8fafecfdffffab7f7e55bffe0f41ea6c77703b7efdddddfab6a54d2a6baa9,0x3e3ffebfdfffbfff5fffcffffff9a60f531cc6ab14aa74940d3c55bfff555b7d7d7fffe3ebfb77c7edff2bf7e77fb698ab51ba6db78ab5b6ffff158561ffffff,0x65244456a2b444444446bebf4fa74c714c55b7756e3e3c056fab7d00405f1c8e3b3155c4859cab5511b6db6db6db4c55a8db6db7fff8ffbffffffffffffff4ff,0x2ddbb76ec76dbb71edc7b746ede4ddbb6eddb76edbd8ddbed6edd1dbeaad54fafbddbb8ec76db773dbfeb7d7edddddb6ffffcd7ff7ffbbff7ffab7168d0160b,0x74fa74dc3a7d398770e9f4e6130c8c3230986cdd3e9ecdb374fa7b350c261b34c366ee130a22227e9d3eaa8c3e61fb37f1f6db6db6da4a48db6db683dbc87b7,0x1428db936db6db6db68d8edbbbe36db6d8c79e59e59f3ba26db699f3a36dd779e8a8b3b6db6db6db6db6d1b726db6d1babe36ebb8db6db6dbfff30a69f4e8861,0x11111908c844455f77dd55f77dd504445044cb4cb44555555f77dd4472a23911111115115511bce288b6db6db6d0ec4324285b6db7b5b6da21428db6db6876ed,0x29b93d7d6db6db64b6db6f329cce739cb6db6dba91e5516d53aa74e9d66b28c30dbaaa6db6db57ef2dbf75555ed55f71157ddf745117ddf7557ddf71157ddf7,0x58ccf9d4f9d37ce4e7cf459e8b3f73f58ced473aa7a253d1517537ce99e5d9674ea29df5a9d3a4a6f9e8a8ba4b19d273f766cd84e7e9345def7bd27a492fb6bc,0x73e73373e7cf9e8b3d1673374e7d3019a6ab9a537cf45a6889a24cf2d32ce9a51377a5a6e9a494df3d1516924cdce4e733471c7cf45459f4924e9274b24925e9,0xcbafa2453b2c5d9091967ecf33bdef7afb3bc936fa91236db63cc6db4949289bebea6edb6fb294ba8d3afadbaefa85bdaae37d6fafafafafadb7d7d7debef4cd,0x1c4f1234c5891b6d1e739a7373b6f13c4db789e26db6db6db94b133353afa8898b1251679768ba9be7cf8b1674cf2ce89d4ecb122449d919b2ea74cdee7123d7d,0x16000d801b6db6d5b796dfba74fdb0006c06db6da80adb6db7402553aa74e9d634a8fc00d801b6db6d5b796dfbaaaaf6d3136db7891b46f13c48f3e2c59db6d1b,0xec42552110babd1d4fd1c7eefdfbfeb7eeeec2fa17d0be85f42fdd0bf77c2fb7faefdfbf7eeffeb8e42ff9800360364b6db6d405cb6db6db4011b6db6d73954,0x4781bd7d40546d1820b5212ae9ee2ed8e3b78fb0e85a3edb7edb6fd5b6dbf7df736dfbf7eeedb29c7dfffb6fdb6d8e5df891f61c7db6db6dfbf7efdfbbb6d73c,0x1dbb768f6e3db8f6e3db8f6e3dbed1f6eddbb6dd36edb796d4b71f6bb77b76dba6d76ef6a5beddbb47db6eaab13155711d54939a998b9758f177ef5f55212a2ef,0x76db6455445544ae38e3a2e5c995b95b95bb7faef4dfbff7ef5db7e4dfe37fa6ffadfef7f83bfd77eadfbff0e38e3c0c53a6640c1e887dbb76eddbb76ed1f6ed,0xa1dbb46a9c7c71df5bfebf1f5fd89effec1ffbbf3bfd2b1a4a75385d50e0d57ffd5ff3eb4ff2839b59f1b99b37b36eb6adb67dd25cdb6cf6d817c8bb6fcf3dd,0x72b843a143b0b310a153ec27621d885262143b50ed43b50ed423508d1c68e3471a38d1f68fb768d1d0a21d83648506def366cd8c6827b07d8353631af620d1c7,0xe247d871f6db6dafb9b2aa315188c554623155188c554623176124a4cd8f370bd188cf5c24623170b1c2c70b1c2c555555188c5c255c2c6e2e1139155c2555c2,0x1ac066a76a707a0f593db6e3ee6579b39d9cf7703b56aceab56eeeecead9286155beab3aac4baed6040d76b7ead9d5aab4060eb0edb6d9363933ddc0edb6c72ef,0x401ab3aad5bbbbac79ab6fa180adf559d567dac0f6b2ead9d580d8818e3d1d913d4984f570d9d9ddd9d801ab56addddd9d5b7d0c0564aaceab3ed607b5bf56ce,0x23dbc90a5b8e3bb7638f6f5d071ddbe2f18e3a5bec1d0eddb6f9576c71dbc7d87aae0fb6dfb6dbf6d5b26c75cf364cf7703b6d98080f475a751f570c99eee076,0x3ab56eeeefdfbfeb7efed6ed7effd8fefdfbbbf5c72bf7fe1d0a11e062143030724742850a11f6a1da3a1da876a11edd0db8f6e3db8f6e3db8e876dbed1f6a21,0x1444441c7442471c744ce513394ce739fffc7fd3ffffffffffff3fe9ffe3ffd3ffebffdfff83fff5fff9ffffffc55711fabd1c9e8e3f7556aa]) (by decide +kernel)) (f7 n42d7_1 (Y n42h 144 256 [0x1a07a0f7bb75363b6dbb81dbf7d7edddddb6ffffb7e57fff7fffbbff7ff9168f52c6a912a9d25034f1c2dffafdf5beabebfff1f5fd89effaa60ffdb4e57efceff,0x3ff9ff4fff1fff5ffefffdfff83fff5fff9ffffff6af105ab757c63b6b97616e79e0763bf7feff7bf7f83bd76df937f8dff5bfdeff7bfc1dfebbf56fdffb556a,0x140112b8e38e8b2dc031545aea3a8ebffe3fd3ffffffffffffebffc7ffa7ffd7ffbfff07ffd7fff3fffffef17882c16c963b79ce7396f2c105fffffffbfffffff,0x3fefffc1fffaffffce7fffffff19ae018e238038f59c1c71c75c3291ca47291ca476ff1be5bf7fefdebfb7efd5bfc6ff4dfef7fbdfe0effa2bfbf57efdff9004,0x17ffe3ffffdfffffffffdd73febffc7ffd7ffbfff7ffe0fffafffe7ffffff10311c01c72471c71d7206572b95cae57ffc7fffffffffffffe7ffebffc7ffa7ffbf,0x3bbbbb6c06c40c71e8eecade7622d9d5c3596eb2dddd65bab64501beaab3aac95581ed67dadfab2ec280d555ab4ab7776b6cb80cd00440406d1a36a02a36ad41,0x6b3aadf5581ed67dadfab2ead5aef59d56ac0f6b76b6cbaab20089d1d4afd298533ab864d5f7714cd5a8b8280df555beab255607b59f6b67565d8501aaab564a,0x1c88889d97509ed727a9b393677767561432556faac95581ed67dad9d5bf69556aad592b77776756d559abbb83d5ebaee76ef8fab475e7177f333ddc0eac2864a,0x1d9dad2fc15432c4aaadf5592ab03dacfab972605f7702fbf56acbb2d56aad592b7776ab56d97655daef77d9bd9b7ab6adb3ee4d2d9d9e7bb9edb61db6cf6db6,0x23471a38d1c68e347dbb06ed1bb76ed1f6aaac4c5550887eaf4e6c454b8050322866280a1143311b46082d72e7bbdc84b4bbf5d717d55484aa8aa89d5ea57ed7,0x23e9ffd3ff7feffdfbf5fc1e78f110fc5bc5b11445c5a4d1128366792dbb768d13536edda35ed63622da835ed63536ed88b6eddbb76eddbb76eddbb76edda347,0x10c00d80180db25b609b6db6db6a02a36db56db6adb6d004a7ee9fb936db6db58991315ba2e060046d86006fffd80db6db6dd7f1b6db6a02e5b6dab936db6db4f,0x15c6e2aa3f6dab6db56db74b577aaf755eea9d53a74e95b4af063236dbfff6db6de79b6db6f3b3b39eacbb2f379e7b7efadfab7edffbff7efdb66f218011b737c,0x35bbbbb6cdce70361ac46db6f17ffedb6db6db6db78bc6db5555474db56db6adb6f1f5fa7ff4ffdffbff7efd7c17f6c30d1b56dbaaa6db6c96d826db6db6dad1,0x2fafb5ab3eb7d6fa9817d9d5ab2e79eee7b4beb7d56adfefff77776da8b9542aa74db6fb5ab3ebebeb7d6fb67cd5ab5df250b50a859e7bb9eaada8555aab553a,0x77ef309876a05f000b81aee0be1f10090bba509a34c55a0f41eecc8ecc8ca4889936570973859511111111dfbe9b4d444c531c2c2ad45c15432c4aa6dbfff7d,0x400080006010000e4e4da800050000a15b56aae87f81fe3fc7fa7bf7e0fafafaab56328cf15d2d501462ba5ad5a6c0b563f74b7b292aaaea7528a9972a2aae77,0xae1865ca301972e5cbab7e1bf6ffdffbf7efdebb676003000081800004000300800072726d40002800050adab55743c01e0002ee11b46082d5557ffd800040c0,0x450000ac6b1ac6b1a5a50030000800010020001800044444450000a140002aaa2aaaaad0f0078000408888492492aaabffec0c320000c402061980001e5290f2,0x400800010020001800044444450000a000142aaaaaaad0f0078a000148894958d634b4a00600010000480200018000d9294b6494780140002855555555a1e00f,0x200015555555687f81fe3fc7fa27a278fe3fafaffffb000083100000800060700003ca521e4a000140002855555555a1fe07f8ff1ff8fe3e3f8feabf8af8018f,0x1c356adddddb60030000800010020001800044444450000a000142aaa2aaaaad0f007840000888873766c39aaaabffec000200004008000600011111114000285,0x11a26a36c6b6c6b6ca636db6db6929236ded6c6b1bb1d76db63643c86a31ac6b6d06b1adb1d8d1c68f45c00060001f4619f47475beb7d5c30cb8619e7bb9e15b0,0x65d9187bb6db0ea6edb64c61dddb8736db74fc936d89a8db6db6db7e636db6db692dbb76a36db6d1b6dbdad25246dbb6e36db1dd76db7b76eddadb6c6d1f24db,0x6a54dad5b2caad5aa9b92aaaab6a4a30d369a958d776eee1ed37bddba61]) (by decide +kernel)))
  have e7 : 102 = n42d7.length:=by decide +kernel
  have f8:=S n42cfg (nx:=n42x7) q7 e7 rfl
  have q8 : L n42T 8 n42d8:=(f8 n42d8 (Y n42h 144 256 [0x1c647802cc470311e4f924410f2590e00b164b2dc5922a3aac598a770b3e525cf97e4af3c7f1fd7e539eb13b8af24effc1c957f24705e08727e8ae7f2b47d62cf,0x2482d925995c8a2b9a2b3bccab96e572e5ab7790e00b2ef299e4df244ecd84d15cce732b9c8af2a238792a235a4d1d94402054761228d15d5e51a236394688,0x824598e00b1516bae91504a923c0162257ae9a44102d22b41ca1e2acae162c4d6935f48e4c0081020448a2b9195a235395eb8d9e57ae2531c0164b60177d935c,0xd7f31aedd76082f192e7d9731faf55caf61c75fdf83f53cfade7acc53bff4f3159fcdcb0e32582f04c9fa357ccfe6b3947ebd7f58b12b8588b10020895f4882,0x177705ab767c769c6d68adaf15473339cba2ad4177755bbd76ebb0416b9caac5a2fab8b45e72c97458264ba34574b9468bdae51a2dd77882c16ea38ec78de333c,0xf5f339faf9cff17339f2739f2739fce73473e9157bbe2444cd7094889b3e135d2293e5d7122af51cb9e57b7e124dc735bad275bad2416b75a492493ad275a4b5,0x39cac4ca76713294729ad2739ca022739ca6739cfe6729b7cce531a0e60f311c91f11c9270b83939ce739ce739ce738fe3f7fcfc0e78fe3fe6fb99ce73eb339f,0x1ad944e6fb99cd51558b46bb78b46abd1a35c7ca346b5a4d1d9468102a3b09aa345739a4444494910926b92899ca0e66739ce5339ce525244af5d092492739,0x6bf0d5ff2b238b12bd777116557ae9ad26bfe1c994081577c24d51af9acd7a35cdcaf57755bbec55bbecb7e138dcd84ad15c7e2ae572b95cad2d5deaa7958bc,0xfe673c7f1fe8ae7f39dccac5a3fdfc5a3f5e8d1fe4e51a3e48f47c10e4fd1a2b9cfa22224a4895ff0d77c289292257ae9f85f0be1fc352a4af55caf5eaba53e1,0x14fc7eba57fafa3cae3f8ff8bcfd0e7ac4affe1c459f5eba6b49ae3e4cf040ab8e4fd1af9fcd7a3f5dcaff8aae23aae23dc709cde0e4aaaae572b95cae3ebf91c,0xe528ad7ce72b9558b457c78b457394d69347664c5040a8ec2568d1545544af5d09d9b095ce568ae1f28eef28d154444490e895e70d71d125244af5d2708e3ce1,0x77f84939a9ee4ff339cd2c599ce6adb99cd57ce689ce689ce67399ce739ce739ce739ce6a539411556f2b43944d139a359ace739dcca2aa22aa25726bec45555,0x582c16099340a896ee78fcf8dd0a6f9cfca16713946b35477395dbaec105d4bf2579ebcaa157af55eac38ebe8f2bd034eb039599c08a879bdc0889249249249,0x82c164bcbcb25b25fa71bccef339ce739ce73975f396082f3bcb73a399df2799cbcbd3e66bb75d820bce73959545ca5e51f2939e5ca58b39794275dd0ac395dc,0x457c7103105892010271c40c6575c1220814b2b446451550164bd1c5122a09562ca5949dc2c598d59731f5e56358d6358d2e5d3729f99ce5ac599cbaef3be68b,0x22f799c8c8af9901227391904e6ee05de44920899672b95c85995cdaf17395ce5724ae57339191adccddc0bbcabf9cfc9124924e3f1739caa77582f398d71e5c,0x10408157b1e79f2be3730b9bfccde5758162c6b1d70b1620264804096080dddf1826f2b446451550151b56a0bcbe22771e5c1afc440111b46082d7079bdc5cd1,0x44d04084d1341021375badd689a08109a08102055ed39e9cae2682042682]) (by decide +kernel))
  have e8 : 20 = n42d8.length:=by decide +kernel
  have f9:=S n42cfg (nx:=n42x8) q8 e8 rfl
  have q9 : L n42T 9 n42d9:=(f9 n42d9 (U 256 64 [0x1192a211110a150a15950aa3150a1191a11197949f9c0a15150a1190a01199939e9b0a15150a98969d9a]) (by decide +kernel))
  exact hh5 n42B q9 (by decide +kernel)
def n43T:=0x6f0360006f036
def n43R : List Nat:=[0,1,2,3,4]
def n43E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,4,20)]
theorem n43B : Bp n43T n43R n43E:=by decide +kernel
def n43z0 : List SliceD:=[(0x55555555,5,[2,1,3,4],false),(0xaaaaaaaa,5,[2,3,4,1],false),(0xcccccccc,5,[2,3,0,4],false),(0xf0f,4,[0,1,3],false),(0xff00ff,6,[0,4,1,2],false),(0xffff,6,[0,3,1,2],true),(0xffff0000,5,[0,1,2,3],false),(0xaaaa5555,8,[2,3,1,0],false)]
def n43z1 : List SliceD:=[(0xff0000,4,[0,1,2],false)]
def n43Z : List SliceD:=(n43z0 ++ n43z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok : hh0 n43R n43T n43Z :=
  (zAppend (show hh0 n43R n43T n43z0 from zCons (mkMap (m:=0x86350) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x65281) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x84316) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x40862) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x4872) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x84268) n38B n38L (by decide +kernel)) (zNil))))))))) (show hh0 n43R n43T n43z1 from zCons (mkMap (m:=0x10642) n2B n2L (by decide +kernel)) (zNil)))
def n43C:=(BC (JC 128 12 0x6272a10dca06372c2e58188040400))
def n43X:=cutIndex n43Z n43C
def n43t : Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[],[1,2,4,5,12,13,14,15,17,18],[0,3,6,7,8,9,10,11,16,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp : TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg : Cf n43R n43T n43E n43t 12 10 22 n43X:=hh3 n43B n43tp (hh1 _ _) (by decide +kernel)
def n43w : Code:=K 11 0x724 512 455 [0x2fd3d7f34bbb9f]
def n43d7:=F Wd 461 (Y n43w 477 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L : Lo n43R n43T 8:=by
  have f7:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 6) rfl rfl
  have q7 : L n43T 7 n43d7:=(f7 n43d7 (U 16 128 [0x45544b55a434842524288823292410501808101706101020]) (by decide +kernel))
  exact hh5 n43B q7 (by decide +kernel)
def n44T:=0xff50bcbcff5abebe
def n44R : List Nat:=[0,1,2,3,4,5]
def n44E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,16,24),(4,2,18),(5,1,33)]
theorem n44B : Bp n44T n44R n44E:=by decide +kernel
def n44z0 : List SliceD:=[(0x55555555,6,[1,3,2,4],true),(0x3333333333333333,7,[5,4,0,3,2],true),(0xf0f0f0f0f0f0f0f,5,[0,5,4,1,3],true),(0xf0f0f0f0,5,[0,4,1,3],true),(0xff00ff00ff00ff00,7,[1,5,2,0,4],true),(0xff000000ff,6,[1,5,2,0],true),(0x3333000033330000,5,[5,0,2,3],true),(0xffffffff00000000,8,[1,0,2,4,3],true)]
def n44z1 : List SliceD:=[(0x2222222222222222,5,[2,4,5,3],true),(0x44444444,4,[2,3,4],true),(0x5050505,3,[1,4,3],true),(0xa0a0a0a0a0a0a0a,4,[1,4,3,5],true),(0xaa55aa55aa55aa55,8,[1,5,4,2,0],true),(0x550055,4,[1,4,2],true),(0xaa00aa00aa00aa,4,[5,2,1,4],true),(0x55005500,4,[1,2,4],true)]
def n44z2 : List SliceD:=[(0xaaaa5555aaaa5555,8,[5,1,2,0,3],true),(0xaaaaaaaa55555555,8,[1,0,2,4,3],true),(0x5555555500000000,6,[1,3,2,4],true),(0xaaaaaaaa00000000,4,[1,4,2,3],true),(0xc0c0c0c0,4,[0,3,4],true),(0xcc33cc33cc33cc33,9,[5,4,2,0,1],true),(0x33003300330033,5,[5,0,4,2],true),(0xcc00cc00cc00cc,7,[5,0,2,4],true)]
def n44z3 : List SliceD:=[(0xcccc3333cccc3333,7,[5,1,0,3,2],true),(0xcccc0000cccc0000,5,[5,0,2,3],true),(0x33333333,6,[0,4,3,2],true),(0x3333333300000000,4,[3,4,0,2],true),(0xcccccccc00000000,5,[4,0,2,3],true),(0xf00ff00ff00ff00f,7,[5,1,4,0,2],true),(0xf000f0,4,[4,1,0],true),(0xf0f0f0f,4,[1,4,3,0],true)]
def n44z4 : List SliceD:=[(0x505050500000000,3,[1,4,3],true),(0xf0f0f0f000000000,5,[0,4,1,3],true),(0xff000000ff00,6,[1,5,2,0],true),(0x33000000330000,4,[2,5,0],false),(0xff00ff0000ff00ff,10,[2,0,1,4,3],true),(0xff00ff,7,[1,2,4,0],true),(0xff00ff00,5,[1,2,0,4],true),(0xff00ff00000000,7,[0,1,4,2],false)]
def n44z5 : List SliceD:=[(0xff00ff0000000000,5,[1,0,2,4],true),(0xffff00000000ffff,8,[1,2,4,0,3],true),(0xff,4,[1,2,0],true),(0x33330000,4,[0,2,3],true),(0xff00000000,4,[1,0,2],true),(0x22002200220022,3,[5,2,4],true),(0x2222222200000000,3,[2,4,3],true),(0x4444444400000000,4,[2,3,4],true)]
def n44z6 : List SliceD:=[(0xa0a0a0a00000000,3,[1,4,3],true),(0x55005500000000,4,[1,4,2],true),(0x5500550000000000,4,[1,2,4],true),(0xc0c0c0c000000000,4,[0,3,4],true),(0xcc00cc,6,[0,2,4],true),(0xcccc0000,4,[0,2,3],true),(0xf000f000000000,4,[4,1,0],true),(0xff00,4,[1,2,0],true)]
def n44z7 : List SliceD:=[(0xff0000000000,4,[1,0,2],true),(0x909090909090909,4,[3,4,5,0],true),(0x9999000099990000,5,[5,0,2,3],true),(0x99999999,6,[0,4,3,2],true),(0x9999999900000000,5,[0,4,2,3],true),(0xa5a5a5a5,4,[0,4,1,3],true),(0xa5a5a5a500000000,4,[0,4,1,3],true),(0xa050a050a050a05,4,[1,4,5,0],true)]
def n44z8 : List SliceD:=[(0xaa55aa5500000000,7,[1,4,0,2],true),(0x2222111122221111,5,[5,0,3,2],true),(0xa0a05050a0a0505,4,[5,0,3,1],true),(0xaaaa555500000000,6,[1,2,0,3],true),(0xaa00aa0055005500,5,[1,0,2,4],true),(0x8282828282828282,5,[1,4,5,3],true),(0xc3c30000c3c30000,5,[5,0,1,3],true),(0x8822882288228822,4,[5,2,4,1],true)]
def n44z9 : List SliceD:=[(0xcc33cc3300000000,7,[2,0,4,1],true),(0x8888222288882222,5,[1,2,3,5],true),(0xc0c0c0c03030303,5,[1,4,0,3],true),(0xc00cc00cc00cc00c,6,[4,5,2,0],true),(0xf00ff00f,5,[1,4,2,0],true),(0xa0a00a0aa0a00a0a,4,[5,2,1,3],true),(0x3030030330300303,5,[5,0,3,2],true),(0xf0000f00f0000f,5,[5,2,1,0],true)]
def n44z10 : List SliceD:=[(0xf0f00f0f,5,[0,2,1,3],true),(0xf0f00f0f00000000,4,[0,2,3,1],true),(0x3030303003030303,6,[0,4,3,2],true),(0xf000f0000f000f,7,[1,2,4,0],true),(0xaa00aa0000aa00aa,6,[2,4,1,3],true),(0x5555000000005555,6,[1,3,2,4],true),(0xff0000000000ff00,5,[1,2,0,4],true)]
def n44Z : List SliceD:=(((n44z0 ++ n44z1) ++ (n44z2 ++ (n44z3 ++ n44z4))) ++ ((n44z5 ++ (n44z6 ++ n44z7)) ++ (n44z8 ++ (n44z9 ++ n44z10))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok : hh0 n44R n44T n44Z :=
  (zAppend (zAppend (zAppend (show hh0 n44R n44T n44z0 from zCons (mkMap (m:=0x84630) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x258a07) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x46a083) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x48173) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x5a1638) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x500638) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x218605) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x18a634) n33B n33L (by decide +kernel)) (zNil))))))))) (show hh0 n44R n44T n44z1 from zCons (mkMap (m:=0x748301) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x46030) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x946031) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x56a83a) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x40630) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x290461) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x61430) n2B n2L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n44R n44T n44z2 from zCons (mkMap (m:=0x38a748) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x48a634) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x184630) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x148631) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x64113) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x34a7a8) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x270805) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x390714) n19B n19L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n44R n44T n44z3 from zCons (mkMap (m:=0x258a57) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x218615) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x56803) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x153807) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x138714) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x36aa58) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x20157) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x46038) n6B n6L (by decide +kernel)) (zNil))))))))) (show hh0 n44R n44T n44z4 from zCons (mkMap (m:=0x146030) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x148173) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x501638) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x410206) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0xa8a364) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x70528) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x81436) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x160952) n21B n21L (by decide +kernel)) (zNil)))))))))))) (zAppend (zAppend (show hh0 n44R n44T n44z5 from zCons (mkMap (m:=0x181634) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x66a438) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x436) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x16403) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x100634) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x270401) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x146301) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x164210) n0B n0L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n44R n44T n44z6 from zCons (mkMap (m:=0x146031) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x140630) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x161430) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x164113) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x70512) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x16413) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x120157) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1436) n2B n2L (by decide +kernel)) (zNil))))))))) (show hh0 n44R n44T n44z7 from zCons (mkMap (m:=0x101634) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x753088) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x218655) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x56833) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x148633) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x48363) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x148363) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x748038) n9B n9L (by decide +kernel)) (zNil))))))))))) (zAppend (show hh0 n44R n44T n44z8 from zCons (mkMap (m:=0x146836) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x256805) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x256085) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x168436) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x481634) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x748331) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x218665) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x278481) n6B n6L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n44R n44T n44z9 from zCons (mkMap (m:=0x168384) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x926521) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x348036) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x526618) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x46638) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x248461) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x286805) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x240469) n16B n16L (by decide +kernel)) (zNil))))))))) (show hh0 n44R n44T n44z10 from zCons (mkMap (m:=0x48463) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x156582) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x856803) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x570528) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x848261) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x884630) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x881436) n26B n26L (by decide +kernel)) (zNil))))))))))))
def n44C:=(IC 208 (IC 96 (IC 48 (IC 16 (BC (JC 512 16 0x201e190f8185a1c0184c14198327008361143258)) (IC 16 (BC (JC 512 16 0x6a908e25028659091484864200415cd4010b8235cb4260b0)) (BC (JC 1024 16 0x9c0a06b2451cb958190664259841640649040108452e63921624858521)))) (IC 16 (BC (JC 1024 16 0x5e110b94618012118b96b2e678921b808140623855866268)) (IC 16 (BC (JC 512 16 0x22a0900c48c630c8432d458a182aaa08151246ba86425d2002481728609ec332e51ef28e49)) (BC (JC 1024 16 0x420c505d14132608097817084412e90431612c6040943065d0a41c8237448cc9))))) (IC 48 (IC 16 (BC (JC 512 16 0x4750bc3e088a12378a38651e13e844455d5032c8a351175883421c2504f31c39)) (IC 16 (BC (JC 512 16 0x6068a211ae91e38748ed43a66470d23d851d88748641471c910448d1174883942c8a2310e988028a88ba)) (BC (JC 1024 16 0x204368a210cc2421e48241614c51d99624458a0d150a47232e915094458510e14450589103a88430290e200a)))) (IC 32 (IC 16 (BC (JC 1024 16 0x416462809680a6299cba420a51a91880250029604e591096c119813a624c5991d0a236c581193a)) (BC (JC 1024 16 0x620e61d041a81680a9894144a44886962244898967442ea20c18a23910ba20429090529610e609a02a))) (IC 16 (BC (JC 1024 16 0x6b0a48641690a698203248a39228c0e4806b00518796a0e5147969005a0b987682a9a829)) (BC (JC 1024 16 0x2228638852283452e908c9864232914e1454c6a845422e988b186622c98cd141452ea24803245545a511)))))) (IC 112 (IC 48 (IC 16 (BC (JC 1024 16 0x6a444863922876b2a9c0aa620ea28c18e462e88e4162346258d3aad470e91d18ba82640691dc1b1470e98819)) (IC 16 (BC (JC 512 16 0x744411b728d316888b00648f42c34122cc91a3ae98a1362452247425d23a0ae98e728f41)) (BC (JC 1024 16 0x692368a3842472ea18474648d196a23469a491214651ce181472ea351cba664a5aa19801051cba)))) (IC 32 (IC 16 (BC (JC 1024 16 0x8c463a88a616962508890a42616a509195147a858d193a8e47a89891c3a2290516a1a81a91c3a444662480ba)) (BC (JC 1024 16 0x476b2e98dad3a6a505a8b98c3a6606b634e9a541692e5a11cba41664a999092a432368905195262225acb1))) (IC 16 (BC (JC 512 16 0x45dca0ce6310674ca39655cb223ae908431888ba4288c5322ea259174c8b99c4711489097288)) (BC (JC 1024 16 0x83652eacd95221819504ba41652ea2d94ba60385f86b412ea3d10ba479e5ae7188652e99541616550948))))) (IC 48 (IC 16 (BC (JC 1024 16 0x902cd000a613462480ca424a5a041672e99cb9a01199189672e9a21982106198a662ea2598ba)) (IC 16 (BC (JC 1024 16 0x6b464ea31193a416e5055168232e98511a243306388cba42905a48cba6a232e919398e464eac50cc268216888511a2)) (BC (JC 1024 16 0x66436890c81a2610a5a504ba8f452ea15a8ba8c105a8ba8810531410648da8ba6b4e48da0ba4766429ac8cba)))) (IC 32 (IC 16 (BC (JC 512 16 0x47660d5743aa98c535b0eaa81469d30c46350a5502c1a88161351068a310574c05420b42ea05a1748229)) (BC (JC 1024 16 0x68412ea88872a518e941692ea2580ba86602e980b9632e6aa1caa430a50d11a9872aa0dacba416b2e90511))) (IC 16 (BC (JC 1024 16 0x624a509b96b4c6b0816a2e9a904bab16248a19a8ba816b4ea1084692e9a531424c509514194511a1)) (BC (JC 1024 2 0x429651929)))))))
def n44X:=cutIndex n44Z n44C
def n44t : Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[[]],[1,2,3,4,5,7,9,10,11,12,13,15,17,19,20,22,24,25,26,27,28,29,30,31,34,35,36,37,39,42,43,44,45,47,52,54,56,57,58,59,60,61,62,63],[0,6,8,14,16,18,21,23,32,33,38,40,41,46,48,49,50,51,53,55])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp : TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg : Cf n44R n44T n44E n44t 418 44 20 n44X:=hh3 n44B n44tp (hh1 _ _) (by decide +kernel)
def n44w : Code:=K 129 0x1dfa2a370b93178c32b8e1af8951f1e40 512 455 [0x19f6c02a8cb3d7036849be8a092c7b04d07a5aabec11f2a129e079ece296d87289c6f2b80feeef426739b1e016f2f594f5a58b5b589aad0dd3e1e5c4e6f4c553ed1da250b5bb6e79d7e]
def n44h : Code:=K 837 0x1eb653f9318707d7264f0b7c993932793272643478bbf264e4c9e4c9c993e264e4c8fe4c9c993c9939327c99389c993e4c9c4e48fb7149b85b05bc6b42ac9a397f264c9c4793321f5e487eb9321c7e4c64e4c9e4993135b43f52c870e786b2157a57264f924cc5b1a8 512 455 [0x1c344c89c88ee255325cf567b197f63aa2dd3a561fa14fc1e46824e39299ba5b6bd50a44a6b5521cc903a45e7f3d9ccde632b91c863f1b86c1e0b017ebe5e2ef74b65aed569b258ac35ea951287429fa78082b128ec0a4c1e9d8d4639e4e26f369a4a651279047e37168ac4e230f83c1a04f8793a9bada652c55c9433988bc5b29147419acce5b198ac4e22f576b9dbedd67ad2b2b351a851a8b409f4f677259146613017fbf9fae772379b0ce66af974a652a8d409a4c25d1e8e4493c44211007c361ac0df6c13a98cc24d1a8a43a19057d3c5daeb69ae15a752a596b755a4b5d88c3a6cbc2c141abcd9246131a1e8930e9ba46b25813854cb77ad9ec6f0181848e82147060402086743946088c8f00c9dcabb2d3c15ca00d19134051085c216888411e4c98ea43b1c6d53a485c2aa171145eb3549547175b3350da29040a0212b4b228ff5c578f014315de5f0f359547a2504600cc38863b9e9569b461948637bddc6db68ab53a730d71365a2c863af14e903857ea6b954289002c1f0480e5a07830be5c7bbc0ba368bb7e97477dc923a9c390042a7b3585cc26909d2a82fc6e205078bc25e6e04b2c02f441124d61a0594255e651881be4f86616e15cce5364b0facc4aa48c039bfc2830e06b349849f62e769e87]
def n44j : Code:=K 1029 0x1fda3627db4183db93233e499326e498b6a3711fca49a8a7c697c993931c992be4c992c3dc3e168b86d37261aa94f2e274db2307ecf93264c371534c7d4a6a91a3e7644ee238564ea3d491f6c9c478a39c35fc99393279327264f9327264f264e4c9f899393279327264ff264e4c9e4c9c4f264e4c9f13264e1ec6e1297a8a99c4 1024 409 [0xc02ac9b2306510c375ed715b5685594e4e50d388050b0d9344c831cbc29c901c15f54cb92a05c288803df6b03f9ce183e04bc8ee3b117c15ec8f037c5d0a1173ef9add76d0078b1ec6b52d474911d270725281701c69ed8fc507ba1602a04f710d00c207c7ee78d3737ce544b1248362d845e570560d02139d009a204391165574c91840cf91f0660b585398e51b12c1f4cc0037225492efb90180395ff7debb89e0faf0f398428d6348e0f28c2e909f3159d53f9e21c081a89909c03dec44f014c4b8f533fa7e48ee128c62fd63550b7df89d0ffc9158321dba8e538c1f80907bc3f0811ed48564933ef3b7e0871dbb76eace936cbd2849114cb52908b013991cc480ebc6ec02b0ec4c278632b03ddcf7a67d9e6719b661956459063d8d61983609805f97c5e1775d16c5ad6a5a5645896157952511435093f4f1384dd364d1294a1274811f46d16455134450f41d06408f83c8ea374da328b12b89419c621785b148516819a665966318a625885e9765cd6f5b9675695954550519455013e4f53b4952246509404ff3f8fd39ce4378d8338cd2f8ba298a528ca02689825c8f2388913c220842007c1b069815f5604e9314c126469144390c414fa3c4ed3acd32e0ad1d4545955b5554935cc430d4d4bcf33244609bad0d774ea7a624c1d1a0f448f9fe237f1346e034162c0b23bcb6e104e32cf63a3801bc420c3bbecfaa,0x1b87473a506036e6cc108f771e04710041065a16510015fa0f178e02b6c093c464d725752d4410b420b4e879314088208791918e520ec38cd51d121384aa1142e0bcb32a455f07bfe3f850a40edc3bd0e17559bace04d41b52b2588ade7b4570af1fcbbe8b9718778053960c4251680bdbc8de8f8a07033218771e99761d354a91e44904]
def n44g : Index (Nat × Nat):=PX 256 96 65536 128 [0x112a0e003c070c3636280b11005a000e1807080b10100b0c072408320b0a0425250a000e11000e1134250c080b050b000c140b242416328d8d16000c2500160b05280e08246161150b0e0b07073232110e02020b08030c0e00343403080b0304000b0e040a160b0f000f0a08036a6a0b0a0e280608141404040b0d00040b160a0b00070d0b7676000f0b15030b0b005a5a0806000b0300282858580a0f0f0f00034d4d11110606050508000a0a00080303161600060e0e0600000008080b0b]
def n44d3:=F Wd 461 ((U 512 56 [0x9f348a62a]).take 4)
def n44x3:=(B n44d3)
def n44d4:=F Wd 461 (Y n44w 477 512 [0x758bd4f215dfcb2a711d9b1ec5c3948588c718690cdfb324ddfbc2d3e60eb40dbe4cea42de08362eb5a078c9a9daac5a90b78009])
def n44x4:=(B n44d4)
def n44d5_0:=F Wd 461 (Y n44w 477 512 [0xa6e32754f842653e1c0330d656b9da7c05e5f6ab17180cfea797d82245c6a60a71982f69f53cbed3ea78ab01c88cfa3f516a3d69c6a42d0ccc353fb0b78009,0x1d405358bd5ad395b91f1db7e7f3a3f4d663f4d263dce18fcd498fcd39a9f43a3f594696a329f42df733dcfb980cf7e0ee7dcd10e9547e7bd6f138c067c6d60f9,0x45a4911fc18ef4ff074ca693f074f8dc33e34ca40a71a653ad2937e3b6f95e8fdc31fa65353fa3f2819fdade27180cf8dae777d8bf05cd3e34d667c69a4cf58b,0x7566a792742b1335194fb8a067bab0b986656b793b])
def n44d5_1:=F Wd 461 (Y n44w 477 512 [0x1ee692d69dd9a8f129f2c7e92a36ca7cb1fa4a8d929dc58fc45c7b92546b94f88ba354a6e8ee61a42d3e22e3f4951025e0bb997587e4466a9fca067f2eb780f9,0x33eec723ed33a4a7f116f1998666fdcf7732f8bfaca7f2b5267f2b4e693e5fdcfe5b29fb32d1927d4c14da5a9e49bcae8d89f305ed34cdfb029f4aa567f1173,0xbd9ea441cbe4cf1a90b15dfcb2d38c5bef73a87922ee65d62b9119b598f17cae2631b9a61cbe4c999867bdd91499f71863f4d663f4d263dce159fb4cb7dd988b,0x3dc9bee65a4f95ed37e50ed462ff2732a719829fe595ed3b9967f2bda8f58b8cc17b40c8b8ce69])
def n44d5_2:=F Wd 461 (Y n44w 477 512 [0xeb2321711dea608b7dee753c85cb9961cbe2cf11deb0ae7bef73a938d4c1360aef91e54e23bcc14e3304d8f62df7b9d64045bc6fde162dff2ca1d882467d4a3,0xddf2373288ce1c6140eefe595382bcd494e0af34e685c15eb268c88ce37ed382b])
def n44d5:=(n44d5_0 ++ (n44d5_1 ++ n44d5_2))
def n44x5:=(I 64 (B n44d5_0) (I 64 (B n44d5_1) (B n44d5_2)))
def n44d6_0:=F Wd 461 (Y n44w 477 512 [0x3f37f5b163f4944cfaa3f2a8f5cfe56fe92a35cbc4f97587e50cd51f940c7e5d6f2769f83a3c6e1033a52f95e6fee1a8fcdfca063f6b793e3018f1b5ced56009,0xe169f2d28d0ce47132ef8d3ff26f82f2cfe551eb4e301224a5dfcf9758ae53e570cccc63d1f666fe616fee158f76692a999f019fcbd5cfe542ccccfa3f5171bb,0x1e1bd59ab5cf78d7a39da711de8f1a65353e3019fd4f2fb558b8d57d82245c65fd81a45f53c5581645c6abed38d4ab01c8be5a7811900c8aef91e54338cc349c6,0x3bf6bd1bc4e3503e53873503a503e10c787354f8d4653d59a80cc3])
def n44d6_1:=F Wd 461 (Y n44w 477 512 [0xf2b6fb9a21fce44fdc31ee65887f5954fe6fe5a329efd4f29efd46c9fd1fa9ee7bd0e8efd651da5a80cf694b0fead73e87547ead6e39efd43c99efd43a978ab,0x3c6e1a67ca6f59a9e481fce2cf0def59a8d89c218f0e67b4e1cd3deb359014de30769c39a61d2e2a7c67bd69bd66a1e4a0749bddccbe2fb61f42df726f973f03,0x31e27f31fc1734c3f9c99e330cf5669bccf8d3599f0df0e69a4cf8723c39a3c69acf0cf8cd499f19a7349c15ea68ca70874f8d653fc16e970df057a3c6e1a324,0xed6788eb171e23b])
def n44d6_2:=F Wd 461 (Y n44w 477 512 [0x33d335019e999b0fad6b9ef5d7a3793b17e0c69711e23b8f057a7c6e19f1a6533e34ca56938d3e32814e36b4fa3f2d3c4e354eefb17056e4f7e32621dd8d4ab,0x1338d3e0bcb49c65029c65d69f2d3c07c8bb9969e03a45bf1939693842b3338d4649bc6a79270e2814de35616832bda7a503338ad68199a21f42df732d4fe5a32,0x4cfa21d2edf7297dccb53f95ee7bf28773f95073ad3e7b3fca7732d3569f2c7e92a3c4a6f766887f2c43f9c39fa4a8d729bf49511a53e5a3220ca6fcb43c9782,0xefb32d014dfab0b4caf69e94df943b40fe5aead3e5a41ca7732cc3f812])
def n44d6_3:=F Wd 461 (Y n44w 477 512 [0x33d33443f97f73d4cf6f795e887f2d95274396667d1a5f2c7e58951926fd1df969e49bf2d1b13652df42df3edbee68fd6c59fd24f69dccb3df97f73df96c80bc,0x7e61887f3913f70c7e954c7b9a5331ee4df7297dcd6c8efd14959fd1f948b9f327e07dd8df726fd2e5bee68efd1498f732c7e22e4a7f2bce67f2bbe661fcae19,0xd27caf62d917caf62c9104aefe5a15c883318e267734f4ccc33de57b867bdd9a3f33ee6a2e7dc8fb887ec6f6b32c25772f8bedfaacb7dcaa52db1f73443f9c99,0xed67b7dc9bee65])
def n44d6_4:=F Wd 461 (Y n44w 477 512 [0x690b15df23cb49f2d28d3fcb2d4fe5a51eb718b857bd69c67b3fc94245c39a938d464449170e6a21c8b6ef91e54dff2cb3df9547af462f95ec5f22de4fcb42d9,0xf1a6333e1c4154e1ccae4940cce47a61d2e4710ffc9bdec5e5a4e46dddf1a3c20acf8cae497b4d33e8efd45c43f96947ac5c6417b3fc8b8cb468916f1a7bc661,0xe98caa699c69ef5997f69bc15eb24dec5e5a022e1cd4aa917195ed4522de471dbbe32a6f195c921d8b8caf7d58839612f967f2ba2693e5af1a8c5c8dbbbe1cd3,0x3bc15eb25a48b593c64e471e0b8f15f9d3e34ea67c6619f0e47652320aa7195cf29c65734a7197f69c655cca71957129c660bd8b8])
def n44d6_5:=F Wd 461 (Y n44w 477 512 [0x45c57e72a7197f69c65b24f671967c67a4d190b8cb4b99170e51e1c5a5c48b8d4c116fe0c769711df7898ef591de0af4f78dc34f216f0573de0af526f1a9e46c,0x16eef8734f8d3a99ef2788f0e51e1c619f1a6b33e34d267c39c33e34925538cf5940cce37ed38cad794ddccbe2f88f2e7e07c37bd615eb24e32b52538cad39a,0x266d65b091977c4f8be0ae6631f0e640fe7264ce34f78d3c96140eef91c76efe3263b77f28f236fe0e5be0b728f15e98f236fe0a5be0b])
def n44d6:=((n44d6_0 ++ (n44d6_1 ++ n44d6_2)) ++ (n44d6_3 ++ (n44d6_4 ++ n44d6_5)))
def n44x6:=(I 192 (I 64 (B n44d6_0) (I 64 (B n44d6_1) (B n44d6_2))) (I 64 (B n44d6_3) (I 64 (B n44d6_4) (B n44d6_5))))
def n44d7_0:=F Wd 461 (Y n44w 477 512 [0x67f2c7e5ad73f969ab9fcb4419789c65a08ca19c68f05e5a9f1940cf8cbae7f2d3c9da7e0b74b86f82bd1e370d4f8d1e32819f1b5cfe6fe5a793e354ed56009,0x1e32f568671a7c8dbbbe3478c82b3e32b9266671ab5a71968cf29c6a224a7cb42f94f9685b2867d1fa8b8d2f8c7e5f432f9f79bfad8b1f9bf964a3f2c4aa7f281,0x3c6615a0148ba1cb4f138cb411900c8b8cae794e32b8650c63e34f91b7c16dddfcf671a3c6618f1b8567c67a4d2719697128671a7c64159f195fb20538d4aa94,0x7566a5581e45c65a9d81a45c6a55816441f19680922])
def n44d7_1:=F Wd 461 (Y n44w 477 512 [0x3d0b7bcaf477ee1887f2c77eb2a9fd5e39efd4ca99efcdefcb4067bf56b9fd4e39efcdefcb5a37881f0deac6f7843aa7bc6a033de356b9ef1ab473b4e355f6ab,0xee1a58ca07f36970def59ab5a708754f8d5adc69bc6a28ca6f1a87929bc6e1a1dca6f1a87529bf82defbc4b7bd668ef1b86a7bc6d7a34da4d872f8332f533dbd,0xf0e65987c37bd66b2a4e3478cb4649bd66a654a6f1a9e49bc6a3626f057a96929c69f1a9ed37843a7bc6b29efe0b7b4b86f7de25bdeb1bde0af4778dc3405378,0x3c39a7bc6619ef1a6f330fe722786f7acdc33])
def n44d7_2:=F Wd 461 (Y n44w 477 512 [0x1de872d4f7e5a033df96b5cf7e5ad1bc4e32d03e6762e34f8cb57d883fc18eddb7bb9961d2961b1cbe2f8887c37bd6218f0e51e5cfc0f86f7ac2b8ef1409d4ab,0x681f22e1ccb40e9106671a61f0863c39443e0b6f4d3c37c3937c3996938cb4649c659f1969ed34ce3477accb40534ce3443e1bdeb32d6b4de175e8d34cd10fcb,0x31dfa4a8d729d0cbe7de6feb62c7e92a9fcb5adc69bf2d146503f96a7bf2d0120ca699f54f7e5d7a3782df96b587e441f196937a1cb4f02322e1cb2d04245c65,0xefd6c58efd251f95d1353f96bc73df96947ad37ea404a07f2d3569f4951de537e5])
def n44d7_3:=F Wd 461 (Y n44w 477 512 [0x158fd255e34f967f2d3da6f43967a67d1da5f2c77e5895014df9694b29bf2d7569bf2d21a537e5a42ca6f43967a67d1dfa8b887f025f3697cdbbf2f79f796b5bc,0xc77ee1887e5ef43ad91dfa3f31dfa332b30e5f1e7b7bdd8def43a3bf47e621fcb2530fe5894f7e574ccf7e570ccf7e5fdcf7e5b2a4f968c93a197cfbcdfd6c,0xf6f7a1d45cf7632deec25bdf6361d2961b1f6f7bb1b0fa16fb937d0d865bdf5a96f7d5a5bde86a72defa8cb7be992d87cfb6f795b7be812df73477e618efd379,0x3a631c4333c74ce874c3])
def n44d7_4:=F Wd 461 (Y n44w 477 512 [0x46a224e8c5bf2d0c645bf2d0c2441fcb49f2d78d37e5aead37e5ad69f2d38c5f220e586c72f693f477e615a4f96bc69f2d38d37e5a28c8b645bf36efe5ad62b9,0x1e32d3da6f0b4a594de352025385ad6e3284883e3526f1a8091245bc661a2148b8cb4649bc65a42490645bc65a1ec8b78cb43c916f236f6ef8cb3de32b9275a6f,0x45a32d15645c6615a2a48b91b7c16df15f9d1e330c784282b3e32b9e67c65fdd2719697129c65aead391cbbbe337c20ac78cae49ad6e3170e2d271968c938cb3,0xef195cb330f8cae49a4e32bda6f19694729bc650ed37cbde32d28d37e5a444a7195073ac5bd669ef190690122e33d9fe45c39969ab107c65a33c8b8cb4569])
def n44d7_5:=F Wd 461 (Y n44w 477 512 [0x1df969462de32d2ba50922e32d20e45c399534ce4710fe048c97a65df1a61d2e221fcda5c8dbdf8c96f7fc9bde0b6c3bbe1bdbbf7996f6efac6f8726f8732d6b,0x5378cb4af952c8b78cb4a3916f1ab0b1719694122e32d2e253f22e32bda7a45bc650ec5a671a61f0defbe4b7bd665aeac5c65a4a48b8726f8732d27195ed2722,0x2f216f1968d82a52d8e5eca788f0863c39a7c64154a5c68f190569ec5bc57e63c3995378cbfb4de32d926fb38cb3de33d26808b78cb4b09107c6a5548b78415a,0x78c82b3e32bf667c65895190b91b7c17a3c6615af18b78cae19634883f9c69e32d27196bc6b8916f1a7bc65a])
def n44d7_6:=F Wd 461 (Y n44w 477 512 [0x2e8940f8cae7940f8cae194de32b82538cadb94d338d3de0b6c3f9c29f9a59e1bdf7796f7accbfb4e32b5a53533c47782bd30f8cb6542e10e54338d3a5c65a32,0xe9bccf78d369987f3913c6e19f1a6333e1cd3099ef15198f0e4776332f6ec37c3937c3990661f1a4b33de345a5538732bf6503e33d2538caf394e32bbe5391e5,0x87f025772f8b961fb388ef62e3bf092def05a18b1f0e510f8afcc78aecc7872adcc778a84c58f8734f8d3b9987f3933f3693c37bef52def599867bc69c4cf7ac,0xeddf238efc64c4397a59e0b8ef258e5b1fcdaccb])
def n44d7_7:=F Wd 461 (Y n44w 477 512 [0x2198c6deeb678999c39934ce23bc5aa730a699c69bca6f057b852970e530f91e5a])
def n44d7:=(((n44d7_0 ++ n44d7_1) ++ (n44d7_2 ++ n44d7_3)) ++ ((n44d7_4 ++ n44d7_5) ++ (n44d7_6 ++ n44d7_7)))
def n44x7:=(I 256 (I 128 (I 64 (B n44d7_0) (B n44d7_1)) (I 64 (B n44d7_2) (B n44d7_3))) (I 128 (I 64 (B n44d7_4) (B n44d7_5)) (I 64 (B n44d7_6) (B n44d7_7))))
def n44d8_0:=F Wd 461 (Y n44w 477 512 [0x10872d00644671a74be31f0df087478c82b3e32bf667c65895271940a719692729c659f196b5a71969ab4e32d142538cb44194f969e27196a769c68f196956009,0xf1abc69bc6a654a6f1a3bc65a029bc6ad69c6a71a6f1a3bc65ad1a6fd1df969e26f1aa76ab1699c69ef5996937e5a789bc6a5581e45bc65a024898f8cb402917,0x34c994de32d014de32d6b4e32d38d3465a284a6f196b469bf2d3c9d8b7f0621cbe0ccbda52f58e5ea6788efbc4c77ac8ef0863bc15e9ef1b8661f1967bc6b2a4,0x43f9c29f9a59e1bdf7796f7ac6f7843967bc65fdd27196bc69bc65])
def n44d8_1:=F Wd 461 (Y n44w 477 512 [0x349f2d78d37e5a5fca6fcb40537e5a54ca6f97bc65ad69bf2d3569f2d38d37e5a20ca6fcb5a3782de32d6b12c8b786f78439682322d338d3de0b6f690cb53b,0x1d1de320acf78cafd9a4de32ebd18b65ed2f9685f22d97ac7f2d0b645a67d3dfa8b9872f694bd63edef97bc216f79f7a3bf5b167bf477e5929efcb129efcadf9,0x34519107c65a4e32d78d378cb405378cb4a994de32d6b4de32d3569c65a7194245bc65a26c8b78d4449107c68ef190569378cb4c694de32d0120c8b4ce34f7ac,0x3bc6a4048b78d47c9107c68ef190569ab16f1968cf22a5f18f86f843a3c6415a4e32d24e538cb5adc62df9ac7c65])
def n44d8_2:=F Wd 461 (Y n44w 477 512 [0x1af1a4e45bc65a48c8b78cb484916f0872a699c69ef236c3f812f9bbe9f9b4be6ddf97bf3732f79186f7acd1de320acf8cae899ef195c933df95c5349c65af1eb,0x45bc65a5c48b8ca9c65a7b16f0872a699c69ed2e1bdeb34778c82b3de32bf667bc658950116f1a95522de320ad2a645bc65a52c8b7e6d2e32d75620f8cb49c65,0x281f1a3bc64158926f195d329bc6573ca6f195c329bc656fca6f195bb29bc65fda6f196ca85c65a32152f8c7c37c21d1e320ad78c5b4b8cb4cc916f196254c69,0x1d63e330cf78d3799ef1b867b4a587c37bc21c833de34b267bc695ccf78d6c9ef1a4b33de34665503e32bf65378cf49])
def n44d8_3:=F Wd 461 (Y n44w 477 512 [0x197ac7d64778b5cc43f9bbe9e1bdeb10c78728f086c331de2c131de2bf31de10d7263bc54663bc53e63bc53263bc1f71de28931de0ae3bc50263c39a7bc6615a,0x21cbda4637a631f13d3384393791c7782e3beff31ddeccb0e94bddbccb0d8e5b1ed265eec665eec265eddcbdd5ccbdf64bdd14f11da5ef931d63f7a98ed2])
def n44d8:=((n44d8_0 ++ n44d8_1) ++ (n44d8_2 ++ n44d8_3))
def n44x8:=(I 128 (I 64 (B n44d8_0) (B n44d8_1)) (I 64 (B n44d8_2) (B n44d8_3)))
def n44d9:=F Wd 461 (Y n44w 477 512 [0x149c8b78cb5ac5bc65a6ac5c65a718b78cb450916f19688322de32d68c5bdbde32d3c16f19684b22de32d07645bc65a9d8b78d3de32d2ac5bc65a03c8b8cb4009,0x74ce32072f77d32f694bd63edefcdcb7bf27223bd6477843a7bc64154de32bf65378cb12a17196bc62de32d31a45bc65a022de32d2a645bc65a])
def n44x9:=(B n44d9)
def n44d10:=F Wd 461 (Y n44w 477 512 [0x3bc65a])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L : Lo n44R n44T 11:=by
  have f3:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 2) rfl rfl
  have q3 : L n44T 3 n44d3:=(f3 n44d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n44d3.length:=by decide +kernel
  have f4:=S n44cfg (nx:=n44x3) q3 e3 rfl
  have q4 : L n44T 4 n44d4:=(f4 n44d4 (U 512 56 [0x16b45a2893e4f70d35c2a1ba2]) (by decide +kernel))
  have e4 : 13 = n44d4.length:=by decide +kernel
  have f5:=S n44cfg (nx:=n44x4) q4 e4 rfl
  have q5 : L n44T 5 n44d5:=(A (f5 n44d5_0 (U 512 56 [0x35e8e15a40b430808f34ab09a5a468cab88d46924b45a468cab88d46925584d4693558fb362b05028d16af4428d5059148920184fc6130984c26137984c261,0x36130d87b261b1155a37d44f66fa8102ec41b79ecf46c205b8f67baf9b0f67b3d9b0f67a361b0f64c361ef490d8505898937ce9e2ba3489ae1caa359e8d67a,0x26a489a28562489a92492351a28142151a8d202351a40492485028468a0140a140a0f48a48a151a9105348b469351a9247b4902f5da4491ecf69287c38f68d,0x379e84e6f6155f5216379e84e8ad41be190b851349a5a348291a8d42828148d46828d46a34935244d26a49255f26bed250dac135244d14235244d268a11a28,0x1ae]) (by decide +kernel)) (A (f5 n44d5_1 (U 512 56 [0xd3a34984cae2351a8d46a3750831402814e0141318228ae13468c1ae13465a6d10ca6b340504065a5ae1341c4db33ec6811269349a4d452289afb85c2d148a,0x2c27eff7f0b6a898612fe9b4baa451bcde28b30a01c28071302da946ab08041d4902b832261334e8d468c8988dae2351a8dd7570648d26130648d260c8988d,0x85429f2f9070381c0e62859d80e698474f13894491a8d2d1e0f04c261e0f078469e0924c0b6b58a6e07038225aae0cab88da6e798b65b2e9b4bad19a2cc24c,0x1c0e]) (by decide +kernel)) (f5 n44d5_2 (U 512 56 [0x34cec78d56af5278249e11633059e11633059e0f04c46844ddad3b1e35878d61e0988d4fea10828]) (by decide +kernel))))
  have e5 : 151 = n44d5.length:=by decide +kernel
  have f6:=S n44cfg (nx:=n44x5) q5 e5 rfl
  have q6 : L n44T 6 n44d6:=(A (A (f6 n44d6_0 (G 875 n44g (Y n44j 418 1024 [0x1a737022ce05c29d4e73c5ad1160a0534177385ae6b9685cdf0b4369ab4361b4d99cce66db0cd99ad39a33667cf0142daf1694ad98b983cf178f6999b6c85cb1,0x3a27431ad740cc1c1c867435d4154aa552a83ba83433246b81e68b9b4071151c417145d21a1aea26da25a23802a8e10ba22d735d4e5a050bbb05538142c154e,0x90ce83284040a0803bc8341821e43bbc2d05de3110f21e662ef108b0578bbe645f33cc8ba739422ce05ea69c826826ec0a098b5f4b4ae48ea5d71a1ae076b9ae,0x689a012040c6a04d6946ed3600ef68ecdf119b0a1eb17b05cbe0336673667aa66ad1beed769b76bb5daecf28ddaed36ec0e0e21c43fcfa86352ee97707803cd,0x199a9f4ce6680808081346daa671b0d86d769b76bb34a376bb5d902ed7640bb4d726776177d4668d96b54cdf136ed769b76bb5d9f31bb5d9f419b769b765abb,0x574ba1b5dd4660abb055dae974ba40bb0f2ee0ba07171737d0b717a3e50b7f9358d171737ddaed769a2e2ff05c5fe2d087998d86cb4bae620da66361b4cda61,0x68bb7623b12ee8850ba83c682ec1d6f40b8bd0b7f142dc5e8f942dfe50d18d0b79a2f058d385168944d820767050d13770e60418146061050b10f7134420abb,0x33da7b4343367b4d9ed715c5bfa54a656ff7fff7fa995fe7e6b9339a3db54cd705eed36ed76bb424376bb4dbb038b8b9be81b0bd1f2817f9403b463403ad5df8,0x8f61b7b77ebf88a7c374375e8dd2f1ec361ed7637a02666f37ccdc378d8df3b9f637cce1d15f3372662ee0f610fbfdfcfefe7e57f9ad30b93667377176bb4f6,0xdb89f37bbf9b82aefa74e80a5d02815f374a7a744a7a2537694dda53d3e6fd129d7e9f374a7a744a6ae894cd6377dbe716aed3cb88077dbef0361b4ce6636fa,0x9dcee6cee77cc49b24ee7730ee80e6fe66e0da7b39337266e6ff7ebed3d23d978f6ca47b0f61ed1c0fa3d9a3169068f5298dc7560d10dd82aec140af9bcb7f37,0x83cd17e0e0e01c1e6d03120ba05d02dc31a0380732816d40f3c374a4d674a773b9b31fb3bbb6341dca95e770caa1de9492236777a5e773bb4e395379b5493be6,0x122e669694ca26b5a3e0ca1a7171068282a41dd11a1d21a26d13682a4a9a15286ac69921b6b04ef4a4bf64d04af2550957849b257927707070b1f7fff1ecc28,0xb5c333dfbda0d70f3ccac0ccbbb622e30c373d8b132b335f513cf1da15799944dd91a56b46627e36e453efa733313b8b99e65d8117ccf32eb8d2d2f322f99,0x4ab336dc7a1c1c1d222446c85b31276f403838383e573346c0cabf9b2a3b3602afe55a35e2d819315fd136c04765f538d8b37cf20638e34eacbc4ade11])) (by decide +kernel)) (A (f6 n44d6_1 (G 875 n44g (Y n44j 418 1024 [0x176562d6275ac4dae2ab5de071c6b7e45b516b8aa556bb9a7186051b51998b845540274b4aa61c3742713bda0dada0bb0e1988a6ea8702fe27f135438af424,0x5b4116dc88bf3e4e20702ce059c42a69534a9a0ba9a3ee3534fbe15794734682db4116dd08ba72a1870710a71c0b38bba85b4a9a539fa11757de2ea7636e2313,0xaa37c2de0c003a89a88637622dbd13882a2a2f85ddaf85b7822dbf15f0b5f2fa77f0677fc57c70a82eb16ec8f23c3854175e4abf022f257cb4a9a43cb4a9a0b,0x18a9c42a954c57caa5557d5151b6138837222db6116dc08b6c6c54546c6c7045c417005c516c6c6c8ada558ad776bbc56d6ba2f0cf86680d8d2091a7040d36c,0x308adb14c8b4e8aef548b28f173a1018b000ca3ca3c5548155bd11442a8ed50ec55383854174e879f357cfe67be1536954aada5584062e7246d8a552a956101,0x8fedfa0f8f8f8f8f8f8fc382443e3ed07da190aae561312a954aa552ab762da895744caa04cab0338a0ba282e8a0bb55314e1b4aa55a74577c5cecece8046624,0xe576f4bb7a5d5f7e9b61cae699e573510f8f8f8fea730fe61fd51f1f1f1fcc3f99b51cd0df6d055897b5ed4ea2cc3fe47da54d07c7e12d87ce37ce07e5b0b,0x91372395ccd334331c6696d995f17b7db8fe6db8bd5c8991322644dbb4c899b22113703956bc736dee6f988b30feaf4cab942e40edc7c888ae2ae1bc4a2bdb71,0xe6db9bcc6e8a3118d445d160ccd8ba2cc6e1d19d62e1b889c5e23f168bb334582ec8746758b8a862b18f1ba1cae6699a198e334b6cdb7944d51f1f1f1fdbb41f,0x2df088cf31b24db3545451a0d166a2cc6e8a3318d45bd1cab60398de6b9bd16a9ba2a26f0446798d9dfa5151462345442d7c2cd9c1b3bdd9b166e8a885af9bb1,0x2a264e61f7207067a9d7ed76bb5b7db93da1fc89b7700544f32bea8a8771fc883e3fafdaed76b6fb727523f9b6fda247f352b7e2233cc6c937d28a8a351a2a2,0xf69b3b5daed76bb4da4dd24cc4cb75425a85d42262e12c25a844e12c251c37aa12c25a75387096b18c6e10a8993987dc91cda996fb5daed52d2f6bb54b99c11,0x2e20e54efb7d4e6d4edf57b5daed66ed6dfb43ee18e5732be2f31df6fa9cda9cdb71fd5ed76bb5dacddacdda1f31b12224454543b8f9c6a7226a47c7dca11f6c,0xe7663649ba28a6e8a8aa2ab5c51ae2ad4552ae89954aa559624b116242aac4855d136b9aea8ab7199429719b8c2552ab8e3582eac60b8655ac6305d582eac63])) (by decide +kernel)) (f6 n44d6_2 (G 875 n44g (Y n44j 418 1024 [0xf8a0c0724a925c51cae657d533139b6e45987f6fabdaed76b376b6fda1ff070bfc2b122eed88f83c45de66bfc78f1955fe3c49aff1e3c671b6da2a2a2a2a2a2,0x2d588ba268b54634a954301c1ca9a01d6f42de89ae70d0b75bd1e285bade82a68f942dd6f453a01f44e86368a507abbd5ddcb173041ca95e0e1954a17bf740b,0x7ead3d3d369f092bf533372d9b5e6fc922f7544dd29b5f44bcc7ee8750687ee6838b734668b9ae788b2a4a97ed8d54635505aa4d5431fba0a9a151d016a05d31,0x3d296e2a75c4eb0d2d2b5822c888888885b9c3ee23b89ccf4e67a7322f99e94b4bccf8e645f4e64f413a5e8827d27db9a3335f338bbafa572c69666bf9e52af,0x24abc315e139a949740544e941dfb5ea8a8bceeea8bac2bc5af174a4d2934b4ab7256e4ace788bb885cc4ee2a5730696e2a5174b715c42c885d3a9defd5c4f37,0x9da5174b4b4b59d2abca526949ed0fba43cf2941dfb5ea94abc1cefed2afa55e454bf54be2955e134a49ddd1151307a5077ed7aa2a2f3bfd7875c6d369cc4e6,0x126825792a84bb224bb4249b257920e19a1517d054d0bdd41a18da01e96807a5abbd2fb42fa1791502e8329694a926825d31e794a0efdaf54a55e77f6957d2af,0xbbe2f008ed3bfa33c24087818ee8d65e23ec27b770443a040c16240a2d56ee0ccca56f69e4204cc98c545f4152beaee0f5775ea8a9e28b4f8f1d3d2ec0fb577,0xd6cbaba8907f8e09f9ff3fda4fcf16dfe7e7e1fddc1d786fdede5b73901df1770503e7d1409a5dd2efe62e7433a021364914764078055f26a680d1de1315f26,0xd326d8cdb11eba448eb9cd62351c780643603aeb3e7ace4d7577c75c765f2ea321bb83c222dd91e0b778644fb5e3afbf59f7f95bf5a56fffca1f95bf77465bbb,0x68076035d4a541f7f3faeaf18f5cd98cb7bfdfeff7ef10f5cc06ffddb2196e56ff7fbfeb1bfdfd02e0e0ef2083bc42f18d0c694a94ad0b7328a7f28a680d15f,0xef7d38b9d28f1617e45732e2bbe2b98b9cf90c5856dce732e2bbe2b905c36d86736c22b699164b598fd8fc4f66000707790686341c1c1d222440796e5bd5d5d5,0x6f77b87c6191bd8bd3179e1e19a814fe4da62e6f9a80b5389a349c52da4ed27972da54d2a68d2a695349ea9ea9e5f5de7ebbcfd779faef3b4ebbcb68d2734d3,0x5e518685dc140bb8b0e6204004d4f83c5a0090208885b51a64125cfbe39bdc4233d39ded73100ded7b3683af25d39e9cf2e0d1a425b490481a7c913e9be9bcb,0x197e7cf9f3e6784b8b69e2da5c5b4b8b69716d2e2da5c5b4b8b6f8db8a00bd3269e5d388929cd40a7f26fcf945337efa9ccfe36c2809539e9ce4d229dd9f3140,0x22f4c5f256b98bbad9dd1cf11a21bb5d2e974815ef7d776bb77faecd351a6a972e5cb])) (by decide +kernel)))) (A (f6 n44d6_3 (G 875 n44g (Y n44j 418 1024 [0x65cb8254d2a697c3b7b60d1a41a41a41a34a9a54d25b49da4bd533cb693cb6903b3b3ba8ececedde1a7f1b8140a6812d1f539e9cf2c9a5d396fb08b8d6262e3,0xcb2697f12974da5385387cf320f8d2797f27964c9534a9fc48eef74da5385357fe37228120f8d25d39e9fc9e5934bf89530892e1e5a5381df9903490349e5ea9,0xc794f673c672569ece71153469534a9a54d1a481a481a427972e5b4904f206954f2cbdf397be769209e40d272f797be72f797be9b4a70f8dd0a0483e34974e7,0x17e066ea2537f862bf82f00d3f8de8a023ea73934ba72d7c2ddf132ed7480ba0f21b3d985b2faed7d76dd8fc5b53a04e6916ec0623f234e5a16ec1638f23c174e,0x335029d1e286c8b9cbea7f1cc577c585a711253aa0215aad6f82d56b7bec23f1ac926949b010d383fa22e0117eeb305cd549a317356ab5bc58fc0b9a2e68b18b,0xc5495f57c526363dc3020bd63028be62777b7cc6796d8e4220446c92b9830677bc69bda34da363cc30208383bd83440c3439a37d400eb5478a1cd00e2ff286c,0x451dc8a3b91477228ee451dc8a38383953415347ca05346fa85aa29d1e2814773436b6be4315b62be4314761d8efcfcfe62997048eea3b6dcecece971678aef,0x16358d7d467a6931ae42204414844a73fc1da99df9dbadba9704be24774dc8447b69ecc43f60efdbf60efdbd42f38c0e3018cd079df419bb89740a3ef8a97229,0xd373161628b66b9f103385b9d28f17385b2e28b62bbe28b7e79d9b9824774d2f90a705899078b49da8db160e18a2da7160d18a2d6d8ad778b4e2f0ce2abeaffc,0x41702e18a3cf060cd57d5fd9eccc6c6c6c403bbda04f2db276c721102236391da9fcf3b75f27264a9fc48eef7f3e6753f8fd8c516933be28b7e19173a111ce,0x316b67623b11b0c40406c6c57d00c57d0367b36c6c320f1400f2081768176817616cd8636360401055070d5068bd235bd0231b46352d2d5650a143a4851982e,0xcecd24120681c761d068d20d2a6953469206920693b4692f54cf2da48279034824d1a24767676d2409481a1d9dcd733a111ada2e75db6c5838575173a116b6,0xbd328bae73c3b65995532d7526a6911e270f865eddfedd7526a6111ede3479a54d2a68d1e69209b0734fb4383a6cd03a7900741268d0ef77])) (by decide +kernel)) (A (f6 n44d6_4 (G 875 n44g (Y n44j 418 1024 [0x4ccae69fcc779fd4cfcfcfe6d5ff9bfe64620de8f64624ce2319ed0f09e7b4a9a54d1a1e7ced1a4e79f3b4904f2069049a343b3cf692090343b3bcb328ba9353,0x72b575a714e269fcabff1b455e714e2744aa7e5b157ebb9572ae55ff9571b5ff52d0ab957e951572ae665736b9897a53da9c794f4a7b36abd98c31ed7524df2,0x61611b4835135bd03542a35a4a6f0a08c3f140ded7b3311989db50d374d4f0f8cb9708507b694de1b1854a19185bdaf6bdaf61b5aed1a5ec4c43f7eb69bad2e,0x3bf86fb469866c049110ad078d28a6929ed7b9c538a7da7f2affe5b7febbff9f9f9f9f9f9c538bfea7fb4e9fea9f9e48b75badf5488b75beff5d5e91ac715762,0x4989bfd371fd792b2efe7f7e545032a13cadf8fca1f95fe54f216df8fc37fb3e8a06f6bd96dfe9bded7b6fe7e795ff7f3fbf692b7fbf9f7fff7e3f3c85a50ff4,0x66733dfcce673fbfdfeff7f3391ff0fbfbb5924ff2a67afbfdfefffeff7e3ef28c85a50febca80dd5dc3290bbcce7846c2ef0199048e308bfc17aa49ac49e1b1,0x3aca68f481efb658130272ddf04d4d888569c5a809135b85a71690249e211df3935e51874729dfe539650f8dd4a8e0644a4bfcadf8fca848642dbf1f8e05a357,0xebae6d5f9cbaf6fe1775be6d1a1f5480d32034ff94d2796c772da51f29a48240d0f9e2311b7653e8dd3d3691f53c81bde9f3c81a3f56a1c1dfe5347a5b3d3b4a,0x17ee1816a462718985fba85fcc5d3a9d0e0910b222217a9d4ea6e2b8a57bcadfffb8ae29fdfeff7efb0a53120c875e2fc38e22f4c5eab30618afea2c9daea7ed,0x67ff2e96dfd2ff2a7e534ff209f69bfa9a7f9fdfc3cefc70799e52d2a5b4a4a56fda4a906fffcfca9f94fb88b7ec5caa5fb7efe6fdbf74e7edfbf9fcc5bf74e,0x19d9092d9e95aca7a40f34d43bed0ef33fe657f69096c77be9425b4251f2b52d2171901a641aed3cf93c6d6b9ff31fa820820a56b29ec79fc7b3f36959f1c1f3,0xfce5345a534952da5252b7ff395a994d0d32a41bfff2a7e54fabeafffc3e1e7c224fabeafcfcfefe7e7d1d3ed3fd53e5ef9ff9cfc27e13f3f3fe47e12bfa1377,0x1a9a349034903495f254bff3b4fe97f4bfca9f953b4ff3c83fc3798f8f8f8f29e943f0ffae3d99ff32e69fe5b7f4bfca9f95e7fea7fb434ff907f84fc37fbf9f,0x5a5df49c4d2a6976ba5d74bbe976767704b299594caca656532a583f2c1f3b3b9594e532a7ff3ff4bfe53fe54fca9c7ffcbfe76d29c12a72a9caa72a9ca69534,0x8b5fa9d4b4aaeda34aa715576d1a5538aa68d2a9c4d1a4e29c4ba9c5f7d4d2a])) (by decide +kernel)) (f6 n44d6_5 (Y n44h 418 1024 [0x14369054f5ddbbb0e1c64a1b3c30309bbb77632464870eeedddb9c3250da477703bbb7761dbbd3876ef54bf1115c19e8ba35a33d16448e752e33d16c3b4e1dbb,0x43d3d8bc87e7143e287c50f0e46287c5bd87a7b9e43d3c1c3d3d8ad54461114c07f078314b070eeec3b77ad39c1dbb91ce0eeedf98a5930eeeccf21b6b4e719e,0x1fb1b5ee8df6230c308c30d4d3cf23e5fea3b8bcd7d9b3fafffb31fa8c630fc66ff1bff5ebc5d75f675fadffdaf66ff67ecdfa80f4f0789153d4f73cd3d4f07,0xb7716c4630353d23bb8ae239ff8a3263158c3c3d34d34d34d33fd1864c6e8fffffffaf5febff1b5fccfec73ec34651fff33f90864c62bffffff9a6f9b3d81fb8,0x6919d4c050e438ca063187ffff00c44886d2861821861af630c10c35ee9a600839b69436ba46a46086a635235230430c6269a74ad2a3586ee2e88ce06d2a348,0x42749ad6b5ad6b58222f898ffb5ed3e13a4d6bfecebfe4a257f8c4affd74f399d6e509b2a13caecaa13753d4b34ba9812d3969509d2e65da739cecae509bb2e5,0x3ff8bfe762463ffc51d6bf5afb366cfc6be105378c17ff3cf901378dcff88bc6ff82e004a3fed7b37e2c6f1fecebff0540193ff09ff6ffad59b3ff8261f89cd5,0x1f2cbfabf9e7cbffffe79f203fc6e7ff3eb383fce09bf14f8f5ffab3f857d9fb3ffa96a72eb52eb551076b5856b5ad6a5a9cbff2ebea20eb3f857d9fb3fcebb1,0xf995c1d1950b40506c3942b0173fb3a9814da368381a3280836ed00db7f370a446d0db6db6db6db701f9c1378c2bc6ffff2d4f5165d5555cf35175aab516a7,0x8c304142301600104e4e4e5f6ef4b7c78421a54d2153a690a9d348c30c32897707c390dca378]) (by decide +kernel)))))
  have e6 : 374 = n44d6.length:=by decide +kernel
  have f7:=S n44cfg (nx:=n44x6) q6 e6 rfl
  have q7 : L n44T 7 n44d7:=(A (A (A (f7 n44d7_0 (G 875 n44g (Y n44j 418 1024 [0x3419418f90d0b75bd1410a1cd1b38986832807d13a0d128a507963442d188382af070caa50be140bf00e0e0e0e4d0499418ee8d042832825e01a0c241e251a0c,0x689b402828282990a0ca150c3151f513153c8b5454545432831522717504c3283280705a01d6f42de89ad28d0b75bd1e285bade8076f46817a01e6d13680505,0xf8f133373336bcde048be96e6e6e001a537edcdcdfb6937140fae490daf321435234426838b690668b9ad308b0505831aa8c6aa0b549aa80a0b434e34350344d,0xf33cccae67a4ae9d35fa209d2fd12961d3533eea413f7413ff148a09f4fed20ccd7cce2eebe95a21a599afe794abfead3d3d369f092bf436fae9b4f8fab4d2af,0x1a5a580b495a53a44745d2bcdd04de6f4b150baa2f3779bd2b4a20a7711290502929e6415cc8be64154b4bccf8e64582b994a5290502b99d533ea9e6799947ca,0x5a61160a173130552b4634b71528ba5055c42c885d3a9defd028140a22480ae65ab117ccb5434b4bcc8b22e64888b99b8a96e2a5174a2e952569525696031495,0x6241cd4bb7a5a58b85ea95a7151307a50782f54545e77faf0d50da6d3688f4f4f54a4d2934b4aaf15e42c30a8abc57862bc2619185055e13c254f4f5168bd2bc,0x34194b4b4134120e0e0f4a4d04edf6e0f180d14ad40f3ca50782f54a55e0e77f6957d2af22a5faa5f14b59bd3d3d52bd5292f54a4bd7b4a666261f1cd4a4d2e6,0x7d057aa015e97bd12f44af25793be4d04af255090c86498744324f0951b7a25e898c45e83277070cd0a8be805a17b523431b403d2d00f4bbf4bed0be85e4540b,0x1ff2a81707076b841dac16b468344295295a16e0f0a01c1e7a26d1d731b4194191b8d0b7a0850e68d9c863419418a8be8055fbe0fbebd5153c5169f1e3a7a5ab1,0x3bf9fdfc7a32bfcfefea95fe57bcaff228caff29ac1eb980dfeffdda2196f7fbfdfad286ce6fdc61bb6ff7ebe54412b7fbf9f59f4affbf9f95fe57bcacb220ca,0x6821472a3948e3419403b01aea52a0fbfa1e053447b5a1ea35d42c70b1f2d72148c2f63b5a3d77beff7feed18cb7bfdfefd6940a056fe7d53bfdff33292995bf,0xfca3662f403cf83eb3fa82b93f25fee058e4ffa09ffacfcfcfcfcfe5ff941c1dae1a0d1280707acc1e580f2dcb60e0e0e0b0070c8400f0a2ee8f68328328d7d7,0x687c480e0e0fbdf40bd00eb7a0df44e6e21b8943db44f44f288d13d04e69a270717a01c5c5e89a6500edf8d00eb7a01f700ee08cd07f1402d0931b40bd1f2817,0x11747d345d1f29f0bca628f91f5d85eec2f35b31df6f85e68bcfb85a5a803cddc50b75bd02e2e6f9b2eed36ed35ccd49ca1df3db2e561df6fa5c1df500e0a0fbe,0x1d522e2ed608bccc6cd20cd6e046d346c2e2f366735b61df4b5a5a1b0d86cda88b8bdd9b419b766dc46d769ad78dd9c516c86ec8fa662e8fa662e2e8f85e5b117,0x5ad117b8814d30b4a2dd882ae2050b8b887972e5a3e972e5cb054f2c5c5f54cbd532f54cfaa67d532c5e58bce2f38bcc8338b8bcb17962e94b17d89e58bea917,0x342d03ad51e2848168720eb7734399ec681483b9a367410d0e68a0481c1c5e807075bd00f3443d0b5478a0168498da043d08081402d0e68d9cf234087a282a17,0x1078506500a0ed80d0de0d1341e76d066ee25d0b54028a64b250514c964a29a1cd02914cfa2e45340a68319e845341d9db992838382d00b40383b62340bd00fbe,0x67171790ee45dc8b8b8ba4299dc8b8b8becc5f67f05c5fe43c83c0ed8d6356f42de86d467df6f8d11c8ba42e90b8bb9148a68517229d9d122c6b9d98a4ec530,0x179f4289744f470d0b7a09c5c1e02e2f3443ade85bd08f85e68b8b8bcd37ce2e2e96f85c5f6262e2ff05c5fe0b83c05e02e2ec6b1ab7a16f437222f345c5e717,0x10717a01c5c1c1da9107076e8689a0f3d139940b8badaa18da08662f73ea16e2e0fb317a3e50b7f80e2e0edf0994038383b803403cda01e6ef9a944e6fa16ef3e,0x841b30836705bade0b7316e0ab75badc156e0b3add6f3b6e33cb960b3add6f2c14532592828a64b2514addcadf6629d9d2c2e766e766b772b7d99d9decdcece8,0x4ca0141c160d708399005050705bb3214380345db702d98dd8876ec6ec2d814c050505831a1031a105d841761019b3a0168d9990a0ca366619b3a684cd9f9bb,0x64bee0e2c3cf1650b7f75bd0b1e2c166fbd43d47486685e995beb456dbba989329905728724bbbc29008085235ce5a09ce72d3e3f6b95f95c9bca7795237e505,0xbd43d13ca825792bc9789a50b52604d04af277c978c26a91c7e121fde8ee61dd6a347a03344b60eb73e89c1e7161e2ca16eb7a015c83c9715a3d0b75bd125,0x21006420fabbf6b3acfa29f74d7f7a6bfbd16eb75bebbeb75b92f6fd6ef64854eda921baeba858f96f27b2d642f639905f418be95ea132f52bc104104ddd5c41,0x66728f95eda6201b441335ff52a672beae2f7ea67ecce6733afc7d99caf33cbeccfc0d86cd988dbd882201b7bd3de9e8dbd1b567ed67d3a7a3607f600fe82c3d,0x1f64de6733dffbca5a5392aed2b7f3399caf795eca5e3695104adfeff7fbfdfcfefec0195fe57bcacb608caff2a7e57f99ccf7fef4ccd7efdc6bc6ed33bb0d9c,0x1cb618ff95d395e266f2faf13cbbf7085c31bb39761b4f671b619ecb4a5a56fe205f105a7a5c815f33f6672bd95f4e688f6f5abfb26f9657937937937b087d937,0x620acf5e20d7ace20d7d7d76bc6ece5d9c71724fa549f4a72549f4af7a5c91e9407da52f93e95f529cd1f650dbd727f6574cab4ca1ed947b65732dd9c94f13,0xc40361b3702361b0d86c36ace208806d59cb759cceb31b566361b0da208806deccfd7207d1b0dbd72446de82ba7496e208814fa2088267104ce2053e882633,0x7ede12195e89cb129395ba1635ca3ae732648564a3a65ba17a03ec99c8dda1e8542bdded7dd32997bdf2d195ccbef0a95d6fb7dd7e5f73795695fdfa1b0da20,0x7c7320ae6657495d3a6bf4413fa2209ffe9fe1d3533ee060b72831cde50f4285eb456d1a8d6eea44f50f44f2a097095f0a25e933a930cb4657328b8544b96cd1,0x7de52d28152b54cadfdc5714a710657320a9494cadfeff7fbfdfcfcadfff95ef2bfda432bfca9fdfc257fb881494f320a4a5294a415aa754f3328f94f37e6799,0xdc559ddd660a72c415d0149482929055df4bbe976ba5d0dba74e894a53f444a529e894f44a6ed29bb4a7a567d129d7e959a530bbe894fdfd3a5da53715c5bf,0x26cc321a8e0f4cff5b95aca08c592153b6a4bcb77b594f7bbd2b5bb05e9fc7cb7265bb85ec7053cdc140abb4a52905029bb1bb055d8281559a529482ab396eb3,0xdfe2f63f27b2e0221058f64c82fa0c5eb51a3afc52fa1e89e5412bc95e4fb92b12be8b4f8f1eebd65e2c27c13ee4d04af27dc9c512793ee4fb937e8bd7b9dcf,0x4aeef5192846eefad6dcc179e9e2793cb7d67eb72b5dfbdafbca7b5c085ec7c997051082c7b2de8da23d464a1e854edabd5a23c4bdabd3c486d6e56b2b5d75,0xfbd0f63d1fe8d68637e9abc9be595e4de8937c18685bd0547773424e500b438df8d06880f9321e0ef720725ea8268256f40410b285bfbe5a32fbd07d0b73dbe1,0xbd43c2ef0bbd406680c83ade85bd0f50b778208209c617b5310410a7fb9a3fb9fe963b9ff838e3b9a3fb95bff3bffab9a1272805a1c07c9935a09a09f685f42f,0x1874c5068212571231c93e7a4f9e8549f56fa433d280fb2664f9e9b7ff4272f429cb9eeb36ad855bfee72b9cae654a14e72e1238ee57e5726f29de5928382b917,0x57c2895b5a2b68d46fbbdafbbc99789f7cb465732fbc2a575bedf7272fb9395695c1c1fc038386680801c1688380345d83d660ee60d00fed00feeffd74e94428,0x2641c818e2c1a8d0dadf499d280fb267256eb75b72b6e7bbdafbbc994cfbe5f7cae65f7854aeb7dbeebf2fb9bcab4aee088d9ca06ce64c90ac943d1236a09709,0x1a9e16dec996a785b7812eb4dce1a667c9a81b3f9351f539b4fe4d37c2fc7336152a7f3e0bb9c3227fdd7d67f59f11c9f14ff702c727ff227feb3f3f3f3f97fe5,0xbd2f2604d04af2459244444c3c2444f09036f44bd137dbd111df3b28c6e2eb713ca3451855dfba4bbb71231b186078ec0c08539d71d8180488c76a095ed75d75,0x77f91a90d6f7aeb43d43c62d5d21d42c70b1f2de41278f63ba222d7d1d2abe00f05f4e5fd342f874efda7c74f4917a3123d50f4bc97a5e4bd12f44bd2f7a27d,0x350b5fc0417d42ea113a85afe0380e0380f10dc5afa85afe017f00bfc0b5e2c73a79f00f379bcde73af031f0038684633d8e7437983b01aea3801c2c7])) (by decide +kernel)) (f7 n44d7_1 (G 875 n44g (Y n44j 418 1024 [0x867c5169f1e3a7a5d51f4c268257921925d6173c4987c5d712784364af7a24a97aa26d152f4bde898c4432f4bde898b45e9e898b85e9e89e97a27a5e8931e89,0xc1de1cc6d78c66db4ed8b463032aa2dd8bb4ef45da471f0bb22ed0b442ec0c0c81ef7e510daf25a45e0f6bf2aec0990cd4b582e5e3a82c6afa26d2f301cc5e19,0x73898a4a3b2ef5fc32ee8eab44d1d977afebfafebfcbbc344fe68ecbbd7f5fd7f5fe5ddd91cae55db118c7100d7f59ec70deb18c631fcfabf18c6318c631e54c,0x116b54eaca71c0b3816ecbbac175bc635d60bacac3213022002e0092069d667689c5a19c1b62ede2cb0c7705da17787cc5db8abbf3832a99d08aeca2cececece,0xbca22e0dada706797b05eb180b3880b81c79f27103816702ce0e0e0e0e21536d4db5368b6da9b6070da8e6dc6f0470b76154ab4e78456859c18a82d520702e03,0x33cc43ec9b06b5d7905e61f03ce2d20cce6ad3c23356a0713550c549a71e66d635a17356bc4d84d382934a1c2d49ad2d2d2df5c9c9cdf2db536f96d6d16f208b,0x35d4a8bac5bb39a7a05a61a753a68b7a866c0e05aa18a82ce3c8bac74e5aa72ed38e059c0b765dae8b7a445d62eb9b445bdc35ae8b5d5d694609e255662329a,0x13202fcf93881c0b389a70707070710aa82aa0aa826d04da081c5023a801bc11c2dd91c4ad6ab5bc59c18a9355207136b1ade2e68b1f8173459c4d38ac635bd6f,0x1ace0c549aa90389b58d6f78866bda2b55adef488fc6d9c4d3829367411758ccdeb1ce63356fac666e66f5f9a0aa8213682805cd17345c28280e3c9c3f03038,0x1db381dc031d3035d3035dc1701edb50228b628b62e70ac5ce16c516c531ef18a2d16e73be28b45b16911322d3734f3b3a8b1f9173a78b390c515158b53e22c33,0xbec255ac6551b50354d17345ad0afb671b67050a0c74c0d74c0d631ce630ba17589f41d3eac67b38a950c547cc4e2aba7d58c6369c6a9ab42e68b15ca14db38,0x8b389a71018c6318e7411f449019c18a93552070b559ede517e44aa559a2d696969ea19be0a1c4d385a2fad2df5ad17cbf3607152a18a8fb89c554ab58cab62,0xade62a2a7ceb1adeec9aec54545454afba28a85151d8a93552aa318c631bc66f19d6319ece20fd8c0e2aa319c3a222e6c0e2b1ade2e68b3838383815cf671038,0x18b07618a8a8f80bb219d07985d8fc8bb1515151505456004d5009aa3b151d8a8fd09914c548a2a2b15f418afb0c576457c4628a8a8a8a8c7f3543152a3063,0x4aa553d954aad48b5cd75455acaa55ade712a955e812ab5cd7156201aca56520552af9290295505d58c170c17560bab182eac175631f1a38aa917cf932115fc1,0xc17d6562ff0bb95caf3cacacdf12b24926557bfa2bf352faaf2af199e11caeddd81dbd2fd7d66f6e6e6f31bcde2011f76f4babf5f5b7f4aa552a956a2a955fc1,0x2a8995faacfaf1958184e549f2a8901f575f5958bfc53657a9d4acea0bea7509ea1359594ecae572b95acace7995a75656657c656066572b95f395f395ac795,0x9398986de19abccbf31c2ff14d98979e6dbd2eaf53a9d4ea6dc9ea122eb05bb3dfaf02ce03248b26a381701f575e7070bfc530bea752efa82fa9d427a848bac,0x3989ac978c5fd1544aafefd7822cc61355c986654480f32f38389d665e4d312bfa8459ba9d4cdf13ea753a9b7f7a9b716ecfa16af2aafc3c4395dbd2edfc6dcc,0xf6d0f9c6f9c0ff6d0b1fdbd13fc23f2883e3f55c7e5114dc7c7c7c7c7c7c7c7db47db47c7c7b7af352e6afdf198c273130dbd79abccbf31c2ff14de36f5ead63,0xf8f1e3c7879472b99b734331c66edaccaf8bdbedc7f36dc7efbdbede1b7a281447f36df547c7c7c7f6eda3fb71f79055897b5ed4ecc3f987fc8fb6d4da3e3f0,0x1761ba2a2a5b4545454449b2496af79c5ff1a5dbd2f3503deff89abd5891777647c1e22ef335fe3c78caaff1e7c18678f3e07e3f2ff1118aff0babfc78935fcc4,0x34b9b6f4be29acf1aee6116ec6a845fb533cf04d74d4d5dca22dd82fda99e78b945e618bb9b1f7685ff1b9bd151663745149288c8514443168855df441954a2,0x444ddb1e69757662771437b8a1bd3975757e572abfcc37e8ccc321bf918bafc8b5ebababfc566561b889aeaed466bac4921bc0430deb86ebee7186f048af16ec,0x45d3122d75e81a5cd4be0aeab7488b5d9f62273139f7f5d395e9f33ec96784c378554f6bd75757f8ea6569a9976985d3535353574c4dd030de9895d5da7437,0xcfb221f8ea11110ba6a6a6589d353535359e3ed3574c491122d745bb1ab117f5d22fa6a38164b3c2459c4062d79c1c2ff1d4174d4d774c2e9a9a9a9aba626ea1,0x9da8ec352745ea4eea4eea4e8fea752747f53a93a2ceea6eb1223a7752f50e5525736df6fb7dbd2c023988bc66a5d5fafacde913d23010cfbaae92b4bed2fbb7,0x6a3b0d49ddfd49dd49dd49d3ba9b4c4eea5eb117017d2be7e7e69de47ea1750fc05c07f7c5ef8fc05bfc23e442e0511f221701750ba75387cc177d910bf22fef,0x116bce0e17f8cc4afa6a6a6c95a6a6a6a6a6b906e31a6a6a6248ae21a6245bb2976fb7a5f19a9ae11aee617b061e7a57cfcfccb3cfcfccb20ff0a4ac08245f79d,0x1aaf9a0316bce0e3c139a9b312be98885d3535577653534794d740c794d4d7508ba6a6b9469ae61a6f69bda6174cf68c0c33ee081faf10cd3ec96784c0e39a03,0x19ff9b7af11997f9ec9bcb7a8e53767c3cea113ae389e3c0fc78f10dd799578f3e07e2abe3c78caaf86fe3c3ce39278f1e3c3dc3048cfbaaff5e219a7d92cf09,0x130c36be5f2fa6d2f8dc1c22cdc1626e0c1364545078d11151426344f78af9d921b5f2fa897c6c59b5f1b5f1be86e8a8b0666e8a88efc8daf97d453b9a29964a2,0xaf8187c0fc78f1010f8954bf6bfc3cc3922ff17b0f8f1e1f0116be173697c63b8306898bea72f8d8b362cd8b362cd910b8404d8b362cd8b362cd8b3701674d8b,0x88ccdc266cc24d930909ba28a6e06d50dbbcde637040d141e345168aab9def91a2a2d44a2a2bdc4dd1126c9f0f3a84675b0cd7f832af1e7c0fc557c78f195,0x13b9324e4d8d9cbb4d9da6ced366dfb4d9b7ed0fe0cf53913523e3fae3fda1f1fed72e4d8d9da7216ce7b5dac007ff6963fb5feff17bb4b1fda7bb5dac709f11,0x4686b8663434354a4d2934b4bfbf0af52898c7707efde7e6654a275518eab702ffdf97f8513aabd3efdf97f886ebe1b8c75c93ba79e557e56b7c85b35cc6c6c,0x9237d0544ea84f3a13aa13cd9d077aa2a3bceeaf20b13744ec36ec1a1a6bb8d0d0d6627313b77cc544e131ace84ea84e9738c77aa2a3bceeaf20a13744ec36ec,0x1259e130d8edc6f33838f169e9f1997d356318c64c2ec446b24638686b84b50baaab8beae33de6a896784d57dbf579d0de67070bc645553978b5e2eb18c6326b,0x23e443e60f8647db20011f86dcec082748a0011f22dbc0624444d8d8d9369b3b50e8867b50c0c2e39a1f1cdda8586151cd120e6ed0ff687fb55d8a1c1acf79aa,0x17d44c6c326d366677c73199b2b99b0cccee8e630ccc19ca86733618666])) (by decide +kernel))) (A (f7 n44d7_2 (G 875 n44g (Y n44j 418 1024 [0x15ffbf2fab2a31e57f7ef1cf2aac553fbf2fcaaf86fe0632e49dd656bcaaf1ceaf611e63bedde6f338ccbeadbedebcdb7a5ccbf32f17985e6af5463273135e6,0x92359891abe05f61cac27b724689cdb78b9a1995333bf6f1731df341826f31b765162a3986b6faa343435986b312359891abdc7f7e15fcfcccab2b5518eab95,0x99457dd111663644447bced47606ceef9b3b447688e9d367731ba2a27dc72b09e6dbc5cc66654ccef84f6f1731df342226f31b765162a3986b5468686b30d66,0x1a2f137c1995f1e7c0fc795fe3c6572b95caaff159e3c78f1e32abfc17d78f89e3c78f0fc0c3cf4ac0dd46e06f7cdc3355f3cd0cdbf9a1e731ba8dc0def9b81b,0xd573755cc1a2651c6a28d3bc91a779234344e2a23449b1a26f91364bf2395366126c93a6e8a29b81b5436ef3799de1cc6f351420345454598dd16ad151126c9,0x9b54a21536efce36db9a8a1c1a2a2a28a6f7e8a889364c537454514ee6064eeef7e8409e74da77c275123448d199c63bc3219779b223b9151453661b0c9b779b,0x8d123598936344df426c9cc77dbede286732a6dc5733bdfc18b95cedbedf6f1736fede0d13798dbb2298ff8e68b9a293989d5cececc6cc24d931089ba2a28a19,0x15e39d3cde73af039d3cde73af114ef0df3bbbdfb186774abbe109ede2e6866dfccef36447722a28a6e06f7cdbbcde6364434771a3bcc48351469de48d3bc91a,0x60e1a28a6dd86d50dbbcdbb0dbb068ee3477151a8a2a34ef1a246893649b26ba2b12f36bc73a79fccdc4426eaac6f328517da4dda4dcea75e3c5a6d359b9d1b,0x1a2d3e3c74f4c523ebd13d3d2f449524d04af24a9262b15895a5b25e89c8cc92a497a256364af7a2629df7d50eeef31533855df542756fe76fbbd5151de6c3277,0x1f48bd8a8488cbeca930a90c864a98b05d018bc5d313af5e9144c254afa0a95e60398bca92a57f84943d1254d0f44952bde892a57bd1254adde892a56ef44af,0x15aafd921023213214c5e5e1303b01aeac683efe7f5d68796d31bac8c2c6ea66b43d43daebcb1e27130a9326d152644a318098548643254fa45e99e867d2a6281,0x39c646c3198c7031686652a52b145be62fc845cece9e2cea3164488a64238140a62edb44d1a8b5a3032ab309a9e631f6556446631a0b583190c0c81eca26a7,0xeedcb3eb3a8c0c22b76ee87dc3031a3aa8e46aaa8c67b6b87e68e18e34140408d47cf9f9f5652baffca07929029018c6318eaa31cec23e36b3db6c5f9173a391,0xb35264b7a7d57558cc763376863a159f65ba962036edc192951862e276515bb744031bb742eed8cdd91eba440caad479046475d5d8b50de7b7232190ec0ebee,0x75bdebaea5eaa6dad4f4ab5875314a9ffeb770ffd6351d796e0647835d56eeb65d5d5a23775d55db1eba065566135670cf680cee5563418e865bd781903deff4,0x7fd4d3fc3fefff953f2aa69fcd320c39ff7c11c94ab7852a91d2bccad4b4aa554d3532a7ff54ab547fcf2be6d2baea383e61041052b594f63cfe3858f6727df0,0x4cd751c0ee0c7e3ac803aeb53d96d9c8be5f3d3672f6b327b93c62d6f21d66d675bec72ea8e68d11cd2a79f094b6fcadf5a534a9a54d1a481a481a4a3e547630,0x463e790fd7264cb7e61b935d75c87be1ae1633b212ceb327aa7b5d6371913f9350dc777475e53d563ca7a3d194f646c6cd707173a998e66bda7b93daeb1b0ada,0x70e7d5bcf9bde6c8ed53d50ecf18b53167162cdf76e295ced6937cb14c615b8906dd1468a30c0c67163759beedd0ce786036ca2bbbe776fdf24ddba28d14618,0x6b68b7e0c58e0646b565a163bbc3afac80396eeb89ff0dd75d78926a8e1d8764707590eb21d643ac8ed50ed50ec3b6dd0edb743b590e0ecb71f1f1f1f1f2dc7,0xcfe1e7ddf1d79faa7e7e7e5cd8d93f840b99f9f31e9f9763f6bff2ff8e167674723168679d06d8b9dabab1659af1f8c743afe62e76ac5d5d51586706420ce845,0xb1a0eb698d33ddea0c7bdc32f067ddea1e01a2471075bd0b7a1ea16ef0410414882f6b228bc10467fa3fb1bfc33fc370f8f47f5be1f1e6dfe42190b4fcf9f2e,0x2aed455df3f259f1a7c627fc527f8c139c357c40839f395d5d656b364fb366cfcecadb6ff67fd9db1ef859b3860a566cd9b21b66cd9a9eb26ecd567feb66431,0xdd879f2321a6f08a0743fc17a73a3ef9f3e4bc32a0d326974e797520a6a6f81af1bb4dbb4ddc2d1dcd72299a9426f826ee1696968dfbe29bece9f9fce9fd599,0x62d39e9cee34c99df14569a404e98bd31768ceb98e6a61193ac17775b20202eab2ed748176ba0f0cd9ddece01e5dd60eefcddd635d17eed75be2565dd62e83c,0x19e5a6a1675379f4df4de5deef7570d5837bf90018bd39bf1cd3f897c80403e402013d39b4c9bd88529cc5348a53f9f33a9c5a7f24918a2bf3e1917e528317e7c,0xb6c1b60dadb536d4db3b6b6cf2e5b6cb6d49b5b527276da77524db328decececee076767751d9d9d9d9dded7b3c83af29cf4e7836b6c25b687c1f36fc859e551,0x934bf89530892e9b6d385387cf21f7c6d9fe4ff3e7c9a067a7f0992a6953f891ddefe43cb6d381df90f9b43e6d972e4ae64b330decee09534a9a5f0ee0dadb0,0xd3109552608c631c9c35b60352d1dd4e453258a555d3e18c63938771be15ca14aee01096da54db69c29abff1e51400fbe36d39e9fc9e2ef9f12f9f26919e9fc,0x46318f7dbe197e318d23b9f84eeb4abbd9d9dd7dd1d9dd695676767677549a2318ee0adb11a9692a756cdceccaf7d3aae9f0c6318e017057b8df0ae50a577008,0x8c72d352c63df6e258c7bedf0c6318c6318e5cb15cbf972d6bd83f617edb0b9d9c2b2e2c124ce9e06162d3734f3b3b3b5eff917385b9cef8b0b152858a318c63,0x19a8fb70b509b54ddc2d2d39dc7c37cddc25352b1466dee6ebca7369efa57147dbe850504ddc500fb1f741f3627b837cddc25352b1066dedb214d2536b519bb8,0x30a9a6d467dc24e673b9a9144d4d5a935a6d06ed36ed3770b4b47735c8a66a5555bf715ad56b5e26ee129a9149b7b9baf1354e6d3])) (by decide +kernel)) (f7 n44d7_3 (G 875 n44g (Y n44j 418 1024 [0x66cb228f85e68bcd179a2f352dc1936921df2d6cf67345c5cdf36166b99ae6c619b0ae6581f03ce22ff05f9a3dd76302935b61aa92182dee780a428bfc17bd94,0x1854aaa7b972620449ce81273ad5eef652b51bdcb8cc658179865a1a5b4b51f539e9cf4e7a72e5c33a12e28b45b17e52d858585858585730a958e35a0c2a49a,0x1f03703336cc667af16902ed02ee01e6bcd999b396443c931c9d556fafccd5d17d0398927e09393290f007852b61281e26a6c9b6e3769eed3cb40bdbdbb373b3,0x33cbdf532852f69a9a51b91179a2f3771f1692a73766e767369c07bef9366233f0dfbedf2d2d24526ded1f7cf9f3e4d40a62f009b4e69be6a02d2d6bc9686341,0x354ba236e845e68bcd1fc1a54e6ecdcece680065ffc9a31fc37cc145a48a3dba6e9ad372850a1484b0967977ba73ecdcece169d54f72e623294da694259e594,0x8d752776baa8cd76ed75741e5d878f408bd317f055662ce14d0879d02a4f123c4ae6260417e9a4d563197f2ef74e7d9b9d9c2800631c02626d3102bcb2fef77b,0xcbbddee5bdb7b96772ceef77b85f9f3e7c7a850298bcb97869cf4e6cb269e5ae8bbbada351e69bb15d2e974ba40bb807977b33367761e4c02bb7758d75e6eeb,0xca4354e254d33fdff7c26614a6814a651a9212a694af77b87cfcbd635095471a6a34a3a79754f2e5519e5cd233cbaa79669972e5cb96e678ba7972e5decefef,0x3410a08505055415504da0a09f7dbea05aa04a8280ecee7f13ba03ba92a0727703b3b3ba8ececececee1f3f2f60d42551c69a8d354be309e6a1aa79546799c67,0x69d05385387cf23efe504df93fcf9f2951f82f4c992a6953f891ddee1e6829c0efc8fba01f741bedf1dd0e34309d9dd3a4050244a9c9609534a9a5f0ee141410,0x57c62fa4915f4dc33cb972e7119e5cb972e5bdbb12e5cb72295f4f2dccee65b996e67733b99dccee69d05387c9a803efe50539b4fe4d9707e7c17a66f9fe25be,0x35adf3188c66f982894d48a4daa721619d719199b8e629b9d9cdd9a54e6d635bfe4d635cc0c6b55adf310cc0c66f98db4a6a4526991b0cde262f9f017bc6701,0x1a623d9dd2eef7a4512aa771ae00e76737669539b58d6ff938c6e088bcd179a3f83f86fae4ca253529a52a9d465e5639d86b8039d9cdd9a54e6d7005bfe40635a,0x39c9ace77c548562b9ce16d4db173be45349a62e7670b62fc409b862ce819cef8a2b152408b56bde31aed6953ab66e767bdf4eabbde318c63802ed7bdf52d08,0xcd4b7c9a485335c9dcdac6b7c943367c19c51c631d2e336b5a1ef86b78fc5ec4245fee126d7315cc5cece158a2b1650173169b9a79d9d9d268fc8b9ce678a9a,0x64b5b9ae4b253ba9c8a68114ab1d8a80118c639386b9384636f06adf6f96aba5c457db4842450a570b9214cd7276b559ed353770b45f9ab7d6b4b4b4b5b8f17b,0xe7424f17314539c64515ce93062d0031452299dcc339349a9e2a6a2c964a2a2992c9454532592d63b139148a463486318c63148a677231efb7c31c964b5f7525,0x3b34a9cdac6b7fca10451c633377a20c635aad6ff60de8833788484245fee2a40a6e76737669539b58e63e46465fac00b7ad200c66f2894d4ab2fc573164a770,0x3f102b18c63b82b1cc0c730006f46a5adf6f85728536e9eda53077e523b845a703b02604c5b145b15ca6a1615353d0cdcd34a9a5f0532585a62f3a6a9b9d9cd,0x7e73558c631d32358c730206df0d5356a9cdf60e22850a532894c4b4d4e34a9cfb373b385a60018c6318e5cbdf53f64b974ef731551628158d2a756cdcece8a1,0xa0367c40327a386796c65614be6c4ce32e5b195867f9320cb944676c9db1b1b2881f8e685173f0533e8cf62e69616c733b99dcd5468f3558d2a756cdcece8c1,0x4000017a737e6e29cc137edbf8914a7314fe7c8017ff3e403e0e0000800bd39d6ff93d39c9a5fc7b69cc5390869986538dc699860a69b63ea2f90d342d86367c,0x3f00000f9f0700000005e988f9b8a64df8a7c4abaca7f3e45a70a7f21f009a00b7e45a69af89aa7f099cd3734fe24298592d3f8e69fc00003e403e0c01f20100,0xcba6e76737669535a8041354d2a694d29198cad6e16b7cb46fbdd34b7db885bdfcf9f00000f90bf001f0700000005e9cdf8229ce5f937e9fe254fd97ba7f1cd3,0x3430d3a5469a53f8d4909534a57bbdd3aa9c1cfcf9f26a04df9369cd17f9f269be7f896fa9fcf90084ff3e14a7f0a2008a600509298bd39bf12a73934bf8f6d3,0x7e4e234e7a70b4fe4e4d0b0bf1285a70b0b4eaa70a757ce9c0ee9c1f81a84aa38d3f2a349a699a69a3a7aa795c5cfc972b8cff25d539a673de7be1478fc4a871,0x139bc5858b0b145af3e79f254fe39a7f00000f900f83007c80400000017a737e6e0010b89bf08f89140042ea6e69fcd8a7f22d387c8e069fc7e45005bf228a253,0xfcf9f22fcf9f22d38bf22bf839d9d4e6f19747e4e64596069adaa604c9b5534ee7d145b15cd38b4e93185ce85ce9db69c5a746899173b3b3a9b1ce97161173a7,0x65efbd835bf71ec1c64bf97eceea5cb1cc0f71be00402af94a0d3f900800c0031cc40001006fc45c5ea000d6ff9308d638cc005c5c01dd57ff0a0e6065168a53,0xd54f69a9f705f105f105f96813a04f2cbf397e7bdded6863969a9fd8318c6318c65fcb97ec197f2fd832fe5fb3d92e58e6072e58c72d353fb06318c6318d6f,0x4be503c400f05bb316c94ee02d16c05bb316ecc5a60b4545a2d168a8b45453b3d9cee602d16a69349a168b6773b3d9a42a2992c945453257276e7670bb349ed,0x1ad902b608367b30802d854c15151580130810020ad820ad8205a0f0cd9a06ce01e2017c65f80d02bf28080808080ba10e805f2fad2049a05da05d8f885f9785f,0x1bb9b55d8c633dadf7736ed74baaca0f80aca5d945d416a17717671766645d9c53202a64587915ce15847239c642b63367b39c06b615cead8c845a6c62c25a1,0x6b18c6318c762bbaa9b1aaec6318e9915bdc01])) (by decide +kernel)))) (A (A (f7 n44d7_4 (G 875 n44g (Y n44j 418 1024 [0x874eda8f035d5c93b77fb71d8ed71c99d7526a68d856ee9a9a4b5c21bb4dbb4ddc2d1dcd72299a96fd6b7ee26232b4e2d253522936f735c31aa9c1df5bdcf014,0x5c3bdddc46fdbeda9bf2b896f1b5e6da9b6a6d6d79b43ed5b5e316ba87cf3687368725250e0e0f839b69e1bd876efbb874126d6d3bdde766d0f83e6d4b53b0e,0x2e0f7785201010a46eb8e483b573975c0c0d478e4c887b035d75d468ddde15bca07a83a6aa05e991f7ad056f5d53299cb41952ddc3aa01276537957c972c1ca0,0x45a2d36e759d9ce5d6a1127652745cbaeb32d68a2ebaeb15e157a1739e79f57b6ad2fb6a21cb8ec74cb6cbc73a79bd3ad5ce5ddf2e3b1daea997bed95c4ab72b,0x16d58f3cf3cfa8c6758f3cf824dada7679eda1f07cda767679f176ce4ec3b7de8b32db1b8a1936198a6e642dd5ce59b13a2cdb5d6653273b64855ce7497777332,0x278fdf473c678cf3f158a18cf3c633dcae448825c6a4792dd7c5628f3e73cfc562aaa7b5a7988c9ee4dbddef8d917b3cf6da9b6a6d6d3cf9db5b673cf6d0f83e,0x9f3ad0b9d39e7c5168b629e78ab9ce929e7c5168b62c964a79f4155055414079f3d0504e79f403ec7dd02c79e79e79fa39f04a8280ecf3e807d8fba03b3b3cf,0x49b8de3463912244818e5a6a7f60c73a9d3cc73a9d7da5b93fb1cadc1b93b93b9f6fb4b727f6395b8372772773edf69cdf3b8b1e79e79e79f1433175f38f3cf,0x1caebad20c66d578c25e4259d71f1f1f1c62931c926193544c4d20989ab26ac9864c326ac6319313564dd748790f5130c720989a40c64d21e4393563261f926,0xebaf22706e5b8e0b77468dad263e38918d66d5288dbb29f46e86ca46dd530ce36ef4678993b5a4b2c469b7438dddf6a61937b2846f67e87457bd0e34cec916da,0x21a6de0d37447730dde026d7c6dc9b58deb8e1332ae6696257ad24dd34925e48d75979aef0c52722706e5a10412346d6931c9ddac903f13d4383ba9f137b5d75,0x8c4e61bfea4f35cd6e7106cea31b90967733c277406605e36f8db8629aec660272331a9b5f60dd62b3b99e13b9818178c537520c0c6bafcc6bf248af8daf9ea2,0x2dadb7b1310f04b5588da58f19f77515a6eb4bbac35795c8e77b364ef64c86718ef84276730d986cc366a43097aa81b21041054830773bc51a2794525de4bbc9,0xcffcf0db605e3f0f871b5fc6396fe72db0159df7757f6135f57267c632ae55d80ab8c8490ab8ec9decee5e55e75e55cabe38559255cabaed655c9bdaf6bdaf6,0x1aac563cfaa86a34eb9a51c7c163d23cf3ceea4f3fef349e7ceb1f6b8ac7f96957b279f3e7cf9aac561b479f51a4d350da3cf1b5aeb64422c92c79dd49ff79a4f,0x1488af9e79fafafafae62c79ee4f3cf3cf3cf192c79e79920c7b219ae79e7eabe59cac7dde26cf5f7258de384ccabbcf9f2d2a79e79e7f9f3e7cf93cff3e7cf9,0xee9e9376e6d1b76e9f70c5c4c6b35c0bd968c1607e7537ee8fa9bee86fb6d6e233e315f57d5f90af9e79e79eaf99afafaeafabe911222be79eaf9862beafa44,0x75d72d902f7dbae4b30af0b736ab44989bb4dc7f5e526edf1aaf11a138db87c61fa4dd96ba17aceb0a3599d4dd6dc3f0dccc4abc6b9132497b5ecb6ed37bdaf6,0x1082c7dc10d4996ee10b5c966d617b1d09e770e0f234d86eef6d0c90db9b460fa9293759b505eb3ac4a359f9e40d1fab6247b50f8219b5eeda7a76a4186d783e,0x5eb3aabeafff0dd4226aafabfaeed4c0b5b898416be47e037f426ef3b213b68635a40f9e6d7bcebaeb9615e16f5c966d81783b5f9b4aea3807ea082082a418,0x24723c96c91c8f6f0deffeefbbd9f210410430303f0c7082c7ddbb0510b5c996e5b7442d7e6336f75b46eda1921b77cc684c66d348c1f6e18d7759b898d66db1,0x8fcb07cecec6ca7291820820a90602088e472391e4b648e47b7c6f7ff77ddec9db6d38254c6a63531a98cdb536d4dada1f3687cda37c1820820a90602088e47,0x2301056580b37b3d5d80eaec00cc02dafb0021806035603e6336f75b4680c90dbbe63543369a460f86a4a418ddc86b36d8bd6753b3b825948d948d948d948d2c,0x3ddeef75b6a6da9b5b43e6d0f9b515dd082082a4180822391c8e47455958b04723cf8f36b366cdecdecad651458eef76cd9bd9bd91130c07d27bd9b86d9082a4,0x21df6ebd1b1ed753f6ebd35e4f6bd1ee8f363ce5efbf1c343b5e8f6b935c7d45a2d2c0b776f8b45a48dad242658168ddd778c90db891bba30308e6d6d471e8a,0x1dc55c65e34fba90635d7d81809103304a433d53ff24fbeaa1f9d663f7cbfbc6554f2e58c86551dd4dc0356a4eea67d49dd49dd4fde74eca22d9aef4d89dda6c,0x17252deca5f297cad1f2d6315ff2ffdf978af629ea39bd5ec1bcff7efdfbc35275f54ebde6f3fcbff2ff13aff64ea74f31f879fef0f379f8f03ddb9827b3ba149,0x64fcad19a4916bcad1428b4bb37f2d7e5a4a0b450a2d4a6321c9121c5a52d29c94b4af7a75fa501f694bd6952bcaee6559c952bcba52fca6f2fb2bd95eb92bd,0x1dde8de8c31560d68336b6171467b4d5aa9066ad3936c519d6ac61855af04d293770b4b4b496e27b0d3534d626ee128888de4485a93939a8de67356a44d5a37cd,0xd55c8c257df0889212956f8a55d0cf0952e56a47cd328d23fa994b4b9abfb8da3c825a7ca8323722bdd71b47cba8c6e0db3bbdeceeb2446b28469123759633ee,0x61696a28dd2d998dadd0df8b2a8cf22788922ab15a52d5c0ca5a7953ad2ba3fc23faf3a0ff41f9c7e51f28fff9fff9ffcf879ffcba7947e3ffcffa7f856e354a,0x8cfa77065f278ad1e463116ee9b])) (by decide +kernel)) (f7 n44d7_5 (G 875 n44g (Y n44j 418 1024 [0x17a57996bcca57d4375d77953c7be1ae1a33b4d89c62994c9ed65619190349c3fae1041056753fc7c9a9fca78208c7b06179b1b35c245cbd36ff36d7b4f727b5,0xcd73712d25ae30e5bad26e4acee73677406602951f71deedcc02061885a5a3774dc9bb5786e027880cd5f3daa9ed037b58c3c66af9ed54f681bdac61e32b8c8,0x137c44906f46fd71bfc0e61e2e7e37b51a8e7dbed20de6f9ae55a35e0b880f01bdc7199b86f37d4a2e1be091bcc726ff26fc387c06ffce1be4dc37cee7dbec6f,0x1b9f57a27c2d78397757a26ebe118dbc4c9dad26e9f28dbe3620230ac28db8d8c6c6189dcaf464fb29ca64fb188a4902ee6f9ae44446ee2024d1bf5ce1bcdf21c,0x1acfd874f66eb972f4cf7161f66ea6ebd08032107d56ded6759af25b26e40d58b0d57d6b04b6cd9b36771f2c0c888167fc75cf3dabb43e1dabac33ef322e7c19,0x34b696cb434b7a7f89104411d0ebebeaf4d5e9ab5b6ad6dd3a74019e700ce19d015800cc200c8415f0c2b6adb5757c4dd4dd4b23375fe252d53e883d883dacfd,0x65d28f955f8cab086548912ac319128eac7f873f943f287e5789393f07835e57c2e48bf89efd0dd7bf5be1e7a1006420f43c93f64fddff496fb093f6efdfaa2,0xa03ec99c81048d46e4c81add08295e57732ad0a95e5c99ca6f2caeb6bca5796c6448912244ba5d2e971f296b00652d2251f296976bc0023fafae3fae3fae3f87,0x6166b582934a3589ad626b585a728771620cfbedf6fb7cb4b49a859ff3589a520525942935ac3589bb8df335512bc6926e112e0cee4f21c58351a1b5be9d7e9,0x1f23fe47e03f38fbc3e694207403a70e9fed0efb4fc7c38fcd21d3cbf33b3dbbcb505ec99378775301fde7de6980fea5e470726a167ab8535638c2ce50a1429b8,0x676bec72eb2beb768bdae4d4e9bd4f79bd7530c57de9b1387cc8975d5081daeba8fe3b63ce5ebb871c343b5bb05ed726b668f6b56ce4f6a849e13f9de6f37862,0x1fb7d8df54ee5054e6f281e8518a83a6aa05e80fb2647dbd5ba07be91a8dd754ca667cb4195ccb3c2a575bede9cb51bcb2bebcb2f9db2132cca132de6baeb8fbc,0x17b537d6e1e6f9d629c37d6e1bd673ec79bf146fadcadc379bd671673edf6379beb72a906f9d1bfae90ee1beb70de4ce7da04c6f310666fadcadc379be77099c,0x1eb0f7585f3a1d8b5e5bacfdacfd18f57561abef2e5cbdd5ac6318ae1e079faef5757dd5d5db4ba3232ccb5d6276bb126b329b138349c10d15e77bd3b520c1332,0xf9f3f79a7cea61579b2d0ed0f66cb43b43d997867913c890b5945163bbddeef76cb43b43d9e9008fbafd3de9ecfe8c7d27bf580dcb7ac3dd61eeb0f7581b5a4,0x3dd80c90db87c6348c3031bad417acebc86b32f8c25c25c3cc7630f3e65f9f3e7ccb81a6a34a3a5f9972e58c8647f54e7e69972fcbdaf6f9b5060b4168793ba9,0x1bb84f09fcef379bc31791ff23f01f9c7de1f34bc8416f782dbc2dbc2dbdaea2dbc096716e02dce2dc0345b585b785b80b63e76780b6840d16e1e770e0f234d86,0x1bb5d2ea601bb5dbb5d5de9775b3355b5debc783af9e22eae976edcb1e9d2efa5df4bbe977d2ed74bae9d2ef5fa2eab6ad9755f4afa745d5d2eaeaeaef4bb5d5d,0xf28a4bbc97792f123532d491ee85275fddec60246a4d776ed7f76bfb867dafebf270306d7fc120fdde0d7f7d1cf3d99576e2fdc3b7115dd24408271c2bbadab6,0x1a6d7256dbec5ae396eaad233b3b62c12370edc18fa4fecfeae4e385176d0766d9de64338c77c2130ede4579def3b358949c444e8af6f1d8f3bf5d49db1314689,0x6621589ea1c1d4cb13d7dc5bd75d75d7031c4ebacd976611bba6f7d1f25466068ceb98e6a41fa3d35dfbe8e7af3d7d3532c793ee4e2aaa7b5f2cf13a2698442e,0xe1f0f1e8ca3e52d29694b4bba4063afafd35fa4bd7c3cba52c7ebca3f947f2a7953ca2cd63fc39fca3fe92b5fa4a98c6d01ddeda23ef96ebbb76bfb9e636e18,0x1ddf5426f0ebda9fbde34bc1041055c0cad759509536d6dd17a6d29e0829fd4c0a6c160a21058f679ae6bdf2dd776ef79add0ddbe31bb74c833c89e4485b0f87,0xff950953ffb707fcf2ab31abf8f2434e3cd9648ffbd687ccfc9bc0bbad51fa9f9d902b06cb8f9b4ba0d1a799640f3da48240d1abff971f51a4f86f1081a84,0x19ffcf873fc3e1f0f3ff3fc89ff5fa7ff3e7c9f095058f94b4a58ff294a4bcca474af3e7cf9f328f95094761a987df034c3532bcffb6461fe1fe1feb8195feda1,0x721fff3fff3ff9f0e7ffc2c73f1fffafd3fcce33c89e4483eafe7c3f9e97f3e1fcfc3db43879ff9f8797748107226bf4c89d25e4434ff3cfd4ffc3cb8fff9fff,0x640d240d240d240d21e7cced213cbdf9f7e58c865534901a640d26919e44f22464ab0e84c3eef874261c3434343727481447f5fa0ff41f9c7cd3ff264d4ff0d,0x601cd03a70e9fed0efb6a681c6990074b694e8d4f6c1a24d3efabccd4354b693b4472df368b34b6c51d534696c8f9970a9a1dab52d3eff9b4d4b469534a9a34,0xac79f3ad068d3ccb2079f534901a640d25b4a786a7b7793b7df579aa768d11d92a7b25b62f6f1a3dbc3154d352f54f6a5a34a9a54d1a481a481a3cd240f790e,0xd364a8d48301b67772cbba71981c1921b713b84081a92911552d518ac92c79ff7ad0591cd1a23963cf3e0b1fbe79f52c79fa959a54d2a68d240d240d0f3ecc1,0x45d37a2e6c18f27db342e99d94cde2534794d1e530ba6af129a3ca6faf14df54cb599f79796566acfb181c3b70627ba4d30d5e208111e564d36385358e4aee,0x1174ea74da22e3c17738c78442dd955dd82c1891f0dd220c48f29d1e7a442fd2217e8bf45fa2fd17f42fe85910b76557760b22ac8ab8f05c794e8f3da6b986e21,0x3dd778c90db89185a30c0c1866e86e3090c31e180d2c406f71a03391b7123721860621e751c1ec35d6ed1789d6670d46eefaa65e1f7aea1b675bec72ea2dd8ec,0x6cc97ffcdea0c9408dddf5add4f7089934bc3eded75d75c0c5e2764b3850bd975b35d899a1fd0f6da9c66719adb79359c6648cc30b10dc6121863c30842c406,0x51baea104ae5738ccb9bbd9c3449cae5749729dd0538254dea6f537a9bd415505541403ee807dd03df1e082082d750820eb21d643ac8759ddece1639687590e,0x66592fba2e86c20b0666d5cae3bcdc2be36bed665aef6bbcbe79ceb327b59b6bafaeba98ac9ef7b2ea49db8941cca5eca5e856535be9dfe9407d93394bc1048d,0x130cd4c7b22f9e72f6a618f5503325f3dc9ed66dade63aeba98ace142f65d6c98bea25f1be46d7c6dc9b])) (by decide +kernel))) (A (f7 n44d7_6 (G 875 n44g (Y n44j 418 1024 [0x1e577d2efa5dae975d3a5debf4bb5f72e577d2efa5dae975d21767bfa5df2e5c9e9b2ce4f5f2cbe9bc641f90c782eeb7236b1b83475c209ab9e7ab95cd5cf3cf,0x178f0d0d0dc9d210137afd0df43739bc70a65915cae572b8b358b32759272b95cbebed7cbebbe5c97cbe9c06ed7d76be5f2fb9725f6bc7e3ae62f974be5f72,0x3efd5c83718fbf43fab847dfaf16788e721d44276d8dea23dacafade839758af63cecefa4180b51a25ed6f1127457b5d497b59c467913c890f63e3e3e1e401,0x19d4aa579d166efa1362dfb1bf6be9de2fb3be9bf6d26d78de7d3e3c74f49df4dfb69373a1da7c78e9e922f6b79ce637b09d1676f811633b7b88fc7d0fe88ae61,0x499c8201006facde6fb405006f47505023b264c99282a375501b1f66c7d9b9964572b95cae0db2b13b2b3396e3e3e3e3ebae3e3f2cb36cb5d153979b5f3a08b,0x47057809e6386e5a1041054830104e90e3eb8fb821b5f856a80c0331d09968412351b4830105ae3c2b705b8df5b957c666f9d386f310666f8131beb72b70de6f,0x841054830105ae385b82dd3a8fc6796657e0bd2beb7d89382082086d6931c9d6f212763ee086d7f026581cb2eb51382082086d6931c9d6a2763ee0b70f56035,0x2ae5706d9589d9599cb71f1f1f1f5d71f1e579b65f039d86b56495d8afc1d5e5cbde50d5f47ab58f54570f03cfdeeaeac3e863f6d11ac70ad71d80e71f77cb42,0x315ede4ecef1b5dd8e4cafaeacd52dd7525ec75899a1cfd9db65a4edee1db831fba7e326c427eabf4208c879321bc31ede42a10c366186e06e14dcc99a795cae,0x14acb9ca32b95c1048d46d20c0416eee72a5bbe5db19209c1a6f5c349d36ca318fbc92ea2aef7a906264f12b13b5426fbdaeb3b8d2d276d8dd2d990693a6d975,0x46895f4525de4bbc9786895f72795cae572b836cac4eca4e525ec7c7c7c7d75c725e95e6d94edc4a0e6523652338365237bd3bfd280fb0cbf29195cae7199706,0xafa1b17fbbd4265ef77a87a25b2825792bc97bdc9f7e4f6b93412bc96c243495b1fdceed8770820826eebafae3921b8ef44cf030b9cbe77ebbd15e77bd0af45,0x1ed0fe0cf53913523e3fae3ef63e1cee79dd63219d21deb1e79e79e347758ef14689e51497792ef25625624dac77bbc68a29b81bdf36ef36b1b589a2267916c,0xcecefa418362dffa92f6a2ddfd7524408191567772cbb840cc0e0c90db840819809103081b5a4a41831b15f57d222443bf2ed3672e5c9b053dac3cb83725f7da,0xd4f2137990ecc8f7bc697b5d75d4c91ff0f9037264c98f91b1e72f2798fa99aef1fad522f769b1ee4f4a4263d80329ed653daea2d16e5d657d6fe1cbae38b5e,0x1793c33fabe61866babeafa44488afff3f1cc30cd77820820ac017b1eda1ff36d4c41055b06eddafee9f70f76a303ddbb7306e605fbb5a4f3ae4cb726f276ab2d,0x1c3cfcb9b3fb99fc7974f98119affe5d538ffed367fe5fe7e13f3f3e1043ff2e27dc9c3cfcf3f58ff93fc99f9fd4c57d5f57cc57d6971f87c3e1cf57dcbce55f,0x236e1a189185a36b494830643c990f77bddef77bddef7fe67f87fdfc7974b908618619e659bc1604618619fc20820ac117b5b4875974dbf8411923fe1f0f2e9f,0xb832436e1ee11afee2440cc1ad20c5162d77b3ba2c2658eec519de32436e1a6bb8c48db8686246eeeb494831450f0cc6dd1562c7b8d146778ce46dc35c33189,0x14b76bec0c048819835a418aa1297f54f51cde71c2584b026a9066620cce6e4c4ce0dc84b095c1c34231cc0de6f36a5509612cb72773d8c1bbfbb3bb965dddd60,0xe393221ec0d5e923daebad438ab1c5515dc638871409aa419988332bb93135637271c4e1bc7303798810f32bbd438871386f2673d8c1bbfbb3bb965dddd60706,0x258f71a28c04c67236e86c7121199e0c4f2185a36b4948303d7041cbaff7675c7d975c9810a9db51e3932231daebaeb8ec0d70071403b5332eb81810a1c4f6a3,0x5b6a0f85bde0b68416dedf16f7de16ded5081a2dbc76a9c5b785b785ba344aef67745a8b1dd8a33bc6486dd0e0e26230d0c4f2185a36b49483146095dc6dd156,0x17b0faeb810ea63d362772d7b43f8a0eba98f065ed6afb753fd6a9db5b51dbc6d424da6c2db68b7016e716c345b585b79b6a6da9b5b43e6d0f9b5e6d0f9e16ea,0x1b366ab21b672df3656b276c9b3df64d366cadb6ff96e3d9ff646ccab9626bfee7f49c9f246ffafb06a23fd64cf8dfc2d42a7c5e73ab63cd9470add640ed7051,0x4d99ff5275bcc49c163eedde7cf9572b95cae5a08458343436c8693bc9bf26e06e06d99574c96d71f1f1f1f9659b65d75082f2ae95f6d0b2959b366cd93ecd9,0x1c7ddf2d082082d7518cd031c2d77525205500eefa9ef427cf265d70a17b2ed96d75c0c5ed476cb32d68aa996baef37ded7530c7a57d70a12704104165d4c1818,0x80201ac4d624e0a738298c011008c6318c7f200b685c5eaa631d472852a3d763f2ce1ac70073fb9ff3e94fd3ff4ffd3ff4ffcfcfcd40fff3fcfcfcfcfd38539,0x4dff37feccfd91a27fca39b2599571ddcc54b38562bbe9418b433ce3fbbdd3cfce1b96712351498a4ac7de02105145a0080554c5ca0b800600b17c5b54c0000,0xf227de9c5857d140105ad93bd9b277b3488ca3e74a3bbd6b24ac4d9d7b316cbbecca3d9246899473bc51a2651e292ef25de4d91a2651c5a4d99cef3d937fcdff,0x6579b65082082d750826655d66cee73152ce158aefcea9b7bbdddd1498a4c44314dc53726ed5c20b56655d66cee734e0b971ccdd4f6729219ecdb17bbddddc89,0x5ec9942db5422f42eab74f013ce7b5d665ad145d75d62bc04de6655cccaba93185ce5ba026b590d2718f457809bd0af332ae8b1089bc5c629b169b169b990b75,0x123f888e3800d22c392c531a98d4c6a637888f58c631b07c1a6dff77b210410436b498f8f2beb8f89db60aa21ddf59084ceca1baeb820bd32d68a2ebaeb15edf,0xb9112438d471a8e49b921c37c86a4890e351a880407888fe223c962d31572776698d4c6a63531bc4478a198a19ce16c516c51be5239ff36b21041054830105e2,0x1f7e820b5a987dfa91d775d222248711bf5ce25e0730f183911244846f2244890464781c6a3524e4dc935f26be4e2315f2726bd01f6935f27f646fd7237ebbae,0x2ccabb725e049c4a4f0f173c0e61c3e072af1c407291b291b77b69b4f492d5ee688f6])) (by decide +kernel)) (f7 n44d7_7 (Y n44h 418 1024 [0x900318a1431111203f8ffc7202a9a6aaa9a6ab3c33c35e7842a38144d511c0d381a7036a9a6a8528865114a1b38d019a31c0dfcf37de6fafd7ebf56ffb7ebf5,0x24a9886953a729d3a729d3a74f89ca9ca72539c54f54f5a1e4444444791900407231111111111111111e44444480e480e480203f8e407f1c8011111111b88c80,0x1bd23991ceb5a72d120a1646b5b045535bf7535a15b1bf5acf6d91ad6ffb7dbfed92493925cf4725248372e7efefefa3b949239492f63bc777a42be4912d1272,0x1fb725daefefed76bbd6578a415aed76bb5da4a48dc9ca2549894ad2524adc9c924acae4929988cf727389c48372e7efefef12872ac6256112491ca497b1de3b,0x1d1592d724a492492f12d5ed12d125d93cbb5daefefed76bba6a176bb5daed76e5f6e4bb72497249725db92ed76e5f6e4bb5da4b924b96b49725daed76e4bbfb,0xeb082082082d630c104104a20bd284129043a6e02c00208794e41396270565610410c2082c0050a9249249212bc4af492492492724b9e8fc92924924bc4895e,0x42fb7209cb178]) (by decide +kernel)))))
  have e7 : 457 = n44d7.length:=by decide +kernel
  have f8:=S n44cfg (nx:=n44x7) q7 e7 rfl
  have q8 : L n44T 8 n44d8:=(A (A (f8 n44d8_0 (G 875 n44g (Y n44j 418 1024 [0x6805057a5ee490b672f4bde897485ebdc9f77a7a25e9e89e97a27a5e89309a095e482932ddf64c3632d92f4482920a4bd13c2546de89b27ae44c5e2f57d93c89,0x6fb7abecc8c05e21beefb7a68c4157d00abcc073178282aff0939500a0bca87a24157bd120abde89055bbd120ab77a257d169f1e3a7a5a61f5e89e9e97a27972,0x980a64da0531a216a84c050c86417d22f4cf433e82b4a3e917ad3891028282cda057a6ac432f4d40bd3522f5ebd7af46186180a6180b7ddf6644237d9874e9d,0x2b68d11cbceb0b96bc58d0578c31e7aa393dca87a78c4dd6e9893c33fa7947f1649fccc74f3fc8238e9e51fd3c5bfff9ff4f1eb24f397f92463114f3ff279a41,0x18ba2e73458c5ce62e8b9cc5c0ae7622e9c52296b058d075b468867b8b2831ef70cbc19f77a8688686c041d6f42de87a85bbc104104d68bdab5c2f0410b280505,0xfb93c8931ac16f84c056905a31700414c056c8415b713276f4676d45b419dbc16d8676cc67059c141415ba172dd8b96e45b8172df882b99dccee62e31cc5c639,0x68b4f8f1eebd65e2c7a257f492651ee4ba8347b920abfdc972bfdc9e5c967af724ffdf75fee4bb23efbaff727dc9a095e4fb938a24f27dcefee773cdfb93c89,0x2f42ce4b02f216628642cc53b43e8b3142c160b0582c3ec315b142c160b3147e2b97b8b392cd9082afa0157ad468ebf14be87a2416825792bc9f7e5cb968e4af,0x678574cb6a8fdaf44e505272f0956506ef5d32990f2640c1662859a3e8f030c30389e6590c568f030cf32c80b0f164b61c40e24b660b017df14e459a3e29d11,0x17a1462a1e8905a097095f0a7a241793cdda1ee8dd0573d46b775e8f72e9e4f3d13d287a7ba50f4f02b8e5e72e3d3dd1ef77bdde7a79e9e89e5c9ee9968cae65,0x3ed6ff99eb75d51f5ba0a0beb8e5e75c5cfae7b366ebd2fe4f725ef4f0b1e2cf296795ccb3c28b3cb710e3f4e52ccde5f4b3cb790fa59e56cc6772805725b7a8,0x7dce7c2c2cfdef1116167efb966a7def6c896659b6833b93a3773ddef77a15ef5be97147a501f64cfbbcdd3ffedd3ffedd3f71ba3673ddbbeef1f9ffb5badff,0xe5f6196f81f625cada8a371b23746e36f76b47ddc71f7ebbdc6c366947d72846de8dbd1b7a36167ae30fae40fa8dc6deb9228dfd1373f3ffafa2cfdcb3f753e,0x1e933a501f64cb7625fa6efd2351addd4feb6997ba67fa0571cbce5c6eba02f7bbdeef375cc17ae9e4f02f2e97a7be9099625cae659e1512e5bd87ede9cb129b,0x82a5828142c96c6432972cb33f3f3fe939f82a7137f7137f79fde7f7137f7137f7c2c44dc5826fd3dc4dfe89ee767137f7d83f1379fdcc9dc9cc737862366d5b,0x38e4bd3cdd6ebd3d2d93412bc90525ed7275f1de8ee0a777a7ac9eb9139b0bd4b64f27b84abfb6c3382a70f1015eed70fbb9c3ef3fb82814d38b4c2e78829cd1,0x829dde89e44984f2278481b6dc4157d00abfddea132f7bbd43d120b412bc95e4f27bdc9f7e5c8ca1e9e96e87a78157b979caf7a7b97278584841041377596f5,0x2482f2a1792bc95b92b727972a0157b925caf7a25c415bfb93eeb77a26fb7a7a257d169f1e3a7a5cd1f49f04bd13d3d2f44c09a095e4ef926184e702612f477,0xbd3c104104e38bdab9c2f374c4dd31041190fe619fe1ff7ff98f19ff3f1cec4cc731eb23397fd084c33ff278c33f99cc93ff9fe6417d00abe00f05f2c5fca87a,0x3ef97df2b997ddcd898b09d2bad8feebf2fb9bcab4ae643c9901618f19ee2c7bddef71602c1cbce600af2786210c30cb44f32cde0b1ee4f386263d180a672b44,0x1fb7a72e3e3797dab2b7833b93f5ce7bbcd88fff778cffeef3973dde057326485641656fa65be9407db97ff77b93cf5fd33902091a8d2cfddbbeef7bbdeedd082,0x2b74e7bbcddf779d3178c7a87a1462e4bde9ee4f3d2fa3a5d81a17a03ec995bbdf55badd067add0cb9ea35bba9fbc994cdb13dc7d94ccb465732cf0ac7d974e1,0xadcfa1cb1f7f7df158a3ff79fdcc0730867d775c433161e2ca16eb7a059c96c57216038b0582c3cf1650b7f75bd0b1fecf43823eb971bae5e05f415c6f467728,0x7919c817902f296c5e72da065be40dc5e74f74f287087ddcfbe2b140bee0beedf0b1a0fd710cc59a3e8f419ef8aeb859a3f2a315c967a076a86896c1d6f42de8,0xe5379657d7df282df60a0a0bcb90282b8020a0a0a0a0a0bcb90298d80cb66028282828282f2e40a0a6747607a02828282b942e28f496dcf1e82f397205e5c8c,0x7d2756f2bb830ae42c87323b63ff219ff2397324f88e64c90ac87d6fa75fa501f6e5870dadff4ce408246a34b35bd0d0d0d6e8414af2bb995670e9e4e95e5c99,0x1c0c0a62560c91c1b8373ddec0c07745ec0c08542e3a758ec74e9e63fb78854eb1dee3b1c3f700a39ea375d532993b62cb5e5af2b996a8563ecb57daf3ca20de5,0x35161de1ca33030383141999570e74f3407d865ec15bcb5bca1048d46d20c0411ddbf2b05972af2f746edee9c60044ab718267cc0f36079b07b5e38721256e5c,0xd57a85b98c67ba743d2217ed42eb464958c7eef8bdff45fa2fd16318c6318c6318c67b1d8ab18ddbf8631d6f8c70f8d63888467b18c631b32aeb2e65706e0dc,0x8c67b18c72d353fb06318c6318cbf972fd9ec18e5cb18e5cb2fcbf97ec1c64bf972ef758dc8c63a246b1d182318c632fc7580ce318e9d4eac637846be02c42ea,0x463b14f0e021397f629ea39bd5ec19ef80e0380e02aa31bc22318c638c8c65fb525d5ecc648319ef809f80e0276a4ed4f60cf63b10c631093801e8c358e40c63,0x118c6318c6318d74baac6318c762bba99aaaeeb18c67b5d42efa2eaabbac631c324ac63bbdfbbdf5d74bbe977551f2ac6318c6376c0631d6f8c7b28d63d7ac755,0x27bf35518de71aebfad1d53d035557ab8c67b964b3cb44357ceaa33dcb20f20bc62f30bca276031df750c6376fe18c75bf58cf6322ac7ed6318c6318c6318c63,0x6b18e3238c8c6ed18e6073035bda31aa6d5551adef48cd7b46b989819efcd57ba2902901c6632328b50d848638b9cd6318e881ac74688c63f60e791ac797ac63,0xbd63031f81320e7557e46bf2d209863e030aa9edec17a85f517b87cf9cbc0a40a40a40a41f61aabee355797adf31adf41adef1adf11af2f9718d1d53e428e73,0x1e9d4faea42fb27a128e54480fabaf96789d13d4102330811595939a9ba4bba82dfb8b7d4ff59d4acacea7525f53a81b93a9d4c70a5dd4c026b617ba92e24f67b,0x3f598888859166a5aaf4b9ab2b2b1fd1acea3fc22fa8fd8edfa9ef53dea1166afa9008915799e91ac544d7cd4b4b98492752b2b3a9d4acea0bea566dfa9efd78,0x1ccf508bac16fe0d6116deabe6dbbc6399b6b30bcd59988a96948b37a2fd17e8bf45bf43efd6622170cd7d984598ccc760459a0455e6ac8a19bf0bdfcdbe2ff66,0x17ac61e7a57cfcfccb3cfcfccb2101891408245e7cf9f37d9d3b090c22274ec0e9d3b0c6e76a3b084ceefc2676133b099d84cec26761099daa13cd4b4bb7a5a5,0x6e6fe9bf6d26ed369f1e1fa1fae9fa3b0f4df4df667a6fa5ce1f4f38b46bfae9dbfdd3d23adfe9fcbc8bebead26ed26d7c9fd74da7c7d5a7a7a6d3e3a5e7d2f3,0xd3534ba6a6457769a9a7ff4cf6122f537f9c6a6ae989c587a533013289452898122f36bdec1f02ff040a2be031944370389b944f03c83030f81792d25be1a51,0x1765337894cbabb4d4cbb4c2e9976997699a619f7f5d3d3a69bea991d3ec96784f48554f6be59e2744d308102c4085dac9a6ea749ecd30b70a2dd3595da65d5d,0x6b2280bfc2f7c5ef8bfc2fdfa222216442e9aabbb2997575760c15da683845d341234d050d3117b4d078fb4c442eb48aba6c5c48a15122ae99ed15d9f6cd0ba6,0xbb05d3a9cf708b5d17058ae910b76557760be69e5183479a5da72efad38a4a910b495f4885fa2fd17e8bf45fd110b8407e8ec0885b3c177d98442e02e04558b,0x15f693769373a1da7c78e9e922f7a6fb3be9be93b0f4df48de70f7f2fdf5fd3f97f4917bd245ed6f3ad36beb4dafa95ad5c78adf15abeb57a5ed33ab4d6af16ec,0x7d87a45e9179f3e7c9d3b08984ec2fb3a741b9da8ec3843bbfc21de10ef09ef09ef08761c21dab84ae8a9cbcdaf7bc45cea1615e7459baae6c5c71071c45f4e,0xbfe3ef4c283eda4dda4dce8769f1e3a7a60f1f6b79e4e276b4dafad375abccdeb571e2b7c56d6afc986b6d35abfa5e75af37c061e7a57cfcfccb21ed5ec3ddf,0x11a58958686891a1a2614d8d139289b1a26ba2f9af36bdf11293a864579da8dc3426ea6198d866bda2468917f4df677d37d2761e9be91bce1efe5fbebfa7f2fe9,0x922aef1a24545a3448a8b4689377d9de171a28a6cc362a6dde6f5cdb343448a9b1536344eb037d8d12b1364b0d12344f2e514545469dee490b67234ef1a27441,0x1adad5c25ee0ad5c7e5c7e5c0f641ad1ec835b5a974bc53b982a7777be422b9c2aefaa13ab5f38c778a8abbc5491a245491a27d92728a2a2bca28d122aef1a,0x4ed5a7c31e9f7e554aaa7f1d81da8e9dbecec3a27608ed3eac67bd3efdfb7d553beaa9fddd0fd6a04efa76af47a7df9553efefa7ec7ea091fa228007e88a081,0x4ee6f462a9fc9c93dfdf4459bdcc45098fd66f7341435b99714b9a1756ae3f2e3bad906b6b76414be6ad4bae12f930a5ec55fcff1dfcf98941c383f8ed4761e1,0x7a5e7f569ccbfc78cd4b5edff52e67d04a0e231fc7607731dcd7d9d89473433433563cd0154fecdbf95dfcdfbf1ddbc4839b6f58f30aa7365737e1edda91a5a5,0x1e9beccf4df49d87a6fd9d7af387bf97efafe9fcbe041cc6e28137b7798734bc5f95cd6922cd6937693769b4f8f1f569b4e68407dfa376936bcbff5d369f1d2f3,0x8dce1fb2f97fd09b4619d2be5e111b9c3f65f2ffa0517f0627182c7a56ab36aaaf2f585b6db724fd0e0d7118d70b0d70c8d79a8b6ebcdaf7d465e2f979138af,0x30fce75576fe3b03b368ec2aa7bfd97fdecda3be9d87b59eff6dfbfbd7f47d8306b6b5715aedad76d6fe4ba5d2e973d9ef6e1fb6e1f9cf6e1d2b0326d19e5e71,0x5e73a9d4ebc3ce7555f3fa1f9f6180fa57f1d81d8b04ec2aa7bfd2cfdebbe277d3b0f6b3dfedff7f7a45e911dadade892b571f971f970b85c25f271ad1d57cfe,0x355375d15633daf36bc755efaf79bcf6c575e39d3cd1c6e2a13708086b79bce20118de72c5f693769375fb3a9d0fd79efda7c5a6d359b9d1b5ef379bcde631f8,0x1ac63b16de2b1db9ef3579ab1b9d79b7e599a199aa1a5a5ab37a3cd5e622ac63733dcb21030ede0d1af3563cd58f3579ab18c6318f3579ab18de77dd559b799d,0xdf676a30667e0c867f7b7d9df4ed5e8ccfc19f7f7b55fdaae76b6b5e33ad5c7e5c7e5c2e170b81e6ab3579a1b71e6ac79a969730eabdf1e6af36dd7dd3f23594,0x37ddf66190c0df665578a84c150c86456071aaf140d578a46fb1abecc1a1515159b42a351708646a1e11a89046aab8d43423562afe7f8efe7dc4a0e6d7e3b51d,0x13b56f8f7ff4b3f7ad589df4ed5e8f7ff6ffbfbd7f87d8386b6b5715aedad76d6fe4ba5d2e9730c30c3054c157e04c15326d0a9d3a74c7a062b13054321915,0x118cf6d60fcd1c31c663190c6a31a0d633df9aad7f594f253c8e606520521b090c7173918c67b18c631fb073d0d63ac44a0ec55fcff6ffe73dfaddbf8ed4762e1,0xda42b75760232191ae4d435e31d7d63811b5a44f3feb565a104105a8416e976befff5c95959acbd75ea3d58f6bad6e3a8c68eaa361aaaae758c6318c71b8d63,0x1b37b37b2b5945163bbddb366f66f6444c301f49ef66e1b6420a906020acb0166f656601660163cf600f60180d58058b1ee58eafd5c6eafd5d15d5c660601818,0x16d0f9b43e6d4577420820a90602088e472391d3caac91c8f1f8c7c3563d4f556563f1bc11c90d678a552386f23426db50d536c26318aa1aca19b0d698fcecd9,0xd9dce70dc3dd5fd47dc3adfddb98040c307f6771679777764dcdd738cfbb72f1a4c63f7b737777a36bfb8fc6d7f7239b5b51cd2a79f0456f8dbfdd6da9b6a6d,0x11b7c6dc3dc2046e189ecee85b3bbbababbba5eedd4c32e8c62dd850bdba71b5fdce636bfba3318e47747425860376e25af20c762d68e5bac70349baab3b93c,0x6931d3cffad596841041520c0416e9ffeb0bff5c06a6f247a6c62d71d8ec70c63863dd63418f077735bb70e079463d16b872dd77525567727967739c370f7547,0x43ac87590eb353d5599146421ab2d0eb21d653cab0e7837823a76c7452a91c84de7094153d550708f189badd311d5aab353d940fcece41eac06ba8e0af00218,0xd20c0416b8fb82dd958ffd72c1cbae06542e6b970947b54cbd8062d7035f18475050239a54f3e01bbef6fe4a0aa82aa0a01f7403ee803720410416ba8410759,0x1ac71a8c8793cffad5968410416b230e3b00f6a1babcc3af8e16bba92925dafbe5d7217dcd75419f58623daa65e2fbdaea3d580d75295e0279ff5ab2d082082,0xadaaaab51eb18ea3d7f5fd7f5fd47ac6379c46318c71918cf6b6be68e18ea3d7f5fd7f5fd478e464488f0463d880c7227556318f561afeb3d8c6318da958f291,0x8d82a3d7e357f5f8de223d6318c6c03a45b58f559082082a418082d8aad960d89d55d9af5f18257f59ed806c03606a3cc1950bcc031a3aa3d7f0a8f5d7f5a3aa,0x4fdbd15be36ff77c447ac6318d80fa478071eab21041054830105655576563f620360d78521b041806c036031306562f307888fe223d631d88b0b6acebfd5eb,0x6b1b07b9418a7b8de223d6318c6c03a44f31eab2104105483010476aaecd63d899f241b01c48e46c06300d806c10af306582f307888fe223d631d88b09e163fb,0x1b21041051d0d248c2301056c44f2431b2b1e2a2ab6ae247236be2e64410262a31860c351790dca28d0d0af3bc2365a2f428de223f888f58c7622c279675ff7,0xf888fe223c6c204f396d50cfe764c3cf3114191833ddf111e2bd0316471ce16c516c518fa44f31e401])) (by decide +kernel)) (f8 n44d8_1 (G 875 n44g (Y n44j 418 1024 [0x11bb6bf1efb00d806c06260cb85e60f111fc44758f3cfb28a2c1e7c845777c44758fdbc6c07d27bff0db210410436b498f87b3af962b76fdbd8068a6060601818,0x60318eb7eb19ec7d2b1e5e358fc447f111eb18ec4589106cebfd5eb1b0547df1a5837888f58c631b00e91af1c7aac841041520c0416bc29576580e24735d960,0x3fdc87fc79f4cfff7fe38558c6318fcf918c71b8d75f8c634755238d55518c7ae319ee592cf2d80d5f3aa8c633dcb211d8ebebc7a3827018c5e7218c6318c6ed,0x3ff961f0e7edf743fe089563ff0ff2e9757feb1ffac7fe7ff5fff7fd7fe4b191fddb1ff3f57fc3e43c2974ba7e7e7fdd7fe7cfe3853f3f3fb6ffa97dc9fd5467,0x190377772f1a4c690f6e6eeefdb92ddb7b92ddfc12cf825ff58c7629f9307fe1e5c7e1f0f3e097f8c6318ff9f3ed88cfd5ffdaff8fffbffdff3f3f5ffaffcbab,0xc027974c5c5e9d64f2fe4b972e5cb974d2977ba73c9cf6776e90e0db896c98d27d765bad26e4acee736774062836dfedc77bb77e1b6c61839f59dc59e5dd206,0x45c5e9cff2169fc8c869b6d531717a758f50bd23278d636d567c40a738b8bcf4e5cb93867974e7972ef74e2e733d3734f61eda70f60025d33f127a65f88a6227,0x4000000400631cb24ac6008036422e2f50006b7fc94046ed1a54e00e69c01ceb1c029a1ac7008c8007ec804f623f82e2e00ee8a7c283768ca2d1480255941fc,0x17ac6a12a8e34d469474f54f298cf2b8cf54e699e094128ba2e8baa4aa4a7319c8762f7b13ec258df1bc25514a5614a541a9212a694af77b3b3b00402af9288fc,0x1b14f54b6354e31fb06318c6376d6b7b663b8abd835bf71ec7a25631ec2431c5ce46318c639f06b1d1e2318e325fcbf67745272938dda3dc6f869565067bf9f9,0x65c9f824e4e6ee11bdda7bb4fbedf4b917b7b5c8a615280fcfe933b9a93db0fd365cc082fe4332ae37cb45777a6748ce4e4e75f8e17a35eef652db1bd8c9563,0x199461529b0f02df5cc630df4b5bc44d11356f3f126919b2e5c9c9c9cc233cc433cc03be99c64e6ee37c5268249a2f6de836e094974529b2e5c9b93c9c9b89a93,0x1df0d2afd834d42cf298a6a661859fc1198cc83e0dc42cd937b066cd0327364e6c9ad36a28f9b419d1f4d97867df6fa4e197348cd96b4b5b094be33b99b1739,0xcb96bb2e5cb972e5cb972ded96f68c72d353fb06318c6318d6f97bef60d6fdc7b063f62558dcd6373ac63a6c6b18e6d1ac74808c638c97f2fd9dd4b9632fc7b8,0xc683378f352e5aebdc2f68ce02bbcd2eca02bb370cedb0cf2e5cb972e5cb9c465cb97b094b733c5ce65bdae70965fd3835cb97de24b9706b96227db113fb25cb,0x12853808700538028f68a6f709e5cb972e5cb3b148a4ee1397e5fcb9ac6797498cf2cbf11388f65ecececef809e5deca5ee5bdb7bbdbdb7b7b65cb972d352f9a,0x134d469474f54f2f0cf3b8cf54e699e09412d8d84a951d84aa4aa4a2e8ba706e0de13a8a53b0a53a0d4909534bdaf69d9d9db992dedcc2c96050a4127325814,0x66a879a7717399dc8a7612bdc2697eb7cb29365949b2d6f113444d5bded14dee137712f7dbe5a5a48ececed43cbbddef70f6dee5cbbdbda770f9f97c06a12a8e,0x11c5ce6b18c631cc0c6b7b6e354df9d635bd026cdc2318fd9420d63f9fcebee8a2020141bb4634ab2958ca2d1449cc96f6e6164b02852093992c0a4d28a1e6a87,0x62e72318c631cb2358e97118c69370229a92ac6b7ee3d85fbb6b18fd9428d633b3bafba289144ab49daed18e337b9a9563b17ce7d1f9d6318c6318c6ed1ec243,0x52ae82172373768e581ae811ad26e44533a0a5552fe6019e8019cbf9fc6b3b3bcbc0a24512dbcbdeef758ec49399f864a31a558dc8c6318dda376d63d84863,0x1afeb2822bfaca24dd08a67514a13949e6119e8619ca14974909496527afe73b3bafebf8021d94287650a1428512295fa57bbdd6e6b4a54149cd06325aa9ee5a1,0x45e9f1bc6c0a142850a254c10eca1448a71a9149ded043b73259545273438c97c9429e76122890a62e7251c9dc2aa52b29e4ecedcc96050a14afe15f94afca08,0x1a6e69a54e0002900f32b0fca387e42994a7e4efe0b8bd381428538d808e3600200081c6fc40a6dd88b8bcec34e13949e6a1293d3294e5cc43f27293f1b3d317,0x64af6c07e7f5349ed3ba70fc5f4d539e997e5cbc2f97e6ee2331997bedf489e44f2ffedbf9be594ff3adbbe4bdff4837274ce91997cbf3afc70a98b8bd34a9b9,0x12ffc9b4dbc117179dc69efb7d348f78936691df539c465ad2d531717a65f2f97ca5222953294deda187e4f400efa9d12fcddc6fa98b8bd32fb9397cbee242985,0x8d43d652729ec1c64bf82d427a62e2f4d2a7173977069b9a7b0952834e00092c60109792b8fca5869fc8d469cbc97f05c5e997df519b4f897e6889b00114d6f,0x8f8daca43e791cc0ca40a407173918f61218c7ec1d8a7aa981aa79486b18e8a1adceb18c6318c6318ea11ac631adede8ee2a9cf6318fd9bedf0c72e58849594,0x455cc2b9857300734e0095300400762f94c8fc3d80000373800c003000006fc88c631fc8037c22e2f5539b06b80403d8e758c7320fc9bc6b1c005c5e9eac3594,0x2645db117191b0d32260a8a62e157e05f21a80454c159444567d1858b8533c0c2990b4c0c2ccc30b4b0c2cb630a2b0a29148a8a8ad0e2e68e173418cfc2e69e1,0x18148148148148087221212a939a7864b01022021c884843988db102046d88db49bf1148954a02044f338cf4e8cfb62044e76779781448a25b609b77bbd9829,0xd6a1dcadcadc1cd9c46fdbedeebbee588f67b3dedb9d62560654026436eb76c23711b9f97004c304ac36eb76b9d56a113dcd03278d3e3380f9f216db6e7b797,0x944a62337bf52c09091cd79702a814abcb5edab1d8bedaa449d520bd8181538e3b1d32db2f79e0603cc73a79a6702b796b796bf71d8e1fb5ebaa65efb65727db,0x19d618cf3c633cfdb5b8d586319e7efac31c8df91bf5b9ad2a945273550c977c7be226063aac7438cc652704453530a5ed65ffb3fb3cc464ecef6f7eb76a4512,0x47558eab983ffb708459570adbf597f5609f3cc46747c56defd6ed4b8d3d2988cdeef6b1e79e79e7ff679e79e79fb79e79ffd9e7ff6318cf3f473cfab4563cf,0x1f67f7a1d147a28b1ee58acc46ad04691d0e356a33a2a71bd1bda42ccfeb0b06e5bd61eeb0f7587bac1faf587bac5fa36e8e4d1ffbaac4fabc563ffbdf5a636f,0x3e551203eaebe58bfc12204135921a23f88101a4ffa6e965a1da1ecd9687687b3270cfd0f3c8e875aca2aca2a38145777bbddb2d0ed0f67a1dfa1f75fa1fde87,0xd63c62d5b6b5deac85eea563d59a8c6b49aea663a132d082082d6189a8416e6daac544d7ea752b3a9fc12ffacea567527ea06e422ea753dfaf1d020a0613d09,0xd6564f59593c86a48904d227ac9eb27813489c8904d209b621209a122b26ae4409bf56561356567e262fc826aeb041308acac997644edb5235d724bb5f7ffae4,0x2bbd2ec9a43c8726ac2690f5921c9a79720989a41313134826904d5959584d584d21e4393563f8359595959595959595959584c4d584dd748790f2099a93b527,0x377ab59abd2b3acfa6ad6565dd6565df4bbe976ba5d6bf4e9d357a5dc3545e72e9abcb5704e1d356b2b2bd5aeb2b3561d2bd5afa4356177bfabbf770d52ff4d5,0x110ba49fe223f34b6102b2ead3ac7eec70a4fa2dab59d67abab59d67ab584559ab59d67ab597759775959278ddd65dd65674d5d5d7d5d5d5acd5acd5d7d5d7d5,0x1ac9addb5d4a923fe097f8c755f64667e7fe3c6c7daffcffebdbc9cc47a572e265015d3e99746a6eefbe8e7af3d7bc1a793ee4e29a331f45ebabbe2744d308db,0x4ffecf3c9f727147afb82e05eb0d83fbd7c64eddc15938a5fd17f4d7c447feffb82dbeb1e2042dbb1c2aec4cd0ff8fffbd239d7ab1dd65fe2a56a557d7027f4,0x314689158a4bbc97792b723cf24dac77ae468a29b668d8a9b779b58dac3449b15364ac4ac4ac4ac498793ab89e48a9e4b93c958f1a5898536b139909b589affb,0x1fce701b9fe3b03b5e09d8554f7fa59fbd70c4efa761ed67bfdbfefef6b21f6bb14ba5d70edac5715d70b85c2e3fb3b9e775a51115ce15779e79e79e79277589,0x868686cec78687072dbe3af6b2b3dac3b6e9fafb8706fda623135276ac9dba1bad6eb792c8f0ec874f0ede1f807fe78f4834fc98078878f9c36b61b8eaaf9fd0,0x9e7f9f3e7cd7a2b1e7d46934d4b1e79e79e79e7d823600ac79e7c0f82c7a479e79d84cf3f1b9a4f3e758fb2c4f3cf3cf3c3838f0e0e58112df4ab37d60e0d0e,0xbd8055cab8cab95796eaade8833c62cfec63a8f5efd7ae78e60bfdb757791bd5e772b1935bb6beae4cfaf57c0feffbe95f575837cf9f2d2a79e79e7f9f3e7cf9,0xd7d5d6256f048af44f3d801bbbe0d76a48b62b1479e368f3f158a80fcd4791bf2c25b51d61b531193d99576e7169dc3fa4f9393597e385810dbc3b7d8b5d80,0x2b4eb1f838d31ebaba7e3850c41b5b7d8b5ebff5ff1cb7556385db7e2863a8f5efd75f8ebff678c719fe77ff3ebfabcf3a1935bb6beae4fff1feb27fbfef061,0xe8e7c0f82c7a479e79de10f3c1b9a4f3e758ff563cf3cf3f9a907f3437779ad7f7d1cf1b4b1e79f8ac5554f751e5951d61b55f0d6368442e11af59fe223ee5d,0x2619e65903cfd74e227135cf3cf3cc3c5563dc9e79f9b88d1e78af23cf8558fccc563fcf9f2d2a79e79e7f9f3e7cf93cff3e7cf93cfa8d269a963cf3cf3cf3cf,0xeb21ef6257818ed726b8ec0c70f5d75c029aeb8fb2eb57db33ed71d8e9b2375c72675d4f3cf3cf321e644163cc3cf3cf3cf3e066beba713ccb2079e79f610ad0,0x10d0d0e0edbe021af5eb9898c03f5f70e0dfb7006d3d21ef627bae4d4463b2591e1d90e9e1dbc3f00ffcf1e9069f9300f10f1f386d6c375f7fb437edc75482f14,0xa9ba435a02958e33c069634263e6918d23f09a2b211c8e472396659d92391edf13f3fc73f78fecb08c21fd9583838f0e0e5a52190391ec4583834383700f0d,0x5081dbc3b0583b001f21d925319d4de7888a6f5e8ac8ab1451538d3f754de0311fd78a6e3ea6e3f38f8c7d263e3e3e1e70d9b0c1050b106a1aab186036378444,0x11ff23f01f9c7de1f34a125c26c623118b5d47de1f9e5f99d9edde5922f64c9bc3b09c07f798dcd301f84deab781d3874e1d3874f12c0383a70e1fbd44fe01c84,0x11bcf9f3e7ca2bbb018ec213863781a61098c104105628d2598231018c5670cd860822391c8e4732166d89e6c91c8f878e1a30fe84425984f09fcef379bc3179,0x19c7cd3ff26484f1cfd71f1f1f0e7e1a1a1a6208216ff8b7fc5bfe2dffb25a5d9321d3f0f2e16ff8b7ff1113f5b1f24bbcf9f27c0682c7a29147f94864bc8c8e,0x1c953c76a583839b43a70e9c3a7c7d5070707c1cdb8989fd5f6d4f541d2b8ce7139e41c4f255874261f77c3a13f9e1b66086988f0dc871381047f5ce263e7131f,0x6a7b7793b637abcd53b6b6a3b254f64b345ede36bdbc3154db09bd53d09b6b6d4db536b687cda1f36bcda1f3de509366d84e62df9f7de316ba87cf36e9a3f30e,0xb6b6a3963cf3e0b1fbe79f52c79f09acdb536d4dada1f3687cda79f640ac79f3ad06d6df32c81e7b687c1f36ac79e79e79e79e79e79f8a0e1c2b1e79f2db6a51,0x6322b8aec038cd238838e69b21041054830104756116440d65c8459ee888ca2a606fdf840c908fc30f5f98450860310819ba211552d558ac92c79f8dd682c8e,0xc28c5acfd781ae013b6f606baebf89354259d4c16f5c0c0de6fbd483101b1daf47b1d498faf888fe223888ccc7e34962d412c081034c0dfb7c6960de223d719,0x1e84e8af42bd0af3bf5d79012437c9e1a273516686b2e4b2586b28d3c6451a799a8a34f0abbdcbce5de34f334f64c834f0d0d13cb93c3d75c0a83b5679975c0,0x1fd3fbfbd9fd9eb6b570975c3b47dd774974ba5d2f176ccd42ed9df2d8c2e70abbea84c3b5de8af3bde8578549db0d1314689158a4bbc97792f0d122bcb5e84e,0x534c242cf5f08ed71fd2ff7a32f4ecfed65ffe9fdfdecfecf5ab81a5f691ac5715d70b85c2e075597fa7fce738dcff1d4d3090b3d54f7fa5fef465e9d9fdacbf,0xd8ab97fa7fd2e0ce3b607f1d])) (by decide +kernel))) (A (f8 n44d8_2 (Y n44h 418 1024 [0x1a7bd39b739bf70ffd7ebedfb63af1fd7fd7eb355354dd5337f02ab8e26f9aa9aa6db4db4c3d6bf9d6bfc48f4dc3f1e8869bd7df5eaf5dafd395ef88ff8da06a6,0x5bd66b9b737f324a0d4dafd4df5faeeebf5fa6fd7ebedfb63d1ea6d36e13d7a9b4d1eb4d73d69aada6de769ba75e6ef75b4deb5f2f45dbbf5eb63e3edf8feb4e,0x1d6bfeb38d6b5f5fa8c7ad6b68b5ad69aaeeb4d18f5a142b5a5c7d6b5ad45775ad5534d575ed4d99333775bbadaa69aad69dada735da6d4dccddb51acdeb6b36d,0x1fd4c3d69bceb4d1e8f4dc1b9a4434de9b7d374ed374ed348edb6a611f5755db122e086b75a72baeaa69aa6b5b9362eaedf59b575a22dd3b5ad6d2bae71a16da,0xb5ad6ddad8d6c06b74d6c6856fb65f8bb77ebd6c5a2d6da2dd69d4f7a736e736d70b66aa6a9baa66db02a6da66cd54d57d7ebedfb63af1fd37ebf5f6d9b6d4da,0x2e8dc9775b5755db162a6b5ad6abad81535adb4cd68b5b6ddad6abaaeb4b64dba6bb59bacd71e2afff6fb5ad80dfd37da3a9add7535a31b5b9ec46b4636b450a,0x9405037d7bbadf26df26deb37acdb7bbc9eeeeb7c9f26db9b70f47d7bbbadbc36d7324a01b63576372e481b7f6f6b37acdec11ad74c3779b56e4f938e0ad85,0x2dc1b6e9b6ddb736e6db6f74a0283775b59bd6d66eb89eb6b75eeeeecc9dddddd8e63755d6f5b5b5b59bd676b3b5a05876b6b39bd676b39bd676b39b992504c9,0x1bdad0842f786f7befdbc2353733776eedd4dccdddbbb6d6de75b68b5b6ddaed66dce6db739b993806db6fdbf6fdbf6eedb6dc20db79f3b6d8a6ef93779b6f59b,0x55d91bad35cc2f75ad862f96b5627502859ad5534d50df21576facd6dc4446f90b6db6d6db7cb5b59c2ed61ca39447ebf5ad4446e2223947288dcdcc6ac3c9fd,0x1dd15138abaa063626050b046a9a6a9ada8e2a28bb77d6b961b98e2e48b1a2e68168b5add3b4ed69d76c39c88ec9d6b5f5faffd691ad6b9e75ad663b275a1abba,0x168e418ef6b4210bdebde050b2fbb54d354d6d590376c7585b99237446ec8111116abaddd1d670ba06849ca39447ebf51111b12222394728cc26370c0e41fe43,0x1be3e9bcedb6279f4de9b3ba6e9df6dfb769b972fd534d536dd713bdeedeb3779d168b759d772bbad327017c05febf5bdf76f085f3e7cf3b01dd5d91b25f57,0x6a6e66e6589d6e7664b702a6b6d3372b72b5b6e56d534d56b4ebba34e6dce6daecadf6db2ea6cbfa9bebf5f6fdbcbafcbfa6fd7ea59b6d4daf5a6eb31ad36e13,0x25285bedb0b6d30fc09bebf5fafd4677c7e75bf5faf6c9b6d026d77043bd0dd6a2e68689aa4a5324a6d9dbb1467bae27549b3b3ad638df6dfb198ed11faa69aa,0xe7d4d068ad69bb0c6b4dfbada6efa6e9da6e9da6eb5f54d35554d3553344e94a9d992529b68150c750dbb205a2d16d534d514a81e06bbe0a50c52869d18a5346,0x1aaa6e66e4d8bb77ba21bb1e2a6dd71336f936ea86b6dbb6a9a6ab5a75e11a736e736d769bee4c24db536bf537d7ebedfb75ac6bf5fa6fd7eb9a44353676db13,0x1d53d95eb5b5ada2bd15eb5b5ac92565693a2b2b8361d3d95fde91efeeee8e8e3d6b6b4d4d6d6d0d5d9a976c0f5f47adac2b5138abc23587a562b2b92a4eaa9a6,0x1643af1d35cd7375b5b5b58afa3f472bd6b50fb43edadadadadadadadad3446b6b6b6b6b53d95a4ddf09257adadadac931dc24abbadadadada72a3f67160aff6,0x636ffa68fc6d534d554dccdcd31badeeeeb7edb08cc3e337d7ebedfb635346668b45adb45a23f54d355ad39274e6dce6ebff56b85a33372ccdd374dd36dd36d,0x1aaaeaea1bb3b3b122631dee36d710489b7e057e055f5fafd7eadbffddbf5fa9618157db48ff72f6a168c71a2eda6fdbcec38377b089ef79b7bb65e7015a14913,0x8f8fffbbdc587537df91fef530fdf53e6b5f7b4dc3f7b0d377befe3e3faf8e0be15d3c47eaababaaaababa9dae3bbb0e0553ad97b3b2f6a68c6d761b4776deed,0x3e3e3faf2caf74ed7f89d69caf7f5afa44c7a98669845b99bbc1b86b3771ef9d9bc7c7dbf1f1a699dad3b5b4e6dce6fdc3ff3272ea6cbfa9bf5faf869b87e9bf,0x237dfa97db44331fed0345e3bb771b63f1fb7f7fd69c3d39b739bf76bc7ad6bf5af6fdbfffff77ba6bcd76ef337e31ebde26f98699da1cd7d686dc3e0debf188,0x469a6187ac6d7c1318634e8de3704ffda29be04cd14eceb45f3a3f9df1fffff8de36610d134530f91c5a299a2f9d9d1a90f3fe71b45f8d478f8fb45f82c31da2,0x1fab60775b1bea05b9044447e7ee8c70ba4ca3944444447ec4c82320888e51ca371b13248314286222324822d134534cd10e766987ac631eb18c63c3fd7e3f9df,0xf8d34ce9a75f911cdb9cdfb87fdcb8cba9b2fea6f927ebdbf6fc7c7ffc2b82fb8b0ea6fbf23fdea61fbea7c9afbcdc3e0ddefbf8f8febe382f8574f11f19a61f,0xfd7ebf5fab6fff76fd7ea584b55f6d23fdcbda85a3c0e23641b6f5e83617bcd91b20568b28dbfe9a3e15a334c22dccdcd90e6dcbe61bb2207befb89bc7c7dbf1,0xb6b5d022b568db595a74f8ad6369ffad6aababaaaababaa6d8bc9ad78b553ad97b3b2f6a6d7f092d982436f5db7bb6aababaa329ad25e97a364651bf02be5aa,0x37b4e6416d161ea41de15abdabdeaf6ca329194fb25e97a328ca328ca495ad6b2b7ad699da6b595756f5ad64acad3f6b29ad6b5ad7eb3eaad6a95951d4557048,0x2acdbb5ad16fed57ffb5adf6ddbe92df6f3535a0f74b5b0c4db1ae6ab35ad94b5bf42b5b1ad0ad6fd6b635bed83831de1de761c8ed78b0cb60b058639077850a,0x2dbde9f4ee6c19ed6b4e2bd3bebf518ccf520f74958c720dc28539ce94e9c2850aad4ca74e142b42852b94b43b2b9ba159add3ab35add3dea6b676a6b525a92d,0x6afff6b5bedbb7f0c86fb47535baea6b4636b73e88d68da29ad6e9ad8d6c181adbb5b6bc46b5ae856b7da71d58cf747d3e9d5b4f555d5d4ada756d3df4ed11,0x3af93b8ee3e4e5e7263bde5656bab2b5ebeb727c9db11393560b7fa15595a5e77bb738e71dad6b4e3b6f535b3b535a2d566ddad69c738edaee1ba7566ab35ce8,0x1dd38eacacacacacad79d9dbab4170acacacacacacacacacacacacacad70626507277282fc9df93bf2775656bab2b5f93e4f76fbbc9eeab5d5ae3d1f277d77c36,0x222222d38ed3e48ab08e9e0d849ca39447ebf5b12222222394728e0503624720c62850c6c4c96242850a93046f3b3b756bceab4edef7bf2779d1e4cedf763c8,0x922448acacac9249595c1b0cac97d9247bfb2b2432580c2b15ab425f62b2b2b12195c250ac648648512144864b58acae76564aaababa9adb8dc455855a6f8dd,0x380600489601801256bdab12244892b125624acad384125624acac564b00e8f801256565656498f6124e3ab1224ac49cf82b2b245648ac92b1256245648ac912,0x6fba636f6c911a8f8d5f5fafd7ea35346a68b45a2d1688fd55757518da108d2498db4636d5f55ffab445a35372d4d80d80dbb6edbf606078e9b034d49c593692,0x96894b5eb10205f1388102f12de05c7b7896f6fc40817c462040b962d12de25894b5e05e05ef7bde011ee47817805af0225b962d7aaaeaeaaaaeaea9c62e636,0x1894b44a5a252d1296894b5fd1031288112c01ec4b6fc364e21102d682d12fa2894b4e517896e3d896c088fa30e8c36225bde258961182de8a252d12dee5a25,0xb7f5edfafd4b0dff157db48ff78cc542d18e345daedbc383602af375a6cd056858f28d1f8dd7ddb39c0f6251e8f625b0623f8c5230f88947a3d8962584a0b7a2,0x3f65698dadeb549ad636b5ad55757555575753b0c63761d9315371a8a9a31b5d86d18a68a14daaaeaea1bb69da3cb43d0ad3751e4df7422bf8c455f5fafd7eba,0xc1192651ca2362446a223208c82223a1b1324831428622232481605823256b256b597ad6b3b5ad6565475bd6b595ad7eb3eb5ad6aa69abfdd5cf2ab6b56ca6b5,0x23f123110d5effd7ebf5faffffebeffafbffd7ea3d50f543d50f55e3ab3c8abc7e586356a3031d43e3d50f55ac75ad5d5d6b5b8dc479315a3b9044446b2a7c91,0x2af6bee1ffafd7dbf6c75e3e3e3affafd66acd56eb33779408cde3519be6acd5ca330c6318c6223f1888f8f8888c70f80c7fc8fc6318c6318c63f11f1f961abd,0x1d7e8ba3d6bc537af6fffffddeebe235ccd31766bb7799bfe47b5389be61a676b99a778bb77dd6c7f9a8f8ea3f06c7c6d8f8fb7e3e23fad39274e6dce6f551f1f,0x44444444444444444444763811111111ca23ab976a68d41bd7c3fc4e86df376cbbcb63faf1fc723c7e5df6feffa72bdfd7abd71774ee4bae6dce6fdd7dbf5af,0x1b91c8f71e46ae81808888f89118f232e9779188888888c44450888f222222af44bbc97792e976fb176fb1744447422223711974ba318a14311112edf6bec5d,0xfcf117b05faed82c289023228c862c17bd82c10c442f191c583208b05ef60b0573160c7e205e05ef7bde040be49102e577b05e05e05ef7bde016b8f605caef60,0x33327464e5c98e6dce6fd9397242f8f91fef537df961d4daf927df57be0dc3ef37af1f1fc563e785d382fb28c9dfa9bf537c93f5edfb7afffc263e7e9df193a4,0xebe547ef5bdf06e1f79bd78f8fbb7cf0b50bf2bfa9bf537cacfafb7edebfff0a8f9f5f9593e4d373cb73373cc2e4b71725b2c3df92c4deb36f9edfae4f961a6,0xfcafea6fd4df5fafc1b87b7afffbffd7eb087d669ab56e66e7a8736e6530dd9515fcb626fc7bf9edf83edf59a6acd3b2f88e6dce6fdc17c7c8ff7a9befcb0ea6,0x1fffff77ba10facd356adccdde0dc24addebf3b378afddf6fe1f59a6aeb4e92e9cdb9cdfbb5e3e47fbd4df7e587536be567deb7be0d8fde6ef78f8fdfe785a85,0xdc7be766f1fb9fb7f0f1a699dad3bcf69cdb9cdfbb5e3e47fbd4df7e587535ef9a9f7d5efdec34dcfbda6f5e3e3f7f9e15c17e3bf537ea6d7ebefaf869b87e9b,0x5bf70f8f91fef537df961d4daf9278f57be0dc3ef37af1f1fbfcf0ae0bf1deecc65d4d97f536be7e371afd66f5edf8f8ffcf77c708fc269a106e66ef06e1e79b,0x187fdbda6f5e3e3f7f9e15c17e3bdda8cba9b2fea6d7ebc7af14debdbf1f1fff77b847c669845b99b9ee359b9acd961efcca26f1f1f6fc7c69a67464ed68e6dce,0xfd7ebf5d37f5edfafd42b47f5f768cd308b7336ec36c6ecdd9703df99c4de3e3edf8f8d34ced69ceda736e737ee1f1f23fdea6fbf2c3a9b5f353c7abdfbd869b,0xab48ad78b54de8f53525b1b79aacdaaaeaea8ca2b497a5e8d6522b328d2c25aafb691fecaea168cae3641b6f5e8360ad79b235946502b4559946f95d7cb55f5,0x5b235ad6c6f3535a0f74b5a2d735aeb5ad91ad6bad8d8da7eb6347535baea6b471ad498d68da29ad6856b635bf5ad8d68b7fdbfed6ffb6aababaaaababaa7c8,0x168b45a2da69a69098f4a9054d169a2d3f6d1a47ec564a4b1e949098ed49098ed52a2e76e7a2b1dbf7f6d11a7d269fc7e2afafd7ebf56ffb7ebf4b1db3be93ec7,0x1a472c11bd945d8723b5e2c239bc088c1188a1bcc8632ca3194fb25e97a321182e8c65ca587520ef0ad5ed08e0f1193295534d55534d53ec29041295179d2aa1,0x3f615169a2d24aa4954eba4691a58f4fdfd84a545cf4e7a2b1e9b520943489298f493cc763d236ba69c820618218630a1a8a3248dd1e9186a58f4ce8d9d40cc7,0x359a6ac64e92c736e737ec9d2565e16a3e17e57f537ea6fafd7dbf6f5ffe93f27cfafca854d23154d345d6308252a28f4a18c208745142a8b4d34d3f6131e952,0x7e3bf537ea60bf3c285f14debdbffff93e7bbe3ab34d5ab7337424495b9256cb57d266f49f9edfc97c7c8ff7a9befcb0ea6d7cacf1d6f7c1b87de6c2f8f8ffdf,0xb7ebf5934c146dccd850adc0ad8887bf3a89bc2fcf6fc578f91fec2cc17cb085982fc93c285bdf06c2fde6c2f8f8fe731e34d33a057058e6dce6fdc17c2ba785,0x1abeda47fb73a85a31c68eede68e8ee8ec6ef60e70bcd841b555d5d4373695a56946a2610512d695a56856c6942b4b1be78f5f732757d7ebf5fab7fdba6dff5f7,0x1739b6bb59a15b1c15d1bf02bf02afafd7dbf6db7ffbb74dbf8fde6fd7eb555d5d5555d5d4e70513069544b993a9a78f53544a896ee8dba3ba3b06c37b0696173,0x1afd6aababaaa6eadbdec1b86b3702a6cbda9a29bbadd1d6e0d86f60d2c302afb691fee5ed42d18a8d9138da3a3adc1bbd86f5bbcd841b555d5d42a2776b6b39b,0x30834b0f2757db48ff7c9d42d18a8d9c98da3a3b06c2179b0836aababa8544fa5656d2b421a6e959a15b34155a37f93aff2757d7ebf5fae9bfaf6de68febeedf,0x1fafd7eb66457ffffc7ffc6bff966ff1f6feff5bc7fffe3da4d7febe3faf7497e4bffed6b7dbfffff555d5d5555d5d5bd80a82b0ae4ea68f26a68a6eeb74760d,0x16e71a937ddeb6d5575750f5ebd682518c50a1b445bf6daf235b1f5a96bfbea3b63b7f5d7f218abebf5fafd5bfed689b3bfa947ceb7ebf5c7bddfd75ff1d5ff5,0x8bb08da368c6d5575750888858163445ad7689215bf96be357d7ebf5fab7fdadff6fd7eb555d5d5555d5d5ac631eb18c7508eb6eb11168b6d38d7aea111521e7,0x354651aec97a5e8d65235d0b1a15ac9948d7442c6fba515f2d57d7ebf5fae9bfaf6e9b7fd7ddbf5fad55757555575750888888d4d1a9a2222d168d4dcb536d28,0x1fafd5b7ffbb74dbf8fddbf5fad55757555575755110d7646bb78b54dd122a6a4c6c8dbcd6bad2c25aafb691fef438a85a2931b20db7af41b06bb79b236aabab,0x1817815365ed576abb1b235d136ed2c302afb691fee5ed42d15763641b6f3a283617bcd91b555d5d521f89b2c481605815b02856856c8142c6fc0afc0abebf5,0x7ddd8abffd2a2affad4f1ee7ffa4c7b3dc9fff3db3ffe723dff6826ff1ff9f3dbfbfffcff927cf705f9fffffff3dcfffffffeaababaaaababaa898bc9a343a2]) (by decide +kernel)) (f8 n44d8_3 (Y n44h 418 1024 [0x123fde97150b44e3c6c836de67b8361b09de6c8daaaeaea91044d9e240b02c6c0ad0ad655d449f76680a1637dd38afe39157d7ebf5fae9bfaf6e9a3fafbb7ebf5,0xc05dc0ebabbbc62e282c223dc422040bc62e28802385c40816ac2ed7702aababaaaababaa8a8739348867bb362a6e991534e3c6c8d67b6ec26d2c368c55f6d,0x1ad46b5bd6542d68b8ebabbebbd757632440e8303ba2bbb0e064181cfe33b81ebbbbd7457647238aee21886e36885de710bb5daed76bb11495d88a4ded1034e8,0x1ad191793757898d46a351a88ca888ea230a88deac011ad46a3519511a8d46a235ad5d5d6445112640b02c0b51111950b5111ad72d6a3568ab2b7adebaa8d46b7,0x444462230111bc2222222304444444444444463298824bd2f410a22222c86088888b2182394444752048af620d5ed08888dc7422222ca05c401656aeaeb5abab,0xc2a22d88d6b575751513ba4b25736e73616a2d8b72b570d5bcb56c6add5bab6db6de9b16c5bbb6d8d5bbd5bab7511111111a3631049882f1611111238888888c,0x8c7080c288888c111111ca22223bb9defbd843f2be844446e22223f95ff2bd6aeaeb56eadbdec1b8495b16c6a2d8d45b9516c7516e0d8b779b1ad46b51a8d5b,0x4467fe51ef11ef9e57f3bfbdaf1f1fbfebfc7ffd97c111111117380e1f90c44444444460888c4477b01111bc222222222222311808888888888888dcff2fcbf2,0x1f15e3d78f8fdff5fe3fffafd08f0f088f0f0d1f13b927778b088f0f91c44787c467888fc461e237bc47bc47bc7c7c7c7c47c4787863293b92f4bd02f8888cff1,0x111e1e111e1e17618c7ba32c223c3e47111e1f119e223f118788def11ef11ef11f11f88af11f11f11e1e11bb6927789e87a15a0be22233fc47ff28f788f7b45e3,0x351195111d4461511bd51a8d65e88d6a2351d022a37a88d446b5ababac6524b25e97a05a8888cad444656b96b51aeab2b7abaaeaa351adeb51ad6f5652b25655,0x3ff5fae3deed75d6b51d6a23f511f1a8d6b34d5ff6eb76e56b5ad6b5ad7ebfa49a88d6baaba4b5d56b5ffad7ebf5ad6b5ad5d5d6b57575a422f2496f0d46a351,0x1fbf2c3a987e5678eb7be0dc3ef3767457f5289bc7eededf8af1f9e3f060facd3575a73b69cdb9cd85acf0bf2beed7fea6fd4dafaf8ebe29bd7b7ad7ebfff0c8,0x111a88ea37a88d446b5ababa8dd92525b898c77b8c2d4444656a235ae5ad46a3ac0adeb7aeaa351adeb51ad6f52bab713ad669ab56e66dd86d8dd9b1f23fdea6,0x19bf5a724e9cdb9cdeaa3e3faad669abee1ffafd7dbf6c75ff966f1987c7c75ff5fad6aeaeb5abababb5c77dd18d46a351a88ca888ea230a88dea8d46b2f446b5,0x9684b094612896bde206a710212c01ec25b8e08e22478171c40118100b42584a5a948bb77dd6c7f9a8f8ea3f06c7c6dcd59aadd666c8e2330f8fb7e3e23e35f1,0x5be4db92b7256dbddd66f75bdd53eef27badb9b752b03d84a3d1ec25192a075081dd184a322c4851b1c0e7903ba3094b16184b13416f45094b4252d094b42511,0x16e6ec6c7bb79b92b7256ef37baa753eea9d4ea7dd53eeb72592c954edeeced4ea7739e749627874964ae6e4ae92b9b0ae8d856e3a4ae53b9b281cf37baa76f93,0x33b9e10b8dfe4a8cf1dea39077a10bd79d1f1fbde4aebbb1ee4a160597bfd7ebbb7ddbdeea773ce794f2553b72573cdab1392c946de1b6eeea9f75b1e8f754e3,0x191a3c47c7c7c47eb34d5209c510324904c62098d3a37dd47c7d8f5209f8c23e3e337e4903026fafd7ebf516dbc7c7c677febf5acd355b6d589def76e4adc33e7,0xc0b25e97a05111118222230472888885902de15abda11111b88888c0a165669ab59a6ad2d13a4139ddd2098f91c4661f1e88cc3f264547f5d47f3d47d4aa2351,0x5c15cdc74736fc7e5be4706dc6e49c9c6fcf37e79b6dbe4dbe4db736e111111110a1640b784444444446088851118088de111111111110a22284444444444605,0xc83fcbf2fcbf21eea9d4fbb2491bc36e648d8f47249249391b7e786dd6113cf373cf4e47cbf1f91eec8dc6f4889248df9ef3de7bcf371d1d1d1b8dc748e91cdc,0x153c93953b9efc9cf29eb189f949f94e54ea7dd53a9e0d4f14f24dd8a7fcbf2fc94e353c8a79229e29e492492481648a753c53940e79cf72a7be62453c53f2724,0x16e66f7b3cf37237237c8f7bf1e6fddf9f3f498f9f3dbff3de34d33a3a7cf8e91d239b739bf74ffd4dfa9a6be7c9353fcf37af6fffffddee8a7e54f14e353a9e4,0x8c1111ca23bd1fc86492411111111111118223f908888888c1111183249249208888e51111bea0444479319241fe5f90c44464927dc27cc9a78f4726934d2483,0x11111111e1e1dec849f3fecbd24924e47be5e8f78fcf1f1f88f88f8f8f88f0f0c93e7c92492492788ffc01efe47b5f3e7dffe4fbcfbfdfffffe7c111111111111,0xc6964924e44757811119044704608c16946f0c832493ec9248ca492492481608c82ea465cbc8ea4925e4925e69757b4238444902c83e47fb83d3cb0c1e111e1e,0xc833458924979d2ba5bc164924924fb249232924924924902c9a2be75cf3a924979a924979d2eaf68af45702c9208fdc90446411111bd9477b212493ecbd29a8,0x605eb9b985ec9249249248b6249249249249a75639d73cea4832f3524934e7a0bdd589d58992419f7241924924e6f737b7b212493ecbd24924e79e7a3f3c8c,0x37bd2492493ec9248ca49249249249a817d737d4924bc924bcbd7d5ed5f5792059067dc9064924939e79e77b212493ecbd24924e79e75a8e791920c8124933d8,0x1924919493ec92492492492492f02f7e6fa8324bc924bcbdef781781792419f7241924924bdebdedec84924fb2f4a6e25e4924e6fccbde6e32419a3c4924bd7,0x333a4748e6dce6fdd3e6bff537ea69f24d4f14debdbfffff77b867dc906492492f7bdf7b212493ecbd29c897924939bf32f79b8c906418249267d10f36bdcf36,0x1fb4137c099a268bda2f9d0b5cecefa8a7545f3bffffe378c479ccd24934d2a88906e7cf1ec1b776e66e46e46c7e78fe951fc8f7ebb137cf9edfdfe3a7cf8e1a6,0x19d9a69daaa2a98cf3aa5f9fd49f8ea5fb274c44e8413f1fb89f3c8f0fbbd1e3fa647ebf0bfb89fcef8d34c37d8cc7ffbf638c1455036d5010c4a1894378c4af,0x64833ec9244997bf2fcaf49249067d92491949249249248164d7edceb9e752492f2492f7e5abda49d24c925a0f238da0987f5b8b41ae44d68029a6b41ae76742,0x8b1c428ae024908225044a08444444472281bee04444674758416bc916eeee48aec81111108944a0867dc9064924939bdcdedec84924fb2f4924939e7949e791,0xc8e91cdb9cdfb87ff2cde330ebfe7cf6fdbfffff77b8444444444444447dd88888d5f039c44445485486998dd082ddc910888888888eb111dd11111111fb1111,0xc89e40b02c0b02c840cf9e0405497bc2178178178142c1f2388cc3e5846619a611822dccdef460d8f8ffd1bcdc8dc8d88f78cde23e3e3edf8f8d34ce8e1f1f8e,0xebf19e02a415a3b083985816489e44f2058160581641d68cf9f1d880a92f7842f73c5f548bc0a164cf2108421f6127d150219e5ee780a90539c20e616059227,0x30dec0541d855a110cfb146780a89e2715a3b086f619f3c0544fa89f5b5ad086b5b5ada83af19f3e3d10d5f57d4217d5f57d6b5a99e4210843ec24fa2acf8867,0x8d246e42a4a29c87254972724972727292b9495c925c925ca4ae5252b9db9397eddb76c92e525d49752592e8af457a92ea4a93ada49d15b9249595c33e784210,0x19242b9a14285687a2bd15b976ddb393976ddb396b5a72edbb67292c964b2592c969f892c964b25928dc91efed25cbedca0d8692e525729258e525928dca24c72,0x8a1a4b93924c92488f7f724906c392492492492492418c63924922782a4927d83950c4f3d2492723e76a8e472489324936789248314287a76239d723924920e4,0x648e51ca47291ca492472edbb67289e0a91ca397d839249249249cb93924b93941b94728e524729224c7214285390dcbf6edbb6e5cafc891ca3915c92492418a,0xa97dfda9295410a4a4a4a4a48f6b25254befed492647849d6a4a4a4a5d1d1efefef238e8ea5f7f6a5afa3ed51ad4949494aef84949e8f1cbedca390dc9ca472,0x1fbfbfbfbd7f7f7ad489e5252fbfb5252]) (by decide +kernel))))
  have e8 : 232 = n44d8.length:=by decide +kernel
  have f9:=S n44cfg (nx:=n44x8) q8 e8 rfl
  have q9 : L n44T 9 n44d9:=(f9 n44d9 (Y n44h 418 1024 [0xb670c4d74313131313134d0c4d6c357101b1880c503aeb13550d4c406c21ac880d443131402391c8e47622391d888e4723cc70472391c8ec44762238f48e47,0xde05e050b0b5c8f08f72d3a89c09f7ec0bef65071bd817fb260881024c910204653ecfb1948102ed2c75d62ebbd7589a786921b286be18baef5d626268e1a28,0x164ca326520326524c864ca4e65ef7bddb88bc8dcc3a58179d97b3b77691d9d2deee942c0b236f11ba8902c0b02c0b2f02f7817689a268a04817bc0bc4f7bc0,0x6329f6f329f6f329f42b29f42b29a68a0b68b73a91daf7dd5ed37d1a70a194fa17e856507a599326508e59932653eb29f7eb2bcca1193facaf3292fc32652658,0x170e1cd82cc9d082ccbefdfae647d64e9444ec9c8864e4c327121938d0ca7339e6f16bcde47d93ede2dc9671e0b72ed23b5efbf6f160aca160aca591db29f7eb2,0x16da249b0edc408589e278b16fa4f166f61dbebb3971f5c082c4f3a304f16766ee1cf876fb13c4ff4b34704f13ce2c16766de1ce876fb13c4ff5c186fe1ca8,0x16923ddfbb76a397691d9a589e27695d787521dc87622050b07a59df8e48f08e47782392d2689bc513efd77a1a5deca1237af1c39fd8ecececca7d9f632901d98,0xc2668deef60cbefd87dfaca1f7ede7339e5a5f77cba70e723bb0d2bad1cfbb7863ddf2eceac3b3c511d9d9a589e2789e276942c0b237711e48902c0b02c0b39,0x22befd86f61f619f3c0544ff7efd15f610fbf7efdfb0819f3c080a81789e05fefdbef61f6f02f02ff6ff6e5a1bd811e05a0ec2b7b089c56f61f77b096a37bbd,0x5e78beedfedfedc7a5b7b0dec08e47dec0b41d856f61138adec3eef61f7efd65f7ec3efd650817dec24e8bef610cf9e108421bd80a87d150219e5ee780a89e27,0x1bef6127c5f7b0867cf084210dec0543e8a1ec33f5dcf01513c4f13ee8ad1dd1dd1ddec3efd867cf01513fdfbf457d843efdfbf7ec3aee7ce3d80abc4f7bc217,0x8fec3ec3e8fefdfbf61d773e71ec07773bfdbef61bd87dbbd9177e22ff6ff6e5a1bd811e05a1f7e8feef612cc39ef6133c39ef60464d96f7efd87dfbf7eb2840,0x3f7efd7da37afbc6f5f587d23ebfb1f77af846f5f28dec33e786f61f61bd87d87dfa3dec3efdfa31ec33f5dcf01b9b98fe8f7b0dec3e8e19f3c06edf7efd1fd,0x8f5ea81ea40fe42403d7674e1fb876fa907d1efd6f61bc87fa3ebb7d7a63ebe703d696120481f181ebb3710fd43b3db0f443f30f7c3d71f7ebdd03ddea41bd,0x1bcee7622923032e580302f02f7bdef01c408100605caef3bb9612391e0091c47a5a00bb408033c440803f6fbd1dedfe8d2a5802c8afe8fd9db218102e3d48120,0x22c85da3219e62321fb7990fdbcc87eb2164ca4064c8650864c8472e511cb945e88bceef0344ee008cbd111752060581b8cec72e519db7f0df440f13b8122777,0x1767619461da008e58237b28bd31f64fb78b08c170223060a81fa37866518ca7d92f4bd3eb264c8594169a32e52c3a92098bdf757b423044328cbeb285859096,0x5db100c62850f1008a48b4f1972c27023767618c50a1c2102309441f18831042305848e24712c2ecec3fa3de8ef47f46689bb0cab0c9d927e8fdfaed88190c0,0x60435100b2c9592587a587a5964961e962391c8e58b162d21c48503d80587b007a5872e511cb945d8631bb0e0e811852045d9d587676176188a118e5ca237676,0x7ede65252864ca4d10c99464ca7d64c9ea81eac91e8f564c1d0eb443910cc2c91e8f564ac97020b7a25925964965925964965925a188810dc40593007ab26178,0x12dcc1f1243d17befdbc599464ca4653ec97a5e8c994faca69a882da2dcea42bbdf757b457a2b65b9b3264c9941e9664c994239664c994768ca4f51194fb7994,0xc4b1008fa2391e2d86d8b69da2486da353dc4550edafbf6238d6deea858dec5f11447dd40810196beebee996a952c631a9cce79bc5af3d71f64fb78b725a1f8,0x16da2e86da04210ebc45711346b3cf114c6b6b6b5b5ace0c6a308d6d6b6b5b5adad6d69aa86d9a986d9b6d4451035035035035ad01c408118c6a040d6b5a1e96,0x8f4b3b0c8fa2391dd865b50200fe8f7bade8feea4487676d4d30eceda8ea193b6beebefd76d32d751376d406d9b68046023036dacf6c3d91ad16444f1ad0bc40,0x67d64c86318c6318dd8631bb0e1881b451ac34431bb3b0c62850c7a68b4376d3b2e4e87a15a5c9d2e4eb4d5c345a8d206d1344d13b6a00f42b43d40d40d6b5a,0x1bc231247317af7bcca329194fb25e97a328ca6a05f45afa92f7afabdabeaeca3264cbeb22cc9942cc994768ca4f91194fb7994fb79948e21932935432651932,0xde4188100aeead71e9681723dc8e478172d7768102f3ec40817fb7dedf7b7fb76a270204430ca015fdbfdfb015995e040bce65ef7af79ee8bc9f6f16bcecbd9d,0x6f7bdeef7c5d5af1f42b40bcecbd9dbc250ec447f11ec2b5eead79d9dbab3870e144810ad1e42b5eeacad0442b477176b21b2605db26f02f02f02f7bdef02040,0xe7948b17817bc0bc01c0bbb40817bdef02f02e577cf2b96b91ee47b96bbb401fdbef6fbdbfdbc6510205e6d88102f104328057f6ff7ec0cf26578102f79d9d,0xc02de27c4961e961e96f12587a587a3d2d37c0f4b162c58b11c8e47b8c77bdef776b8eeec38179d97b3b71bb3b0c77b8ef3b3b71bb3b3b6790c77b8f3ca098,0x293a8ee2326519480ca57864ca3e303df123d1ef8984e1da892a2478f123d1ef89f12e2c16f45e24b7892de24b7892de24b46910249881e2600f7c4c45102488,0x19520b729324a717befdbcca329194fb25e97a3264ca7d64c87a599326508e59932651da3294044653ede653ede653eb264c994d35b05b45b9d4922c5efbabda,0x960aca160aca7d653ede653ede6521d80aca4e7015941a26c994d35d05b4587a9077856af6a048d479102858ca400b2c4056527339e6f16bcf9c7d93ede2dc96,0x75eb91e063767618c50a1c4d102c4b911ec3b0e03b4d90ed0070f435d6bb1cc41c18ef0ef3b0e4fb78b0cb4ad058639077850abc16058ca329f594bd2f40b02c,0x1767697a1d862850c7a59d8647191c8eec32c376761fd1ef47bd1fd1ad1376761eb6ba31bb3b3b35d18c50a1b5d82a1aeca71f470643b3276faedf5aeb218daf8,0x172a35434497525d4975f74c87e8b2d4944742d8465cb2440ea06a06a06a4b18c3513d4631a80320c4081ad6b4318c6318c6ec318dd870cc0f5cbb1ac6ec376,0x7e8e5ca239728bf30fc44967189c224a5848e476d2048e23d2d3740bb0bcd0f2c50502ed35c7d1deeeef47ec961a8119ca0445dc81972077464b02008e5ca325,0x8f70dbaee1b0f5d9dd89d61dbefdfbf7efdfbf7efdfae5c7dfbf7efdfbf7efdfbf7efdfa3debb86d86c3d1ebb37313a43b7dfbf7efdfb13c40d138447d1f7efd,0xf27f610fb0cf9e02a27d7dfbafba650fb065afb086beebeea1d773e71ec3513de27d5fefdd7dd6f61f7edf57d5f5ad687b86d86c3dfbf7efdfbf7689fdfa3d,0x3bd1817bef610fb78a6046ff6ff6f0cf9e05a04723ef61bd80f4b6f61bd844e2b7b0761508421bd80a87d15bdfb01ec33f5dcf01513c4e2a0d8e4f7b0dec25b8,0x8bb0a1cb9477b0150fa2b7bf603d11eba22313c4f1388afbf47e8ef61f7efd1cb944544ff7efd15f7eb21fa2cbefd843efd11fa3d772e51e88abc4f78ce2fbd1,0x176f3d13c4fe782c0b3ec653ec65239d12878902c0b02c0b34d8c5a0d4931cbb3b69db5023b4081a89e044faf3da81a810285839728961238ef44b0ef462715bd,0x18142c2d08e476d63923c1e969fa399cce60409c9182d0730043ff1bd73fb37b3eced1f7cf3f50e724e91e7a1b8e6d04ff1683985a21586da2505126289861da4,0xd03022ecec2ec2f1447697a1d8627dd89c7f218147ec643f45948e7c4a22240b02c0a2305b28cb964a818de23688034140c091a1da476fca2789ff28ae0463f8,0xc0b02c875dcf9c7b076bef66f640b8e4bde10bc59179c62f028585848e24712c23960bc50b44e0e5ca30144031bdddfa3bd1fb3bc7dfc9fb87392758fca1c811,0xc5d12f672897b0fc29294bd2d08f0dec2d099e43efd908421b44f7bf61bd87d9f7e8c7b0cfd773c1d87bd9bd8ec31c831c2030b02cfb194fb1948ed3ec81605,0xf5d52ebbd75488e3d23c290f0c50312ec2975debaa4a4475223a93a30e3c5130a52b429292929294170a52a411c8e4723c970478d625ecff12f54a5ef5d52,0xfdfbf7d141b23dd1308f706df7efdfaecf245110edf7efdfb06cd9c23da3dfa2836fbf7efd766ea287876fbf7efd8c22078a1a24082391c8e4723a911d49fc8,0xfdfbf7ec1b23da3dc1b7d1a27f7efdfbf7efdfbf7efd7fa3efd]) (by decide +kernel))
  have e9 : 32 = n44d9.length:=by decide +kernel
  have f10:=S n44cfg (nx:=n44x9) q9 e9 rfl
  have q10 : L n44T 10 n44d10:=(f10 n44d10 (U 512 56 [0xdd0535c1d0f7003c1dd6e9b7db80a6a378140a078281d0a69749c10a6dc28140a05029ac0a6d83ba20f07b6a1dd8e8f7bb40a69f7614d86af73b3d785029b2,0xe8783c1d0e8503c14d56a429bf]) (by decide +kernel))
  exact hh5 n44B q10 (by decide +kernel)
def U0:=0xf5c2c200a58282
theorem B0 : baseOK U0 n44R [(0,0,1),(1,1,3),(2,1,5),(3,16,24),(4,0,16),(5,6,38)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0 : LowN true n44R U0 11 :=
  hh59 (show hh20 true n44R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],true) from mkMap (m:=0xca8753) n44B n44L (by decide +kernel))

def raw : Nat:=69175507784401538
def wit : Circuit:=⟨[⟨.or,[4,1]⟩,⟨.and,[6,0]⟩,⟨.and,[4,3]⟩,⟨.or,[7,2]⟩,⟨.or,[7,5]⟩,⟨.or,[4,0]⟩,⟨.and,[6,2]⟩,⟨.not,[9]⟩,⟨.and,[13,11]⟩,⟨.and,[12,10]⟩,⟨.or,[15,14]⟩,⟨.not,[8]⟩,⟨.and,[17,16]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,hh6a legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact hh37 (T:=raw) (Tp:=U0) (V:=13) (p0:=1) (p1:=3) (p2:=7) (p3:=31)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_128662__k13

theorem PEqualNP.Outside.V_meta_128662__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69175507784401538 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69175507784401538 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128662__k13.upper, PEqualNP.Outside.V_meta_128662__k13.lower⟩
