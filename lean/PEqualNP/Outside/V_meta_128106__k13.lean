import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128106__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bin,flipOp,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S = {target} ∧ proper target
  | k + 1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat),allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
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
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S,proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit,zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit,one,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit,neg,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i,bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg,BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [],w => w
  | g :: gs,w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin,bit_zero,bit_one,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b,allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bit_prime,bit_one,Bool.and_true]; simp only [ite_true,bit_prime,bit_zero,Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S',a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs,isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S,k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S,a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},Nat.zero_le _,Live.stop hp,fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool,a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs,Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b = roots
  | p + 1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R),Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank,Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b),motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s + 1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)),allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h; exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws,Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs),motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass,List.map_cons,List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v,rfl⟩ := h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x => h (this.mp x),ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h; obtain ⟨w,rfl⟩ := g; cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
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
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next,Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v,Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost,ca,cb,both_constant op ca cb,ite_true]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h => available_cons _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next,Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v,Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,← cx,← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,nc,ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe,bit_bin,comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa,decide_eq_true bb,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb,ha,hj⟩)⟩
  · simp only [decide_eq_true aa,decide_eq_false bb,ite_true,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj),ha,hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_true bb,Bool.false_eq_true,ite_false,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb,fun ha => aa (ha ▸ hj),hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_false bb,Bool.false_eq_true,ite_false,Finset.mem_erase]
    exact ⟨fun ⟨_,_,hj⟩ => hj,fun hj => ⟨fun hb => bb (hb ▸ hj),fun ha => aa (ha ▸ hj),hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid,kept]; rw [h]; exact ar
      · dsimp only [mid,kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table,bit_prime,bit_table,bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (bank.map table).map (nrm u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord,Bool.not_eq_true'] at hw; exact hw)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map,Function.comp_def,table_observe,List.map_id']
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S,v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots,v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
  ∀ p bank,Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k,k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots,Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt,decide_true,Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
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
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e,allowed u e ∧ ∀ a b,bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩; simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W,bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R,Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R,Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]; intro eq; simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord,this,Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord,this,Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh,bit_zero,bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh,bit_one,bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1,rootsW,List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,allowed u d → ∀ ka kb,a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩ => ⟨hbj,haj,hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩ => ⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he,her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept,ite_true,List.mem_cons,not_or]; exact ⟨hab,ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons,ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd,eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl,h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl,h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,kidRaw_len]
def nth : List α → Nat → Option α
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α},nth l n = some x → x ∈ l
  | [],_,_,h => by cases h
  | _ :: _,0,_,h => by cases h; exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil,fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc,Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _,fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws,Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs,Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P,Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact ⟨true,rfl⟩
    simp only [cost,c,↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v,Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d := e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next,Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def cutNorm (u : Bool) (d v : Nat) : Nat :=
  let nv := Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  P.contains (cutNorm u d m)
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [],acc => some acc
  | v :: vs,acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) := by
  have hp : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true := by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact av_ok dom hP (by unfold av; dsimp only; rw [hc,Bool.true_or])
  · have hm : cutNorm u d (Nat.land v d) ∈ P := by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got := hP _ hm
    rw [← rf_land dom v]
    unfold cutNorm at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [rf_xor dom] at got
      simp only [Bool.and_eq_true] at hn
      have out := avail_inv hn.1 got
      rwa [inv_inv'] at out
    · exact got
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat),cutRest u d P l acc = some s0 →
      (∀ v ∈ l,Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [],acc,s0,h => by
    simp only [cutRest,Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv),by rw [sumc,Nat.add_zero]; exact h⟩
  | v :: vs,acc,s0,h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h; cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add]; exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons,mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1,hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and,hka rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and,hkb rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0,e1,e2,e3]; omega
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v,Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩ := h
        obtain ⟨next,n1,n2,n3,n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_,next,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,bank,hr,hP,avD_ok dom hP hz,fun _ h => h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)),Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map,mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(mkPool u (initPool s.1 s.2.2.1) c.2).map (cutNorm u s.1))
theorem cutNorm_pool {u d} {f : Row → Row} {bank P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP : PS u f bank P) : PS u f bank (P.map (cutNorm u d)) := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  unfold cutNorm
  dsimp only
  split
  · rename_i hn
    rw [rf_xor dom]
    simp only [Bool.and_eq_true] at hn
    exact avail_inv hn.1 (hP x hx)
  · exact hP x hx
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z),CutP u R T c := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[],false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using cutNorm_pool dom b2,lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename,bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row),swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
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
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l,i < 5) {a b : Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h => h
  | i :: l,hl,a,b,h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename,bit_rename,(swap_facts ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l,i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1,e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r,(swap_facts ⟨i,hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n,bit p T = true → bit n T = false → ∃ v,owns v p n) ∧
  (∀ v p n,owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n,owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n',owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n,bit p T = true → bit n T = false → ∃ v,H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn; exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩; exact ⟨Finset.mem_singleton_self _,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩; rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩; exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row),(if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true,Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self ..,hp.1,hna⟩
        · rw [hna] at hn; simp only [Bool.true_and,Bool.true_eq_false,ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp.2,hn⟩
      · simp only [Nat.reduceEqDiff,ite_false,ite_true,Bool.or_eq_true,Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true,ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp.elim False.elim id,hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self ..,hpa,hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d = 0
      · simp only [h,ite_true] at e2 ⊢; exact e2
      · simp only [h,ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl,_⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a,[] => (true,a)
  | a,w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false,0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64),H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not,Ne.symm h,not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land,hwp,Bool.false_and,shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land,hwp,Bool.false_and,shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and,Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land,tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp,shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq,shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip,shl1_tb_ne hiq,Bool.or_false,Bool.and_false]
    rw [heq,Nat.beq_refl]
  · simp only [Bool.true_and,Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land,tb_lor,hwq,shl1_tb_self,Bool.or_true,Bool.true_and,shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws,(Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl,fun _ hw => False.elim (by cases hw),Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1,ih2,ih3⟩ := ih a h
      refine ⟨ih1,fun x hx hcx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc,↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0,Bool.false_eq_true,↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw,Bool.false_eq_true,↓reduceIte] at h
        · simp only [haw,↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1,ih2,ih3⟩ := ih a h
          refine ⟨ih1,fun x hx hcx => ?_,?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0,Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0,↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1,ih2,_⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha,fun x hx hcx => ?_,Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l,Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  refine ⟨⟨hp,hn⟩,fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn,hwp,hwn]; rfl),Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l,x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,tbF_eq,Bool.and_eq_true,Bool.not_eq_true',Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp,hn⟩,hq1⟩,hp1⟩,hq2⟩,hp2⟩,t1⟩,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  have ne_T : ∀ x y,T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1,hrest⟩ := h
  obtain ⟨_,cov1,mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_,_,o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_,_,o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false,Bool.and_eq_true,Bool.not_eq_true'] at hrest
    obtain ⟨hr2,hneq⟩ := hrest
    obtain ⟨_,cov2,mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_,_,o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_,_,o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this,Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc,Bool.cond_true,Bool.not_eq_true',bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add,Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two,Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv,h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two,Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor,Nat.testBit_zero,Nat.testBit_zero,Nat.testBit_zero,Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1,h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero,decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K,m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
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
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat),x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0,x,_ => by simp only [mkRep,Nat.zero_mul,Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1,x,hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_ => by omega
  | m + 1,x,hx,i,j,hi,hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x,Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul,Nat.zero_add,hj,ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge,↓reduceIte]
      rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j,← Nat.add_assoc,Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil,packU,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons,packU,List.length_cons,Nat.succ_mul,tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_ => by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj => by
    simp only [List.map_cons,packU,tb_lor,tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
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
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1,Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge,Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj => by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj => by
    simp only [List.map_cons,packVraw,tb_lor,tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1,Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx,hidx,htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0,Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l,if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v,hv,hvp,hvq⟩ := mono_row_difference run rfl (r := ⟨P[i],hpi.1⟩) (s := ⟨Q[j],hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩ := live_row_difference run (r := ⟨P[i],hpi.1⟩) (s := ⟨Q[j],hqj.1⟩)
      (by rw [bit_W,bit_W,hpi.2,hqj.2]; decide)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W,bit_W]; exact hw0 x hx
inductive Index (α : Type)
  | leaf (items : List α)
  | branch (mid : Nat) (left right : Index α)
def makeIndex : Nat → Nat → List α → Index α
  | 0,_,xs => .leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then .leaf xs else
      let mid := Nat.div n 2
      .branch mid (makeIndex fuel mid (xs.take mid)) (makeIndex fuel (Nat.sub n mid) (xs.drop mid))
def toC16 (l : List α) : Index α := makeIndex 16 l.length l
def get16 : Index α → Nat → Option α
  | .leaf xs,i => nth xs i
  | .branch mid l r,i => if Nat.blt i mid then get16 l i else get16 r (Nat.sub i mid)
def Index.flatten : Index α → List α
  | .leaf xs => xs
  | .branch _ left right => left.flatten ++ right.flatten
theorem index_get_mem {tree : Index α} {i : Nat} {x : α} (h : get16 tree i = some x) :
    x ∈ tree.flatten := by
  induction tree generalizing i with
  | leaf xs => exact nth_mem h
  | branch mid left right hl hr =>
    simp only [get16] at h
    split at h
    · exact List.mem_append_left _ (hl h)
    · exact List.mem_append_right _ (hr h)
theorem makeIndex_flat (xs : List α) (fuel n : Nat) : (makeIndex fuel n xs).flatten = xs := by
  induction fuel generalizing xs n with
  | zero => rfl
  | succ fuel ih =>
    simp only [makeIndex]
    split
    · rfl
    · simp only [Index.flatten,ih,List.take_append_drop]
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l :=
  makeIndex_flat l 16 l.length ▸ index_get_mem h
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl),get16 nx (Nat.mod d nl) with
    | some l,some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _,_ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_,_,_,kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs => some hs
  | (b,ub,vb,kbM) :: bs,_ :: bsWs,_ :: sfs,prefK,hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _,_,_,_,hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs => some hs
  | (a,ua,va,kaM) :: as,_ :: asWs,_ :: sfs,prefK,hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _,_,_,_,hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : Index CutV) (kwms : Index KwM) (perms : List (List Nat)) (nx : Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_ => true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts,CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts,CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK,tbF_eq,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} {ct : Index CutV} {nx : Index (List Nat)} (ht : TabsP u R T t)
    (hct : ct.flatten = t.cuts) (hnx : nx.flatten = next)
    (hn : ∀ s ∈ next,Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2,Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1,hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1,hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen,hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb,mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel,Bool.cond_false,List.all_eq_true] at hall0; exact hall0
            · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l,j < 5 := by
            simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset,List.mem_map] at hv
            obtain ⟨y,hy,rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x,hx,rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y,hy,he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat,(kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
                refine ⟨?_,ih hd.2⟩
                rintro ⟨_,⟨y,hy,rfl⟩,he⟩
                exact hd.1 ⟨y,hy,permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (hnx ▸ index_get_mem hn1)
    · rw [h2,Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu,ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true,Bool.not_eq_true'] at hkwu
          obtain ⟨hu,hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map,bl,Bool.cond_true,Bool.cond_false,Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1,Bool.cond_true] at hi
    cases hg : get16 ct i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (hct ▸ index_get_mem hg)) ho4 nk hi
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
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w,packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw',hu,Bool.cond_false,hall]; exact sub_allM_lt
    · simp only [vw',hu,Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj,packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,sub_allM_tb hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte]; exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,tb_land,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,tb_xor,etu,etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_ => kmCov_zero u P Q
  | x :: xs,hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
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
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu,ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [tb_land,sub_allM_tb hv_lt hlt_idx,eu,ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
  · rw [tb_xor,eu,ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hct : ct.flatten = t.cuts) (hnx : nx.flatten = next) (hn : ∀ sx ∈ next,Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hct : ct.flatten = t.cuts) (hnx : nx.flatten = next) (hn : ∀ sx ∈ next,Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept,ite_true,List.mem_cons,not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb,x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := ct
  set kwms := toC16 (t.kws.map mkKwM)
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hct : ct.flatten = t.cuts) (hnx : nx.flatten = next) (hn : ∀ sx ∈ next,Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a,ua,va,kaM)) (hb : WInv u t.mts t.xts (b,ub,vb,kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land,tb_land,tb_lor,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land,tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land,tb_lor,tb_land,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor,tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land,tb_land]; exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor,tb_lor]; exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb,sub_land_tb,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb,sub_land_tb,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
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
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat),suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst,List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs,tlWs,Nat.lor prefK sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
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
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat),suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} {ct : Index CutV} {nx : Index (List Nat)} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hct : ct.flatten = t.cuts) (hnx : nx.flatten = next)
    (hn : ∀ sx ∈ next,Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩ := hpre
    obtain ⟨nd,ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo,WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo,xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩ := List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ winfo,xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩ := List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩ := ha_ex
    obtain ⟨xc,hxc,exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa,exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1,u1,v1,k1) → WInv u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons,List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq,List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e]; exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons,List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq,List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} {ct : Index CutV} {nx : Index (List Nat)} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hct : ct.flatten = t.cuts) (hnx : nx.flatten = next)
    (hn : ∀ sx ∈ next,Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h => by cases h
  | s :: ss,hs,hl,st,hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hct hnx hn h1
      · exact levelLoop_ok hB ht hct hnx hn ss hs' hl st hst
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
  cuts.flatten = t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfgOf {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hf : Index.flatten cuts = t.cuts)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩ := hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) :=
  mkDagCfgOf hB ht (makeIndex_flat t.cuts 16 t.cuts.length) hc
theorem levelStep_index {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms} {nx : Index (List Nat)}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx.flatten = next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact levelLoop_ok hB ht ecuts hnx hI Wpart hs h
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart :=
  levelStep_index hs hC hI hnl (hnx.symm ▸ makeIndex_flat next 16 next.length) h
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList,List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat),(if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0,_⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row,bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf,sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩ => b0 | ⟨1,_⟩ => b1 | ⟨2,_⟩ => b2 | ⟨3,_⟩ => b3 | ⟨4,_⟩ => b4 | ⟨5,_⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1,h2,h3,h4,h5,Nat.mod_eq_of_lt (by omega),Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  match i with
  | ⟨0,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates,isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht,nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp,hb0,ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw,Bool.true_and,ite_true]
      apply bit_ext; intro r; rw [bit_neg,bit_W,bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor,hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0,1,2,3,4,5] E = true) (low : LowN u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q,bank,built,hit,_⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,isNot g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot,h,Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre,isNot x = false) ∧ (∀ x ∈ post,isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨pre,g',post,eq,hg',hp,hq⟩ := ih h
      refine ⟨g :: pre,g',post,by rw [eq]; rfl,hg',?_,hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg,↓reduceIte] at h
      refine ⟨[],g,gs,rfl,hg,fun _ h' => False.elim (List.not_mem_nil h'),?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i,(List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and,hi,Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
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
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil,List.headD_nil,GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin,List.map_cons,List.headD_cons,GateOp.eval,Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0,1,2,3,4,5] E = true)
    (hf : LowN true [0,1,2,3,4,5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0,1,2,3,4,5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64),C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p,hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW,stepW]; rw [wires_len,wires_len]; simp only [x,List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW,stepW]; rw [wires_len,wires_len]; simp only [x,List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k,hk,run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n + 1,w => Nat.mod w base :: hintWord base n (Nat.div w base)
def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)

def mapCode (m i : Nat) : Nat := Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def mapValue (c r : Nat) : Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else tbF (xN (Nat.sub (Nat.div c 2) 1)) r ^^ tbF c 0
def mapRow (m r : Nat) : Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if mapValue (mapCode m i) r then Nat.pow 2 i else 0)) 0) 64

def mapSliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat)
    (vs : List Nat) (m : Nat) (fl : Bool) : Bool :=
  vs.all R.contains &&
  R.all (fun i => let c := mapCode m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r => tbF (xN i) (mapRow m r) == mapValue c r)) &&
  (List.range 64).all (fun r => let q := mapRow m r; tbF d q && ((tbF T q ^^ fl) == tbF G r))
theorem mkMap {R T R' E' G d k vs m fl} (b : baseOK G R' E' = true) (lo : LowN true R' G k)
    (h : mapSliceChk R T R' G d vs m fl = true) : SliceProp true R T (d,k,vs,fl) := by
  have bp := baseOK_ok b
  simp only [mapSliceChk,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,tbF_eq] at h
  obtain ⟨⟨hv,hm⟩,ht⟩ := h
  let f : Row → Row := fun r => ⟨mapRow m r,Nat.mod_lt _ (by decide)⟩
  have hd (r : Row) : bit (f r) (W d) = true := (bit_W _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ rootsW R,Available true ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hj,he⟩ := hm i hi
    let c := mapCode m i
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
      have hj' := hj.resolve_left (fun hbad => by rw [hc] at hbad; cases hbad)
      let j := Nat.sub (Nat.div c 2) 1
      have av : Available true ((rootsW R').map observe) (observe (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e : restrictRows f (observe (W (xN i))) = fun r => bit r (W (xN j)) ^^ tbF c 0 := by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ tbF c 0)
        rw [bit_W,bit_W]
        exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_false,j,tbF_eq])
      rw [e]
      cases hp : tbF c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact avail_inv rfl av
  have e : restrictRows f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G) := by
    funext r
    have hr := (ht r.val r.isLt).2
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
    · exact observe_proper bp.2.2.2.2.2
    · intro hc
      apply observe_proper bp.2.2.2.2.2
      rw [← inv_inv' (observe (W G))]
      exact inv_constant hc
  · rw [e]
    cases fl
    · exact lo
    · intro p bank hp ha
      change Available true bank (inv (observe (W G))) at ha
      have hh := avail_inv rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
theorem lowerOfSlice {R T d k vs fl} (h : SliceProp true R T (d,k,vs,fl)) :
    LowN true R T k := by
  obtain ⟨⟨f,roots,_,hs,_,hlo⟩,_⟩ := h
  intro p bank hp ha
  have liftAvailable {src dst} (h : ∀ a ∈ src,Available true dst (restrictRows f a)) {a}
      (ha : Available true src a) : Available true dst (restrictRows f a) := by
    rcases ha with h1 | ⟨b,rfl⟩ | ⟨_,h1⟩
    · exact h a h1
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · have hi := avail_inv rfl (h (inv a) h1)
      change Available true dst (inv (inv (restrictRows f a))) at hi
      rwa [inv_inv'] at hi
  have liftReach : ∀ q ws,Reach true ((rootsW R).map observe) q ws →
      ∃ dst,Reach true (roots.map observe) q dst ∧
        ∀ a ∈ ws,Available true dst (restrictRows f a) := by
    intro q ws run
    induction run using Reach.ind with
    | start =>
      refine ⟨_,Reach.start,?_⟩
      intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact hs x hx
    | @two p bank a b op hr h1 h2 ih =>
      obtain ⟨dst,hd,hv⟩ := ih
      refine ⟨_,Reach.two op hd (liftAvailable hv h1) (liftAvailable hv h2),?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · have eq : restrictRows f (combine op a b) = combine op (restrictRows f a) (restrictRows f b) := by
          cases op <;> rfl
        rw [eq]
        exact Or.inl (List.mem_cons_self ..)
      · exact available_cons _ (hv a ha)
  obtain ⟨dst,hr,hv⟩ := liftReach p bank hp
  exact hlo p dst hr (liftAvailable hv ha)

def U (b n : Nat) (ws : List Nat) : List Nat := hintWords b n ws
def gateFields (w : Nat) : Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def C (len b n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) :=
  ((U b n ws).take len).map fun w =>
    let s := Nat.div w 1048576
    let a := gateFields w
    let d := gateFields (Nat.div w 256)
    (Nat.div s 4,match Nat.mod s 4 with
      | 0 => []
      | 1 => [a]
      | _ => [a,d])
def wireRows (dict : Index Nat) (bound : Nat) : List Nat → List Nat → List (List Nat)
  | [],acc => [acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x bound then wireRows dict bound xs ((get16 dict x).getD 0 :: acc)
    else
      let row := acc.reverse
      row :: wireRows dict bound xs ((row.take (Nat.sub x bound)).reverse)
def F (dict : Index Nat) (bound : Nat) (ws : List Nat) : List (List Nat) :=
  wireRows dict bound ws []
abbrev L := LevelN true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z := LevelN_nil true
theorem A {T k d e} (hd : L T k d) (he : L T k e) : L T k (d ++ e) := LevelN_append hd he
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx : Index (List Nat)}
    (hc : DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp : L T k prev) (hn : nl = prev.length) (hx : nx.flatten = prev)
    (d : List (List Nat)) (hs : List Nat)
    (h : levelLoop true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx d hs = true) :
    L T (k + 1) d :=
  levelStep_index hs hc hp hn hx h
inductive Code
  | val (value : Nat)
  | join (left right : Code)
abbrev V := Code.val
abbrev J := Code.join
def readCode : Code → Nat → Nat × Nat
  | .val v,w => (v,w)
  | .join l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then readCode l (Nat.div w 2) else readCode r (Nat.div w 2)
def readCodes (tree : Code) (escape b : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,rest) := readCode tree w
      if Nat.beq v escape then Nat.mod rest b :: readCodes tree escape b fuel (Nat.div rest b)
      else v :: readCodes tree escape b fuel rest
def Y (tree : Code) (escape b : Nat) (ws : List Nat) : List Nat :=
  ws.flatMap (readCodes tree escape b 512)
abbrev GoodSlices R T (ss : List SliceD) := ∀ s ∈ ss,SliceProp true R T s
theorem zNil {R T} : GoodSlices R T [] := fun _ h => by cases h
theorem zCons {R T s ss} (h : SliceProp true R T s) (hs : GoodSlices R T ss) :
    GoodSlices R T (s :: ss) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem zAppend {R T a b} (ha : GoodSlices R T a) (hb : GoodSlices R T b) :
    GoodSlices R T (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev TC := List (Nat × List (Nat × Nat × Nat))
abbrev Bp T R E := baseOK T R E = true
abbrev Lo R T k := LowN true R T k
abbrev Cf R T E (t : Tabs) q p n ct :=
  DagCfg true R T E t q q (2 ^ n - 1) p n (2 ^ n) (mkRep n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (.leaf [])
def cutIndex (z : List SliceD) (b : Index (Nat × List (Nat × Nat × Nat))) : Index CutV :=
  match b with
  | .leaf xs => .leaf (xs.map (mkCut true z))
  | .branch k l r => .branch k (cutIndex z l) (cutIndex z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem cutIndex_flat (z b) : (cutIndex z b).flatten = b.flatten.map (mkCut true z) := by
  induction b with
  | leaf => rfl
  | branch k l r hl hr =>
    simp only [cutIndex,Index.flatten,hl,hr,List.map_append]

def Wd : Index Nat := (.branch 123 (.branch 61 (.branch 30 (.branch 15 (.branch 7 (.leaf [0xaa88aa88,0xaaaaaaaa,0xeecc0000eecc,0xff000000ff00,0xff880000ff88,0xffcc0000cccc,0xffcc0000ffcc]) (.leaf [0xfff00000fff0,0xa000a00aa00aa,0x22002200220022,0x220022aaaaaaaa,0x33000000330000,0x33003300000000,0xaa00aa00000000,0xaa00aa00aa00aa])) (.branch 7 (.leaf [0xcc00cc00cc00cc,0xdd00cc00dd00cc,0xee00ee00ee00ee,0xf000f000f000f0,0xfa00fa00fa00fa,0xfc00fc00cc00cc,0xfc00fc00fc00fc]) (.leaf [0xff000000ff0000,0xff00ff00000000,0x202020222222222,0x333033300000000,0xa0a0a0a0a0a0a0a,0xa0a0a0aaaaaaaaa,0xaaa0aaa0aaa0aaa,0xc0c0c0c0c0c0c0c]))) (.branch 15 (.branch 7 (.leaf [0xc0c0c0ccccccccc,0xe0e0e0e0e0e0e0e,0xe0e0e0eeeeeeeee,0xf000f000f000f00,0xf000f00ff00ff00,0xf040f040f040f04,0xf0a0f0a0f0a0f0a]) (.leaf [0xf0a0f0affaaffaa,0xf0c0f0c0f0c0f0c,0xf0c0f0cffccffcc,0xf0f00000f0f0000,0xf0f0f000f0f0f00,0xf0f0f0f00000000,0xfff0fff00000000,0x1030103010301030])) (.branch 8 (.leaf [0x1133113300000000,0x1f3f1f3f00000000,0x2222222200000000,0x2222222222222222,0x2a2a2a2a2a2a2a2a,0x3030303000000000,0x3030303030303030,0x3232323232323232]) (.leaf [0x3300330000000000,0x3300330033003300,0x3320332033203320,0x3322000033220000,0x3322332233223322,0x3330333033003300,0x3330333033303330,0x3333000033330000])))) (.branch 31 (.branch 15 (.branch 7 (.leaf [0x3333222233332222,0x3333303033333030,0x3333330033333300,0x3333333300000000,0x33ff33ff00000000,0x3f2a0f0a3f2a0f0a,0x3f3b0f0a3f3b0f0a]) (.leaf [0x3f3f3f3f00000000,0x4444444444444444,0x44cc44cc44cc44cc,0x5050505050505050,0x5070507050705070,0x54fc54fc44cc44cc,0x5500550055005500,0x5544554455445544])) (.branch 8 (.leaf [0x5550555055505550,0x5555000055550000,0x5570557055005500,0x5577557700000000,0x55f555f500000000,0x55ff55ff00000000,0x5f005f005f005f00,0x5f5f5f5f00000000]) (.leaf [0x7575757500000000,0x7700770077007700,0x7770777077007700,0x7777777700000000,0x8888888888888888,0x88888888aaaaaaaa,0x88a888a888a888a8,0x8a8a8a8a8a8a8a8a]))) (.branch 15 (.branch 7 (.leaf [0xa080a080a080a080,0xa0a0a0a000000000,0xa0a0a0a0a0a0a0a0,0xa8a8a8a888888888,0xa8a8a8a8a8a8a8a8,0xaa00aa00aa00aa00,0xaa00aa00aaaaaaaa]) (.leaf [0xaa08aa08aa88aa88,0xaa0aaa0aaa0aaa0a,0xaa20aa20aa20aa20,0xaa88aa8800000000,0xaa88aa8888888888,0xaa88aa88aa88aa88,0xaa88aa88aaaaaaaa,0xaaa0aaa0aa00aa00])) (.branch 8 (.leaf [0xaaa8aaa8aa88aa88,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xaaaaffaaaaaaffaa,0xaaeeaaeeaaeeaaee,0xaeaeaeaeaeaeaeae,0xb0b0b0b0b0b0b0b0,0xbabababababababa]) (.leaf [0xbbaabbaabbaabbaa,0xbbbbaaaabbbbaaaa,0xbbbbbbaabbbbbbaa,0xc0c0c0c0c0c0c0c0,0xc0c0f0f0c0c0f0f0,0xc8c8c8c8c8c8c8c8,0xcc00cc00cc00cc00,0xcc88cc88cc88cc88]))))) (.branch 61 (.branch 30 (.branch 15 (.branch 7 (.leaf [0xcc88ffaacc88ffaa,0xccc0ccc0cc00cc00,0xccc0ccc0ccc0ccc0,0xcccccccc00000000,0xcccccccccccccccc,0xccdd0000ccdd0000,0xccfcccfc00000000]) (.leaf [0xccfcccfcccfcccfc,0xccffccff00000000,0xccffccffcccccccc,0xcececece00000000,0xcecececeeeeeeeee,0xcfcccfccffccffcc,0xcfcfcfcf00000000,0xddddccccddddcccc])) (.branch 7 (.leaf [0xe0c0e0c0e0c0e0c0,0xeaeaeaeaeaeaeaea,0xecececec00000000,0xecececececececec,0xeecc0000eecc0000,0xeecceecc00000000,0xeecceecceecceecc]) (.leaf [0xeecceecceeeeeeee,0xeeceeeceeeceeece,0xeeee0000eeee0000,0xeeeee0e0eeee0000,0xeeeeee00eeeeee00,0xeeeeeeeecccccccc,0xeeeeeeeeeeeeeeee,0xefcfefcf00000000]))) (.branch 15 (.branch 7 (.leaf [0xf000f000f000f000,0xf080f080f080f080,0xf0a0f0a0f0a0f0a0,0xf0c0f0c0f0c0f0c0,0xf0f0f0f000000000,0xf0f0f0f0f0f0f0f0,0xf0f50000f0f50000]) (.leaf [0xf0fcf0fc00cc00cc,0xf0fcf0fcf0fcf0fc,0xf2f2f2f2f2f2f2f2,0xf300f300f300f300,0xf3a2f0a0f3a2f0a0,0xf3b3f0a0f3b3f0a0,0xf3f0f3f033003300,0xf3f3f0f0f3f3f0f0])) (.branch 8 (.leaf [0xf3f3f3f0f3f3f3f0,0xf4f4f4f444444444,0xf4f4f4f4f4f4f4f4,0xf5c4f5c455445544,0xf5f0f5f055005500,0xf5f5f0f0f5f5f0f0,0xf8f8f8f888888888,0xfaf0faf0aa00aa00]) (.leaf [0xfaf8faf8aa88aa88,0xfafafafaaaaaaaaa,0xfafafafafafafafa,0xfc00fc00cc00cc00,0xfcccfccc00000000,0xfcccfcccf000f000,0xfcccfcccfcccfccc,0xfcf0fcf0cc00cc00])))) (.branch 31 (.branch 15 (.branch 7 (.leaf [0xfcf0fcf0fcf0fcf0,0xfcfcfcfccccccccc,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xff00ff0000000000,0xff00ff00ff00ff00,0xff0aff0a00000000]) (.leaf [0xff0aff0aff0aff0a,0xff0aff0affaaffaa,0xff0cff0cff0cff0c,0xff0cff0cffccffcc,0xff0fff0f00000000,0xff22ff22ff22ff22,0xff30ff3000000000,0xff30ff30ff30ff30])) (.branch 8 (.leaf [0xff33ff00ff33ff00,0xff33ff3300000000,0xff33ff33ff00ff00,0xff44ff44ff44ff44,0xff55ff00ff55ff00,0xff880000ff880000,0xff88ff8800000000,0xff88ff88ff88ff88]) (.leaf [0xffa0ffa000000000,0xffa0ffa0ffa0ffa0,0xffaa0000ffaa0000,0xffaaaaaaffaaaaaa,0xffaaf0a0ffaa0000,0xffaaffaaff00ff00,0xffaaffaaffaaffaa,0xffc0ffc000000000]))) (.branch 15 (.branch 7 (.leaf [0xffc0ffc0c0c0c0c0,0xffc0ffc0ffc0ffc0,0xffcc0000ffcc0000,0xffccccccffcccccc,0xffccf0c055440000,0xffccf0c0ffcc0000,0xffccffcc00000000]) (.leaf [0xffccffcccccccccc,0xffccffccff00ff00,0xffccffccffccffcc,0xffddf0d055550000,0xffddffdd00000000,0xffeeccccffeecccc,0xffeeff00ffeeff00,0xfff0fff0ff00ff00])) (.branch 8 (.leaf [0xfff0fff0fff0fff0,0xfff5ff00fff5ff00,0xfffafffafffafffa,0xfffcfffcffccffcc,0xfffcfffcfffcfffc,0xffff000055550000,0xffff000055770000,0xffff0000ffff0000]) (.leaf [0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffff0f055550000,0xfffff0f055770000,0xfffff0f0ffff0000,0xfffff0f0fffff0f0,0xffffff00ffffff00,0xffffffff00000000]))))))
def n0T := 0x2e2e2e2e2e2e2e2e
def n0R : List Nat := [0,1,2]
def n0E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n0B : Bp n0T n0R n0E := by decide +kernel
def n0Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : GoodSlices n0R n0T n0Z :=
  zNil
def n0C := (BC [])
def n0X := cutIndex n0Z n0C
def n0t : Tabs := (n0C.flatten.map (mkCut true n0Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 4 4 n0X := mkDagCfgOf n0B n0tp (cutIndex_flat _ _) (by decide +kernel)
def n0d2 := F Wd 246 ((U 256 64 [0x9e7f6d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 3 := by
  have f2 := S n0cfg (nx := B []) (nl := 0) (Z n0T 1) rfl rfl
  have q2 : L n0T 2 n0d2 := (f2 n0d2 (U 2 512 []) (by decide +kernel))
  exact lowSearch n0B q2 (by decide +kernel)
def n1T := 0x1e1e1e1e1e1e1e1e
def n1R : List Nat := [0,1,2]
def n1E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n1B : Bp n1T n1R n1E := by decide +kernel
def n1Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : GoodSlices n1R n1T n1Z :=
  zNil
def n1C := (BC [])
def n1X := cutIndex n1Z n1C
def n1t : Tabs := (n1C.flatten.map (mkCut true n1Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 0 4 4 n1X := mkDagCfgOf n1B n1tp (cutIndex_flat _ _) (by decide +kernel)
def n1w : Code := (J (J (V 151) (J (V 109) (V 127))) (J (J (V 246) (J (V 48) (V 262))) (V 158)))
def n1d1 := F Wd 246 ((U 256 64 [0x9e97]).take 2)
def n1x1 := (B n1d1)
def n1d2 := F Wd 246 (Y n1w 262 256 [0x70e23e5])
def n1x2 := (B n1d2)
def n1d3 := F Wd 246 ((U 256 64 [0x9e7f6d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 4 := by
  have f1 := S n1cfg (nx := B []) (nl := 0) (Z n1T 0) rfl rfl
  have q1 : L n1T 1 n1d1 := (f1 n1d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n1d1.length := by decide +kernel
  have f2 := S n1cfg (nx := n1x1) q1 e1 rfl
  have q2 : L n1T 2 n1d2 := (f2 n1d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n1d2.length := by decide +kernel
  have f3 := S n1cfg (nx := n1x2) q2 e2 rfl
  have q3 : L n1T 3 n1d3 := (f3 n1d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact lowSearch n1B q3 (by decide +kernel)
def n2T := 0x2fe02fe02fe02fe
def n2R : List Nat := [0,1,2,3]
def n2E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n2B : Bp n2T n2R n2E := by decide +kernel
def n2z0 : List SliceD := [(0x3333,3,[0,2,3],false)]
def n2Z : List SliceD := n2z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : GoodSlices n2R n2T n2Z :=
  (show GoodSlices n2R n2T n2z0 from zCons (mkMap (m := 0x6402) n0B n0L (by decide +kernel)) (zNil))
def n2C := (BC (C 1 2 512 [0x0]))
def n2X := cutIndex n2Z n2C
def n2t : Tabs := (n2C.flatten.map (mkCut true n2Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 1 8 8 n2X := mkDagCfgOf n2B n2tp (cutIndex_flat _ _) (by decide +kernel)
def n2w : Code := (J (J (V 158) (V 189)) (J (V 262) (J (V 109) (V 127))))
def n2d3 := F Wd 246 (Y n2w 262 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 4 := by
  have f3 := S n2cfg (nx := B []) (nl := 0) (Z n2T 2) rfl rfl
  have q3 : L n2T 3 n2d3 := (f3 n2d3 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n2B q3 (by decide +kernel)
def n3T := 0x1a1a1a1a1a1a1a1a
def n3R : List Nat := [0,1,2]
def n3E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n3B : Bp n3T n3R n3E := by decide +kernel
def n3Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : GoodSlices n3R n3T n3Z :=
  zNil
def n3C := (BC [])
def n3X := cutIndex n3Z n3C
def n3t : Tabs := (n3C.flatten.map (mkCut true n3Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 0 3 5 n3X := mkDagCfgOf n3B n3tp (cutIndex_flat _ _) (by decide +kernel)
def n3w : Code := (J (J (V 109) (J (J (V 151) (V 247)) (V 246))) (J (V 158) (J (J (V 262) (J (V 51) (V 69))) (J (J (V 113) (V 118)) (J (V 127) (V 139))))))
def n3d1 := F Wd 246 (Y n3w 262 256 [0x2ff1c])
def n3x1 := (B n3d1)
def n3d2 := F Wd 246 (Y n3w 262 256 [0xa54dcc9bc8b])
def n3x2 := (B n3d2)
def n3d3 := F Wd 246 ((U 256 64 [0x9e7f6d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 4 := by
  have f1 := S n3cfg (nx := B []) (nl := 0) (Z n3T 0) rfl rfl
  have q1 : L n3T 1 n3d1 := (f1 n3d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n3d1.length := by decide +kernel
  have f2 := S n3cfg (nx := n3x1) q1 e1 rfl
  have q2 : L n3T 2 n3d2 := (f2 n3d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 4 = n3d2.length := by decide +kernel
  have f3 := S n3cfg (nx := n3x2) q2 e2 rfl
  have q3 : L n3T 3 n3d3 := (f3 n3d3 (U 4 256 [0x27]) (by decide +kernel))
  exact lowSearch n3B q3 (by decide +kernel)
def n4T := 0x2ee02ee02ee02ee
def n4R : List Nat := [0,1,2,3]
def n4E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n4B : Bp n4T n4R n4E := by decide +kernel
def n4Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : GoodSlices n4R n4T n4Z :=
  zNil
def n4C := (BC [])
def n4X := cutIndex n4Z n4C
def n4t : Tabs := (n4C.flatten.map (mkCut true n4Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 0 7 9 n4X := mkDagCfgOf n4B n4tp (cutIndex_flat _ _) (by decide +kernel)
def n4w : Code := (J (J (V 158) (V 189)) (J (V 262) (J (V 109) (V 127))))
def n4d3 := F Wd 246 (Y n4w 262 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 4 := by
  have f3 := S n4cfg (nx := B []) (nl := 0) (Z n4T 2) rfl rfl
  have q3 : L n4T 3 n4d3 := (f3 n4d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n4B q3 (by decide +kernel)
def n5T := 0x606060606060606
def n5R : List Nat := [0,1,2]
def n5E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n5B : Bp n5T n5R n5E := by decide +kernel
def n5Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : GoodSlices n5R n5T n5Z :=
  zNil
def n5C := (BC [])
def n5X := cutIndex n5Z n5C
def n5t : Tabs := (n5C.flatten.map (mkCut true n5Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 0 2 6 n5X := mkDagCfgOf n5B n5tp (cutIndex_flat _ _) (by decide +kernel)
def n5w : Code := (J (J (J (V 262) (V 26)) (J (V 109) (V 127))) (J (J (V 186) (V 246)) (J (J (V 29) (V 178)) (V 158))))
def n5d1 := F Wd 246 (Y n5w 262 256 [0x26e9c])
def n5x1 := (B n5d1)
def n5d2 := F Wd 246 (Y n5w 262 256 [0x27abf4])
def n5x2 := (B n5d2)
def n5d3 := F Wd 246 ((U 256 64 [0x9e7f6d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 4 := by
  have f1 := S n5cfg (nx := B []) (nl := 0) (Z n5T 0) rfl rfl
  have q1 : L n5T 1 n5d1 := (f1 n5d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n5d1.length := by decide +kernel
  have f2 := S n5cfg (nx := n5x1) q1 e1 rfl
  have q2 : L n5T 2 n5d2 := (f2 n5d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n5d2.length := by decide +kernel
  have f3 := S n5cfg (nx := n5x2) q2 e2 rfl
  have q3 : L n5T 3 n5d3 := (f3 n5d3 (U 4 256 [0x93]) (by decide +kernel))
  exact lowSearch n5B q3 (by decide +kernel)
def n6T := 0x256025602560256
def n6R : List Nat := [0,1,2,3]
def n6E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n6B : Bp n6T n6R n6E := by decide +kernel
def n6z0 : List SliceD := [(0x3333,4,[0,3,2],false)]
def n6Z : List SliceD := n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : GoodSlices n6R n6T n6Z :=
  (show GoodSlices n6R n6T n6z0 from zCons (mkMap (m := 0x4602) n3B n3L (by decide +kernel)) (zNil))
def n6C := (BC (C 3 2097152 24 [0x20004700021]))
def n6X := cutIndex n6Z n6C
def n6t : Tabs := (n6C.flatten.map (mkCut true n6Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 3 5 11 n6X := mkDagCfgOf n6B n6tp (cutIndex_flat _ _) (by decide +kernel)
def n6w : Code := (J (J (V 158) (V 189)) (J (V 262) (J (V 109) (V 127))))
def n6d4 := F Wd 246 (Y n6w 262 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 5 := by
  have f4 := S n6cfg (nx := B []) (nl := 0) (Z n6T 3) rfl rfl
  have q4 : L n6T 4 n6d4 := (f4 n6d4 (U 4 256 [0x2aa4]) (by decide +kernel))
  exact lowSearch n6B q4 (by decide +kernel)
def n7T := 0x1ee01ee01ee01ee
def n7R : List Nat := [0,1,2,3]
def n7E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n7B : Bp n7T n7R n7E := by decide +kernel
def n7z0 : List SliceD := [(0x5555,4,[1,2,3],false)]
def n7Z : List SliceD := n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : GoodSlices n7R n7T n7Z :=
  (show GoodSlices n7R n7T n7z0 from zCons (mkMap (m := 0x6420) n3B n3L (by decide +kernel)) (zNil))
def n7C := (BC (C 5 2097152 24 [0x1000478002240008e0004200000]))
def n7X := cutIndex n7Z n7C
def n7t : Tabs := (n7C.flatten.map (mkCut true n7Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 5 7 9 n7X := mkDagCfgOf n7B n7tp (cutIndex_flat _ _) (by decide +kernel)
def n7w : Code := (J (J (V 158) (V 189)) (J (V 262) (J (V 109) (V 127))))
def n7d4 := F Wd 246 (Y n7w 262 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 5 := by
  have f4 := S n7cfg (nx := B []) (nl := 0) (Z n7T 3) rfl rfl
  have q4 : L n7T 4 n7d4 := (f4 n7d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact lowSearch n7B q4 (by decide +kernel)
def n8T := 0x356035603560356
def n8R : List Nat := [0,1,2,3]
def n8E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n8B : Bp n8T n8R n8E := by decide +kernel
def n8z0 : List SliceD := [(0x5555,4,[1,2,3],false)]
def n8Z : List SliceD := n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : GoodSlices n8R n8T n8Z :=
  (show GoodSlices n8R n8T n8z0 from zCons (mkMap (m := 0x6420) n1B n1L (by decide +kernel)) (zNil))
def n8C := (BC (C 4 2097152 24 [0x80011c0008a0004200000]))
def n8X := cutIndex n8Z n8C
def n8t : Tabs := (n8C.flatten.map (mkCut true n8Z),[],[],[1,2,4,6,8,9],[0,3,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 4 6 10 n8X := mkDagCfgOf n8B n8tp (cutIndex_flat _ _) (by decide +kernel)
def n8w : Code := (J (J (V 158) (V 189)) (J (V 262) (J (V 109) (V 127))))
def n8d4 := F Wd 246 (Y n8w 262 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 5 := by
  have f4 := S n8cfg (nx := B []) (nl := 0) (Z n8T 3) rfl rfl
  have q4 : L n8T 4 n8d4 := (f4 n8d4 (U 4 256 [0xe5400]) (by decide +kernel))
  exact lowSearch n8B q4 (by decide +kernel)
def n9T := 0x3dc03dc03dc03dc
def n9R : List Nat := [0,1,2,3]
def n9E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem n9B : Bp n9T n9R n9E := by decide +kernel
def n9z0 : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xa5a5,4,[1,0,3],false)]
def n9Z : List SliceD := n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : GoodSlices n9R n9T n9Z :=
  (show GoodSlices n9R n9T n9z0 from zCons (mkMap (m := 0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x6421) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x2604) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6424) n3B n3L (by decide +kernel)) (zNil)))))
def n9C := (BC (C 7 16777216 21 [0x500047c00000606144500044000000800000400000]))
def n9X := cutIndex n9Z n9C
def n9t : Tabs := (n9C.flatten.map (mkCut true n9Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 7 7 9 n9X := mkDagCfgOf n9B n9tp (cutIndex_flat _ _) (by decide +kernel)
def n9w : Code := (J (J (V 158) (V 189)) (J (J (V 127) (J (J (V 18) (V 33)) (J (V 153) (V 182)))) (J (V 109) (J (J (V 230) (V 248)) (J (V 262) (V 246))))))
def n9h : Code := (J (V 0) (J (V 1) (J (J (J (V 3) (V 4)) (J (V 6) (V 5))) (J (V 2) (V 7)))))
def n9d3 := F Wd 246 ((U 256 64 [0xbdb69e6d]).take 4)
def n9x3 := (B n9d3)
def n9d4 := F Wd 246 (Y n9w 262 256 [0x278bc34bfc175fc165])
def n9x4 := (B n9d4)
def n9d5 := F Wd 246 (Y n9w 262 256 [0x60b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 6 := by
  have f3 := S n9cfg (nx := B []) (nl := 0) (Z n9T 2) rfl rfl
  have q3 : L n9T 3 n9d3 := (f3 n9d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 1 = n9d3.length := by decide +kernel
  have f4 := S n9cfg (nx := n9x3) q3 e3 rfl
  have q4 : L n9T 4 n9d4 := (f4 n9d4 (U 8 170 [0x14f686a02]) (by decide +kernel))
  have e4 : 4 = n9d4.length := by decide +kernel
  have f5 := S n9cfg (nx := n9x4) q4 e4 rfl
  have q5 : L n9T 5 n9d5 := (f5 n9d5 (Y n9h 7 16 [0x31eff5f3eaaaaa700710]) (by decide +kernel))
  exact lowSearch n9B q5 (by decide +kernel)
def n10T := 0xf777a000f777a
def n10R : List Nat := [0,1,2,3,4]
def n10E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
theorem n10B : Bp n10T n10R n10E := by decide +kernel
def n10z0 : List SliceD := [(0x33333333,5,[2,3,0,4],true),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,6,[1,4,0,3],true),(0xffff,5,[0,2,3,1],true),(0x3030303,4,[4,0,3],true),(0x330033,4,[4,0,2],true)]
def n10Z : List SliceD := n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : GoodSlices n10R n10T n10Z :=
  (show GoodSlices n10R n10T n10z0 from zCons (mkMap (m := 0x94206) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x86412) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x49036) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x6493) n6B n6L (by decide +kernel)) (zCons (mkMap (m := 0x27004) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x20704) n3B n3L (by decide +kernel)) (zNil)))))))
def n10C := (BC (C 6 33554432 20 [0x1000000c00000a000004000000800000000000]))
def n10X := cutIndex n10Z n10C
def n10t : Tabs := (n10C.flatten.map (mkCut true n10Z),[],[],[1,3,4,5,6,8,9,10,12,13,14,16,17,18,19],[0,2,7,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 6 15 17 n10X := mkDagCfgOf n10B n10tp (cutIndex_flat _ _) (by decide +kernel)
def n10w : Code := (J (J (V 237) (V 262)) (J (J (V 109) (V 127)) (J (V 158) (V 189))))
def n10h : Code := (J (J (J (J (V 1) (J (V 5) (V 6))) (V 3)) (V 2)) (J (V 4) (V 0)))
def n10d6 := F Wd 246 (Y n10w 262 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 7 := by
  have f6 := S n10cfg (nx := B []) (nl := 0) (Z n10T 5) rfl rfl
  have q6 : L n10T 6 n10d6 := (f6 n10d6 (Y n10h 6 8 [0x55556a912afc3ffffd556492ab0ff]) (by decide +kernel))
  exact lowSearch n10B q6 (by decide +kernel)
def n11T := 0x3ee03ee03ee03ee
def n11R : List Nat := [0,1,2,3]
def n11E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n11B : Bp n11T n11R n11E := by decide +kernel
def n11z0 : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n11Z : List SliceD := n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : GoodSlices n11R n11T n11Z :=
  (show GoodSlices n11R n11T n11z0 from zCons (mkMap (m := 0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x4602) n0B n0L (by decide +kernel)) (zNil)))
def n11C := (BC (C 4 8388608 22 [0x20008e40011000000400000]))
def n11X := cutIndex n11Z n11C
def n11t : Tabs := (n11C.flatten.map (mkCut true n11Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 4 8 8 n11X := mkDagCfgOf n11B n11tp (cutIndex_flat _ _) (by decide +kernel)
def n11d4 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 5 := by
  have f4 := S n11cfg (nx := B []) (nl := 0) (Z n11T 3) rfl rfl
  have q4 : L n11T 4 n11d4 := (f4 n11d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact lowSearch n11B q4 (by decide +kernel)
def n12T := 0x3ce03ce03ce03ce
def n12R : List Nat := [0,1,2,3]
def n12E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n12B : Bp n12T n12R n12E := by decide +kernel
def n12z0 : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n12Z : List SliceD := n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : GoodSlices n12R n12T n12Z :=
  (show GoodSlices n12R n12T n12z0 from zCons (mkMap (m := 0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6341) n0B n0L (by decide +kernel)) (zNil)))
def n12C := (BC (C 4 8388608 22 [0x20004640008400000400000]))
def n12X := cutIndex n12Z n12C
def n12t : Tabs := (n12C.flatten.map (mkCut true n12Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 4 7 9 n12X := mkDagCfgOf n12B n12tp (cutIndex_flat _ _) (by decide +kernel)
def n12d4 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 5 := by
  have f4 := S n12cfg (nx := B []) (nl := 0) (Z n12T 3) rfl rfl
  have q4 : L n12T 4 n12d4 := (f4 n12d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact lowSearch n12B q4 (by decide +kernel)
def n13T := 0x1aa01aa01aa01aa
def n13R : List Nat := [0,1,2,3]
def n13E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n13B : Bp n13T n13R n13E := by decide +kernel
def n13z0 : List SliceD := [(0x3333,4,[0,2,3],false)]
def n13Z : List SliceD := n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : GoodSlices n13R n13T n13Z :=
  (show GoodSlices n13R n13T n13z0 from zCons (mkMap (m := 0x6402) n3B n3L (by decide +kernel)) (zNil))
def n13C := (BC (C 5 2097152 24 [0x1000478002240008e0004200000]))
def n13X := cutIndex n13Z n13C
def n13t : Tabs := (n13C.flatten.map (mkCut true n13Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 5 5 11 n13X := mkDagCfgOf n13B n13tp (cutIndex_flat _ _) (by decide +kernel)
def n13d4 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 5 := by
  have f4 := S n13cfg (nx := B []) (nl := 0) (Z n13T 3) rfl rfl
  have q4 : L n13T 4 n13d4 := (f4 n13d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact lowSearch n13B q4 (by decide +kernel)
def n14T := 0x7fafa0007fafa
def n14R : List Nat := [0,1,2,3,4]
def n14E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,0,4),(3,16,24),(4,0,16)]
theorem n14B : Bp n14T n14R n14E := by decide +kernel
def n14z0 : List SliceD := [(0x11111111,4,[2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[1,4,3,0],false),(0xff00ff,6,[1,2,0,4],true),(0xaaaa5555,5,[2,1,3,0],false),(0x3030303,3,[0,4,3],false),(0x330033,4,[4,0,2],true)]
def n14Z : List SliceD := n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : GoodSlices n14R n14T n14Z :=
  (show GoodSlices n14R n14T n14z0 from zCons (mkMap (m := 0x64200) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x86402) n11B n11L (by decide +kernel)) (zCons (mkMap (m := 0x86412) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x56039) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x90436) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x86248) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x46002) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x20704) n3B n3L (by decide +kernel)) (zNil)))))))))
def n14C := (BC (C 8 33554432 20 [0x80000070000028000000000006000002000000800001800000]))
def n14X := cutIndex n14Z n14C
def n14t : Tabs := (n14C.flatten.map (mkCut true n14Z),[],[],[1,3,4,5,6,7,9,11,12,13,14,15,16,17,18],[0,2,8,10,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 8 15 17 n14X := mkDagCfgOf n14B n14tp (cutIndex_flat _ _) (by decide +kernel)
def n14w : Code := (J (J (V 237) (V 262)) (J (J (V 109) (V 127)) (J (V 158) (V 189))))
def n14d6 := F Wd 246 (Y n14w 262 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 7 := by
  have f6 := S n14cfg (nx := B []) (nl := 0) (Z n14T 5) rfl rfl
  have q6 : L n14T 6 n14d6 := (f6 n14d6 (U 8 170 [0x3edb66186c3611048242201080b649240db602248]) (by decide +kernel))
  exact lowSearch n14B q6 (by decide +kernel)
def n15T := 0xaee0aee0aee0aee
def n15R : List Nat := [0,1,2,3]
def n15E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n15B : Bp n15T n15R n15E := by decide +kernel
def n15Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : GoodSlices n15R n15T n15Z :=
  zNil
def n15C := (BC [])
def n15X := cutIndex n15Z n15C
def n15t : Tabs := (n15C.flatten.map (mkCut true n15Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 0 8 8 n15X := mkDagCfgOf n15B n15tp (cutIndex_flat _ _) (by decide +kernel)
def n15d3 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 4 := by
  have f3 := S n15cfg (nx := B []) (nl := 0) (Z n15T 2) rfl rfl
  have q3 : L n15T 3 n15d3 := (f3 n15d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n15B q3 (by decide +kernel)
def n16T := 0x2ce02ce02ce02ce
def n16R : List Nat := [0,1,2,3]
def n16E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n16B : Bp n16T n16R n16E := by decide +kernel
def n16z0 : List SliceD := [(0xaaaa,3,[2,1,3],false)]
def n16Z : List SliceD := n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : GoodSlices n16R n16T n16Z :=
  (show GoodSlices n16R n16T n16z0 from zCons (mkMap (m := 0x6341) n0B n0L (by decide +kernel)) (zNil))
def n16C := (BC (C 1 2 512 [0x0]))
def n16X := cutIndex n16Z n16C
def n16t : Tabs := (n16C.flatten.map (mkCut true n16Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 1 6 10 n16X := mkDagCfgOf n16B n16tp (cutIndex_flat _ _) (by decide +kernel)
def n16d3 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 4 := by
  have f3 := S n16cfg (nx := B []) (nl := 0) (Z n16T 2) rfl rfl
  have q3 : L n16T 3 n16d3 := (f3 n16d3 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n16B q3 (by decide +kernel)
def n17T := 0x2e002e002e002e
def n17R : List Nat := [0,1,2,3]
def n17E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n17B : Bp n17T n17R n17E := by decide +kernel
def n17Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : GoodSlices n17R n17T n17Z :=
  zNil
def n17C := (BC [])
def n17X := cutIndex n17Z n17C
def n17t : Tabs := (n17C.flatten.map (mkCut true n17Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 0 4 12 n17X := mkDagCfgOf n17B n17tp (cutIndex_flat _ _) (by decide +kernel)
def n17d3 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 4 := by
  have f3 := S n17cfg (nx := B []) (nl := 0) (Z n17T 2) rfl rfl
  have q3 : L n17T 3 n17d3 := (f3 n17d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n17B q3 (by decide +kernel)
def n18T := 0x24e024e024e024e
def n18R : List Nat := [0,1,2,3]
def n18E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n18B : Bp n18T n18R n18E := by decide +kernel
def n18z0 : List SliceD := [(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n18Z : List SliceD := n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : GoodSlices n18R n18T n18Z :=
  (show GoodSlices n18R n18T n18z0 from zCons (mkMap (m := 0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x624) n0B n0L (by decide +kernel)) (zNil)))
def n18C := (BC (C 2 8388608 22 [0x200000000000]))
def n18X := cutIndex n18Z n18C
def n18t : Tabs := (n18C.flatten.map (mkCut true n18Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 2 5 11 n18X := mkDagCfgOf n18B n18tp (cutIndex_flat _ _) (by decide +kernel)
def n18d3 := F Wd 246 ((U 256 64 [0x9e7f6d0f]).take 4)
def n18x3 := (B n18d3)
def n18d4 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 5 := by
  have f3 := S n18cfg (nx := B []) (nl := 0) (Z n18T 2) rfl rfl
  have q3 : L n18T 3 n18d3 := (f3 n18d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n18d3.length := by decide +kernel
  have f4 := S n18cfg (nx := n18x3) q3 e3 rfl
  have q4 : L n18T 4 n18d4 := (f4 n18d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact lowSearch n18B q4 (by decide +kernel)
def n19T := 0x1818181818181818
def n19R : List Nat := [0,1,2]
def n19E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n19B : Bp n19T n19R n19E := by decide +kernel
def n19Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : GoodSlices n19R n19T n19Z :=
  zNil
def n19C := (BC [])
def n19X := cutIndex n19Z n19C
def n19t : Tabs := (n19C.flatten.map (mkCut true n19Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 0 2 6 n19X := mkDagCfgOf n19B n19tp (cutIndex_flat _ _) (by decide +kernel)
def n19w : Code := (J (J (V 158) (J (J (J (V 178) (V 248)) (J (V 262) (V 26))) (J (J (V 88) (V 151)) (J (V 247) (J (V 48) (V 49)))))) (J (J (J (J (J (V 51) (V 52)) (J (V 71) (V 94))) (J (J (V 96) (V 113)) (J (V 141) (V 162)))) (V 109)) (J (V 246) (V 127))))
def n19d2 := F Wd 246 (Y n19w 262 256 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n19x2 := (B n19d2)
def n19d3 := F Wd 246 (Y n19w 262 256 [0x11122deb3dc59e999e82cf5e67ba])
def n19x3 := (B n19d3)
def n19d4 := F Wd 246 ((U 256 64 [0x9e7f6d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 5 := by
  have f2 := S n19cfg (nx := B []) (nl := 0) (Z n19T 1) rfl rfl
  have q2 : L n19T 2 n19d2 := (f2 n19d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n19d2.length := by decide +kernel
  have f3 := S n19cfg (nx := n19x2) q2 e2 rfl
  have q3 : L n19T 3 n19d3 := (f3 n19d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n19d3.length := by decide +kernel
  have f4 := S n19cfg (nx := n19x3) q3 e3 rfl
  have q4 : L n19T 4 n19d4 := (f4 n19d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact lowSearch n19B q4 (by decide +kernel)
def n20T := 0x2ea02ea02ea02ea
def n20R : List Nat := [0,1,2,3]
def n20E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
theorem n20B : Bp n20T n20R n20E := by decide +kernel
def n20Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : GoodSlices n20R n20T n20Z :=
  zNil
def n20C := (BC [])
def n20X := cutIndex n20Z n20C
def n20t : Tabs := (n20C.flatten.map (mkCut true n20Z),[],[],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 0 6 10 n20X := mkDagCfgOf n20B n20tp (cutIndex_flat _ _) (by decide +kernel)
def n20d4 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 5 := by
  have f4 := S n20cfg (nx := B []) (nl := 0) (Z n20T 3) rfl rfl
  have q4 : L n20T 4 n20d4 := (f4 n20d4 (U 2 512 []) (by decide +kernel))
  exact lowSearch n20B q4 (by decide +kernel)
def n21T := 0x3ea03ea03ea03ea
def n21R : List Nat := [0,1,2,3]
def n21E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n21B : Bp n21T n21R n21E := by decide +kernel
def n21z0 : List SliceD := [(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n21Z : List SliceD := n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : GoodSlices n21R n21T n21Z :=
  (show GoodSlices n21R n21T n21z0 from zCons (mkMap (m := 0x6420) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x4062) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6242) n3B n3L (by decide +kernel)) (zNil))))))
def n21C := (BC (C 10 33554432 20 [0x20008e10004508002184001042000430000004000003000000800000000000]))
def n21X := cutIndex n21Z n21C
def n21t : Tabs := (n21C.flatten.map (mkCut true n21Z),[],[],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 10 7 9 n21X := mkDagCfgOf n21B n21tp (cutIndex_flat _ _) (by decide +kernel)
def n21d5 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 6 := by
  have f5 := S n21cfg (nx := B []) (nl := 0) (Z n21T 4) rfl rfl
  have q5 : L n21T 5 n21d5 := (f5 n21d5 (U 16 128 [0x93837161315100000034031201]) (by decide +kernel))
  exact lowSearch n21B q5 (by decide +kernel)
def n22T := 0xefaee000efaee
def n22R : List Nat := [0,1,2,3,4]
def n22E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,2,10),(4,5,21)]
theorem n22B : Bp n22T n22R n22E := by decide +kernel
def n22z0 : List SliceD := [(0x55555555,5,[2,3,4,1],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,4,[3,2,0,4],true),(0xf0f0f0f,4,[0,1,4,3],false),(0xffff,4,[1,3,2,0],true),(0x44444444,3,[3,2,4],false),(0x5555,3,[1,3,2],true),(0xcccc3333,6,[0,2,3,1],false)]
def n22Z : List SliceD := n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : GoodSlices n22R n22T n22Z :=
  (show GoodSlices n22R n22T n22z0 from zCons (mkMap (m := 0x65290) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0x86402) n20B n20L (by decide +kernel)) (zCons (mkMap (m := 0x92416) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x68042) n15B n15L (by decide +kernel)) (zCons (mkMap (m := 0x4638) n17B n17L (by decide +kernel)) (zCons (mkMap (m := 0x63410) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x4630) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x86482) n21B n21L (by decide +kernel)) (zNil)))))))))
def n22C := (BC (C 9 33554432 20 [0x1c000002000006000002000000c0000000000074001ae800000800000]))
def n22X := cutIndex n22Z n22C
def n22t : Tabs := (n22C.flatten.map (mkCut true n22Z),[],[[]],[1,2,3,5,6,7,9,11,12,13,14,15,17,18,19],[0,4,8,10,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 9 15 17 n22X := mkDagCfgOf n22B n22tp (cutIndex_flat _ _) (by decide +kernel)
def n22w : Code := (J (J (J (J (J (V 250) (V 251)) (V 224)) (V 127)) (J (V 189) (J (J (V 262) (V 33)) (J (V 230) (J (V 3) (V 7)))))) (J (J (V 109) (V 158)) (J (V 237) (J (J (J (V 41) (V 243)) (J (V 244) (V 247))) (V 246)))))
def n22d4 := F Wd 246 (Y n22w 262 256 [0x16e8a7da847f714dbd587e])
def n22x4 := (B n22d4)
def n22d5 := F Wd 246 (Y n22w 262 256 [0x2e15dd784ec0dcac3ed586ded585e])
def n22x5 := (B n22d5)
def n22d6 := F Wd 246 (Y n22w 262 256 [0xb561])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 7 := by
  have f4 := S n22cfg (nx := B []) (nl := 0) (Z n22T 3) rfl rfl
  have q4 : L n22T 4 n22d4 := (f4 n22d4 (U 2 512 []) (by decide +kernel))
  have e4 : 4 = n22d4.length := by decide +kernel
  have f5 := S n22cfg (nx := n22x4) q4 e4 rfl
  have q5 : L n22T 5 n22d5 := (f5 n22d5 (U 16 128 [0x2ac10b495ca7080]) (by decide +kernel))
  have e5 : 6 = n22d5.length := by decide +kernel
  have f6 := S n22cfg (nx := n22x5) q5 e5 rfl
  have q6 : L n22T 6 n22d6 := (f6 n22d6 (U 16 128 [0x59d554c4a4b40805077e070704516531314134310301]) (by decide +kernel))
  exact lowSearch n22B q6 (by decide +kernel)
def n23T := 0x7ea07ea07ea07ea
def n23R : List Nat := [0,1,2,3]
def n23E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n23B : Bp n23T n23R n23E := by decide +kernel
def n23z0 : List SliceD := [(0x5555,4,[3,1,2],false),(0x3333,3,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],true),(0xaa55,5,[1,2,0],false),(0xcc33,4,[0,2,1],false)]
def n23Z : List SliceD := n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : GoodSlices n23R n23T n23Z :=
  (show GoodSlices n23R n23T n23z0 from zCons (mkMap (m := 0x2650) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6412) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x6053) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6426) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x6462) n3B n3L (by decide +kernel)) (zNil)))))))
def n23C := (BC (C 13 33554432 20 [0xd00047080011b400111a00040100044080023a4000860000014000004000003000000000000400000]))
def n23X := cutIndex n23Z n23C
def n23t : Tabs := (n23C.flatten.map (mkCut true n23Z),[],[[]],[1,3,5,6,7,8,9,10],[0,2,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 13 8 8 n23X := mkDagCfgOf n23B n23tp (cutIndex_flat _ _) (by decide +kernel)
def n23w : Code := (J (J (J (J (J (V 213) (V 230)) (J (V 250) (J (V 19) (V 29)))) (J (J (J (V 69) (V 125)) (J (J (V 15) (V 35)) (J (V 36) (V 52)))) (J (J (J (V 59) (V 76)) (J (V 111) (V 112))) (J (J (V 121) (V 161)) (J (V 163) (V 170)))))) (J (V 109) (V 127))) (J (J (J (J (J (J (V 184) (V 193)) (J (V 202) (V 232))) (V 33)) (J (V 178) (V 247))) (V 158)) (J (J (J (J (J (V 248) (V 262)) (V 120)) (V 249)) (V 246)) (V 189))))
def n23h : Code := (J (J (J (V 3) (J (V 5) (J (J (J (V 9) (V 11)) (J (V 12) (V 6))) (J (V 4) (J (V 10) (J (V 7) (V 8))))))) (V 13)) (J (V 0) (J (V 2) (V 1))))
def n23d3 := F Wd 246 (Y n23w 262 256 [0x83d8efe552fc80fc6a379458])
def n23x3 := (B n23d3)
def n23d4 := F Wd 246 (Y n23w 262 256 [0x83a6ebc2842883e7c0cffc9f793f72ecc11ec99f3e9b1e7ddb33ee58afdca6583dc25c3d432fa6ae97ee4d2e1e7d3946fe51e2fdc98])
def n23x4 := (B n23d4)
def n23d5 := F Wd 246 (Y n23w 262 256 [0x30403cfa6ecfb8e2bf7212fdca37ee5c5fb914])
def n23x5 := (B n23d5)
def n23d6 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 7 := by
  have f3 := S n23cfg (nx := B []) (nl := 0) (Z n23T 2) rfl rfl
  have q3 : L n23T 3 n23d3 := (f3 n23d3 (U 2 512 []) (by decide +kernel))
  have e3 : 5 = n23d3.length := by decide +kernel
  have f4 := S n23cfg (nx := n23x3) q3 e3 rfl
  have q4 : L n23T 4 n23d4 := (f4 n23d4 (U 32 102 [0x4588c1010060004af63d4e480088800701000781ae08da1]) (by decide +kernel))
  have e4 : 23 = n23d4.length := by decide +kernel
  have f5 := S n23cfg (nx := n23x4) q4 e4 rfl
  have q5 : L n23T 5 n23d5 := (f5 n23d5 (Y n23h 13 64 [0xfffc72974368a43e7f84a0866625ecf1cfbfffd8a178b8b5f9543d10a3a93d51865af4af5b42674d9f36d09703d139d343550ecc12d5eaf2e2a89885ae4af569,0x5b42684db09c10d4dcab78affa338a610a74]) (by decide +kernel))
  have e5 : 8 = n23d5.length := by decide +kernel
  have f6 := S n23cfg (nx := n23x5) q5 e5 rfl
  have q6 : L n23T 6 n23d6 := (f6 n23d6 (U 32 102 [0x78a821b47113862286611064180461]) (by decide +kernel))
  exact lowSearch n23B q6 (by decide +kernel)
def n24T := 0x3da03da03da03da
def n24R : List Nat := [0,1,2,3]
def n24E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem n24B : Bp n24T n24R n24E := by decide +kernel
def n24z0 : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0xff,4,[0,1,2],true),(0xa5a5,5,[0,1,3],false),(0xc3c3,4,[3,0,1],true),(0xcc33,4,[0,2,1],false)]
def n24Z : List SliceD := n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : GoodSlices n24R n24T n24Z :=
  (show GoodSlices n24R n24T n24z0 from zCons (mkMap (m := 0x6240) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6341) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x4062) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x643) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6242) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x2774) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6462) n5B n5L (by decide +kernel)) (zNil)))))))))
def n24C := (IC 16 (BC (C 16 33554432 20 [0x800227400106200041100047880011040011d200043400000080010f0000030000008000008000003000000000000400000])) (BC (C 2 33554432 20 [0x2a00042900022])))
def n24X := cutIndex n24Z n24C
def n24t : Tabs := (n24C.flatten.map (mkCut true n24Z),[],[[]],[1,3,4,6,7,8,9],[0,2,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 18 7 9 n24X := mkDagCfgOf n24B n24tp (cutIndex_flat _ _) (by decide +kernel)
def n24w : Code := (J (J (V 189) (J (J (J (V 230) (J (J (V 234) (V 262)) (V 51))) (V 213)) (V 127))) (J (J (J (J (V 248) (J (V 57) (V 178))) (J (V 186) (J (V 249) (V 250)))) (J (V 109) (J (V 247) (J (J (V 14) (V 18)) (J (V 21) (V 36)))))) (J (V 158) (J (J (J (J (V 198) (V 224)) (J (J (V 17) (V 19)) (J (V 31) (V 38)))) (J (J (J (V 52) (V 59)) (J (V 122) (V 125))) (J (J (V 130) (V 151)) (J (V 155) (V 196))))) (V 246)))))
def n24h : Code := (J (J (J (J (V 4) (J (J (V 7) (V 11)) (V 12))) (V 2)) (V 0)) (J (J (J (J (J (J (V 14) (V 16)) (J (J (V 8) (V 13)) (J (V 15) (V 17)))) (V 6)) (J (J (V 5) (V 10)) (V 9))) (V 3)) (J (V 1) (V 18))))
def n24d3 := F Wd 246 (Y n24w 262 256 [0x341defaf768f8d1fbf4f3d])
def n24x3 := (B n24d3)
def n24d4 := F Wd 246 (Y n24w 262 256 [0x42271092e438c2337cd10f5d7c5c8c23cb2ff436d0f34611e547c7945fe879a21931cb978f2f3fd0f34797ef8f2b3f8f2bdf1e5a7f1396ef8f293f8979a3d91d,0x684b6d0ddf7d0d5fe3896d109])
def n24x4 := (B n24d4)
def n24d5 := F Wd 246 (Y n24w 262 256 [0x343de2e63f343225931611dbe5f1e5cbc796ef8f1d])
def n24x5 := (B n24d5)
def n24d6 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 7 := by
  have f3 := S n24cfg (nx := B []) (nl := 0) (Z n24T 2) rfl rfl
  have q3 : L n24T 3 n24d3 := (f3 n24d3 (U 16 128 [0xe]) (by decide +kernel))
  have e3 : 4 = n24d3.length := by decide +kernel
  have f4 := S n24cfg (nx := n24x3) q3 e3 rfl
  have q4 : L n24T 4 n24d4 := (f4 n24d4 (U 32 102 [0x4869001e04b9a9488613b1956198c02a60025744a5630a80a02d4a02d41030752cc1200401]) (by decide +kernel))
  have e4 : 31 = n24d4.length := by decide +kernel
  have f5 := S n24cfg (nx := n24x4) q4 e4 rfl
  have q5 : L n24T 5 n24d5 := (f5 n24d5 (Y n24h 18 64 [0x92485be484c04fe1e73e1af9044b7acdff40e7afbaaa4e94f598f49b9d54e8efc6213225def1cf653e4811d4b248afb6c90251e3a96db6da97829f835b6db6db,0x5b6d7abfdb6c7e2f577cdcdb6bdf387cc96d964be6f278d5c27e0efb3ce76c62df957918c63685be73b66cfa90fa0f41066d4dce9ce738afeaf55f67]) (by decide +kernel))
  have e5 : 10 = n24d5.length := by decide +kernel
  have f6 := S n24cfg (nx := n24x5) q5 e5 rfl
  have q6 : L n24T 6 n24d6 := (f6 n24d6 (U 32 102 [0x73d0c64c8e84b90720ef01406c1206a1]) (by decide +kernel))
  exact lowSearch n24B q6 (by decide +kernel)
def n25T := 0x7f007f007f007f0
def n25R : List Nat := [0,1,2,3]
def n25E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n25B : Bp n25T n25R n25E := by decide +kernel
def n25z0 : List SliceD := [(0xaaaa,4,[2,1,3],false)]
def n25Z : List SliceD := n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : GoodSlices n25R n25T n25Z :=
  (show GoodSlices n25R n25T n25z0 from zCons (mkMap (m := 0x6241) n3B n3L (by decide +kernel)) (zNil))
def n25C := (BC (C 5 2097152 24 [0x1000478002240008e0004200000]))
def n25X := cutIndex n25Z n25C
def n25t : Tabs := (n25C.flatten.map (mkCut true n25Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 5 7 9 n25X := mkDagCfgOf n25B n25tp (cutIndex_flat _ _) (by decide +kernel)
def n25d4 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 5 := by
  have f4 := S n25cfg (nx := B []) (nl := 0) (Z n25T 3) rfl rfl
  have q4 : L n25T 4 n25d4 := (f4 n25d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact lowSearch n25B q4 (by decide +kernel)
def n26T := 0x25a025a025a025a
def n26R : List Nat := [0,1,2,3]
def n26E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem n26B : Bp n26T n26R n26E := by decide +kernel
def n26z0 : List SliceD := [(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0x9999,4,[0,2,3],false),(0xaa55,4,[2,1,0],false),(0xcc33,4,[0,2,1],false)]
def n26Z : List SliceD := n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : GoodSlices n26R n26T n26Z :=
  (show GoodSlices n26R n26T n26z0 from zCons (mkMap (m := 0x4602) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6412) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x6246) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6462) n5B n5L (by decide +kernel)) (zNil))))))
def n26C := (BC (C 11 33554432 20 [0x40011ca0008d00000028002284001102000425000414000003000000000000400000]))
def n26X := cutIndex n26Z n26C
def n26t : Tabs := (n26C.flatten.map (mkCut true n26Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 11 5 11 n26X := mkDagCfgOf n26B n26tp (cutIndex_flat _ _) (by decide +kernel)
def n26w : Code := (J (J (V 189) (J (J (J (J (V 28) (V 33)) (J (V 82) (V 94))) (J (J (V 97) (V 153)) (J (V 178) (V 213)))) (V 246))) (J (J (V 109) (J (J (J (V 230) (V 248)) (J (V 249) (V 250))) (J (J (V 262) (V 26)) (J (V 71) (J (V 18) (V 19)))))) (J (V 127) (V 158))))
def n26h : Code := (J (V 0) (J (J (J (V 3) (J (V 8) (J (V 4) (V 5)))) (V 1)) (J (J (J (J (V 6) (V 7)) (J (V 9) (V 10))) (V 2)) (V 11))))
def n26d3 := F Wd 246 (Y n26w 262 256 [0xf652c76161bb6eecfd])
def n26x3 := (B n26d3)
def n26d4 := F Wd 246 (Y n26w 262 256 [0x22ebd0a8d794f5338ec958ece58ecbb8ecc58ecdb8ecbd])
def n26x4 := (B n26d4)
def n26d5 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 6 := by
  have f3 := S n26cfg (nx := B []) (nl := 0) (Z n26T 2) rfl rfl
  have q3 : L n26T 3 n26d3 := (f3 n26d3 (U 2 512 []) (by decide +kernel))
  have e3 : 4 = n26d3.length := by decide +kernel
  have f4 := S n26cfg (nx := n26x3) q3 e3 rfl
  have q4 : L n26T 4 n26d4 := (f4 n26d4 (U 16 128 [0x870354b203610d201e210c3001c01a980]) (by decide +kernel))
  have e4 : 10 = n26d4.length := by decide +kernel
  have f5 := S n26cfg (nx := n26x4) q4 e4 rfl
  have q5 : L n26T 5 n26d5 := (f5 n26d5 (Y n26h 11 32 [0x16f5fa78f0a50bb9f877767977f0a]) (by decide +kernel))
  exact lowSearch n26B q5 (by decide +kernel)
def n27T := 0x246024602460246
def n27R : List Nat := [0,1,2,3]
def n27E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n27B : Bp n27T n27R n27E := by decide +kernel
def n27z0 : List SliceD := [(0xf0f,4,[0,3,1],false)]
def n27Z : List SliceD := n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : GoodSlices n27R n27T n27Z :=
  (show GoodSlices n27R n27T n27z0 from zCons (mkMap (m := 0x4062) n3B n3L (by decide +kernel)) (zNil))
def n27C := (BC (C 5 2097152 24 [0x1000478002240008e0004200000]))
def n27X := cutIndex n27Z n27C
def n27t : Tabs := (n27C.flatten.map (mkCut true n27Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 5 4 12 n27X := mkDagCfgOf n27B n27tp (cutIndex_flat _ _) (by decide +kernel)
def n27d4 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 5 := by
  have f4 := S n27cfg (nx := B []) (nl := 0) (Z n27T 3) rfl rfl
  have q4 : L n27T 4 n27d4 := (f4 n27d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact lowSearch n27B q4 (by decide +kernel)
def n28T := 0x1a001a001a001a
def n28R : List Nat := [0,1,2,3]
def n28E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n28B : Bp n28T n28R n28E := by decide +kernel
def n28z0 : List SliceD := [(0x3333,4,[0,2,3],false)]
def n28Z : List SliceD := n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : GoodSlices n28R n28T n28Z :=
  (show GoodSlices n28R n28T n28z0 from zCons (mkMap (m := 0x6402) n5B n5L (by decide +kernel)) (zNil))
def n28C := (BC (C 5 2097152 24 [0x10004680022c0010a0008200000]))
def n28X := cutIndex n28Z n28C
def n28t : Tabs := (n28C.flatten.map (mkCut true n28Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 5 3 13 n28X := mkDagCfgOf n28B n28tp (cutIndex_flat _ _) (by decide +kernel)
def n28d4 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 5 := by
  have f4 := S n28cfg (nx := B []) (nl := 0) (Z n28T 3) rfl rfl
  have q4 : L n28T 4 n28d4 := (f4 n28d4 (U 8 170 [0x23000440]) (by decide +kernel))
  exact lowSearch n28B q4 (by decide +kernel)
def n29T := 0xa515a000a515a
def n29R : List Nat := [0,1,2,3,4]
def n29E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
theorem n29B : Bp n29T n29R n29E := by decide +kernel
def n29z0 : List SliceD := [(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,4,3],false),(0x330033,4,[0,4,2],false),(0xffff,6,[1,2,3,0],false),(0xcccc,4,[2,3,0],false),(0xf0f00f0f,5,[0,1,3,2],false)]
def n29Z : List SliceD := n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : GoodSlices n29R n29T n29Z :=
  (show GoodSlices n29R n29T n29z0 from zCons (mkMap (m := 0x86402) n6B n6L (by decide +kernel)) (zCons (mkMap (m := 0x86412) n27B n27L (by decide +kernel)) (zCons (mkMap (m := 0x68042) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x40602) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6428) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x4216) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x86842) n28B n28L (by decide +kernel)) (zNil))))))))
def n29C := (BC (C 7 33554432 20 [0x60000020000014000006000002000000800000000000]))
def n29X := cutIndex n29Z n29C
def n29t : Tabs := (n29C.flatten.map (mkCut true n29Z),[],[],[1,3,4,6,8,12,14,17,19],[0,2,5,7,9,10,11,13,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 7 9 23 n29X := mkDagCfgOf n29B n29tp (cutIndex_flat _ _) (by decide +kernel)
def n29w : Code := (J (J (V 237) (V 262)) (J (J (V 109) (V 127)) (J (V 158) (V 189))))
def n29d6 := F Wd 246 (Y n29w 262 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 7 := by
  have f6 := S n29cfg (nx := B []) (nl := 0) (Z n29T 5) rfl rfl
  have q6 : L n29T 6 n29d6 := (f6 n29d6 (U 8 170 [0x6dbd9249248004020000004092591b6d2480040]) (by decide +kernel))
  exact lowSearch n29B q6 (by decide +kernel)
def n30T := 0x8e8e8e8e8e8e8e8e
def n30R : List Nat := [0,1,2]
def n30E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n30B : Bp n30T n30R n30E := by decide +kernel
def n30Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : GoodSlices n30R n30T n30Z :=
  zNil
def n30C := (BC [])
def n30X := cutIndex n30Z n30C
def n30t : Tabs := (n30C.flatten.map (mkCut true n30Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 0 4 4 n30X := mkDagCfgOf n30B n30tp (cutIndex_flat _ _) (by decide +kernel)
def n30d3 := F Wd 246 ((U 256 64 [0x9e7f6d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 4 := by
  have f3 := S n30cfg (nx := B []) (nl := 0) (Z n30T 2) rfl rfl
  have q3 : L n30T 3 n30d3 := (f3 n30d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n30B q3 (by decide +kernel)
def n31T := 0x22e022e022e022e
def n31R : List Nat := [0,1,2,3]
def n31E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n31B : Bp n31T n31R n31E := by decide +kernel
def n31z0 : List SliceD := [(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false),(0xaa55,4,[0,1,2],false)]
def n31Z : List SliceD := n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : GoodSlices n31R n31T n31Z :=
  (show GoodSlices n31R n31T n31z0 from zCons (mkMap (m := 0x4271) n30B n30L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x642) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x2642) n5B n5L (by decide +kernel)) (zNil)))))
def n31C := (BC (C 4 16777216 21 [0xc00000800000400000000000]))
def n31X := cutIndex n31Z n31C
def n31t : Tabs := (n31C.flatten.map (mkCut true n31Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 4 5 11 n31X := mkDagCfgOf n31B n31tp (cutIndex_flat _ _) (by decide +kernel)
def n31w : Code := (J (J (J (V 48) (V 109)) (J (V 246) (J (V 21) (V 186)))) (J (J (V 127) (J (J (V 230) (V 249)) (J (V 262) (V 15)))) (J (V 189) (V 158))))
def n31d2 := F Wd 246 ((U 256 64 [0x9e3015]).take 3)
def n31x2 := (B n31d2)
def n31d3 := F Wd 246 (Y n31w 262 256 [0x5f70b98c9f1d])
def n31x3 := (B n31d3)
def n31d4 := F Wd 246 (Y n31w 262 256 [0x12babee627c84f99d])
def n31x4 := (B n31d4)
def n31d5 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 6 := by
  have f2 := S n31cfg (nx := B []) (nl := 0) (Z n31T 1) rfl rfl
  have q2 : L n31T 2 n31d2 := (f2 n31d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n31d2.length := by decide +kernel
  have f3 := S n31cfg (nx := n31x2) q2 e2 rfl
  have q3 : L n31T 3 n31d3 := (f3 n31d3 (U 8 170 [0x24]) (by decide +kernel))
  have e3 : 3 = n31d3.length := by decide +kernel
  have f4 := S n31cfg (nx := n31x3) q3 e3 rfl
  have q4 : L n31T 4 n31d4 := (f4 n31d4 (U 16 128 [0x1526497600430]) (by decide +kernel))
  have e4 : 4 = n31d4.length := by decide +kernel
  have f5 := S n31cfg (nx := n31x4) q4 e4 rfl
  have q5 : L n31T 5 n31d5 := (f5 n31d5 (U 16 128 [0x217124a2186120021001050000]) (by decide +kernel))
  exact lowSearch n31B q5 (by decide +kernel)
def n32T := 0xa32fa000a32fa
def n32R : List Nat := [0,1,2,3,4]
def n32E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,4,20)]
theorem n32B : Bp n32T n32R n32E := by decide +kernel
def n32z0 : List SliceD := [(0xaaaaaaaa,4,[3,1,2,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,4,3],false),(0xc3c3c3c3,6,[0,1,3,4],false)]
def n32Z : List SliceD := n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : GoodSlices n32R n32T n32Z :=
  (show GoodSlices n32R n32T n32z0 from zCons (mkMap (m := 0x83651) n15B n15L (by decide +kernel)) (zCons (mkMap (m := 0x86402) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x68412) n17B n17L (by decide +kernel)) (zCons (mkMap (m := 0x86442) n31B n31L (by decide +kernel)) (zNil)))))
def n32C := (BC (C 4 16777216 21 [0x800000400000d00022000000]))
def n32X := cutIndex n32Z n32C
def n32t : Tabs := (n32C.flatten.map (mkCut true n32Z),[],[],[1,3,4,5,6,7,9,12,13,17,19],[0,2,8,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 4 11 21 n32X := mkDagCfgOf n32B n32tp (cutIndex_flat _ _) (by decide +kernel)
def n32w : Code := (J (J (V 237) (V 262)) (J (J (V 109) (V 127)) (J (V 158) (V 189))))
def n32d5 := F Wd 246 (Y n32w 262 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 6 := by
  have f5 := S n32cfg (nx := B []) (nl := 0) (Z n32T 4) rfl rfl
  have q5 : L n32T 5 n32d5 := (f5 n32d5 (U 4 256 [0xbe4]) (by decide +kernel))
  exact lowSearch n32B q5 (by decide +kernel)
def n33T := 0x3de03de03de03de
def n33R : List Nat := [0,1,2,3]
def n33E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n33B : Bp n33T n33R n33E := by decide +kernel
def n33z0 : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xff,4,[0,2,1],true)]
def n33Z : List SliceD := n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : GoodSlices n33R n33T n33Z :=
  (show GoodSlices n33R n33T n33z0 from zCons (mkMap (m := 0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x6341) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x2074) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x463) n5B n5L (by decide +kernel)) (zNil))))))
def n33C := (BC (C 5 33554432 20 [0xc000004000000000002000000400000]))
def n33X := cutIndex n33Z n33C
def n33t : Tabs := (n33C.flatten.map (mkCut true n33Z),[],[],[1,2,3,4,6,7,8,9],[0,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 5 8 8 n33X := mkDagCfgOf n33B n33tp (cutIndex_flat _ _) (by decide +kernel)
def n33d5 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 6 := by
  have f5 := S n33cfg (nx := B []) (nl := 0) (Z n33T 4) rfl rfl
  have q5 : L n33T 5 n33d5 := (f5 n33d5 (U 8 170 [0x92492648e40490441024c2]) (by decide +kernel))
  exact lowSearch n33B q5 (by decide +kernel)
def n34T := 0x39a039a039a039a
def n34R : List Nat := [0,1,2,3]
def n34E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
theorem n34B : Bp n34T n34R n34E := by decide +kernel
def n34z0 : List SliceD := [(0x5555,4,[2,3,1],false),(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[1,2,0],true),(0xa5a5,5,[0,1,3],false),(0xc3c3,3,[0,3,1],false)]
def n34z1 : List SliceD := [(0xcc33,4,[0,2,1],false)]
def n34Z : List SliceD := (n34z0 ++ n34z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : GoodSlices n34R n34T n34Z :=
  (zAppend (show GoodSlices n34R n34T n34z0 from zCons (mkMap (m := 0x4260) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x6341) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x4062) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6143) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x526) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x6242) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x4662) n0B n0L (by decide +kernel)) (zNil))))))))) (show GoodSlices n34R n34T n34z1 from zCons (mkMap (m := 0x6462) n5B n5L (by decide +kernel)) (zNil)))
def n34C := (IC 16 (BC (C 16 67108864 19 [0x48105195000214400104100046081190810004224000858000008000000800000400000140000030000001000410000000400000])) (BC (C 11 67108864 19 [0x1c0000084001151000464400114204541840010920454204001151000422400089500023])))
def n34X := cutIndex n34Z n34C
def n34t : Tabs := (n34C.flatten.map (mkCut true n34Z),[],[[]],[1,3,4,7,8,9],[0,2,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 27 6 10 n34X := mkDagCfgOf n34B n34tp (cutIndex_flat _ _) (by decide +kernel)
def n34w : Code := (J (J (V 189) (J (J (V 248) (J (V 198) (V 224))) (V 158))) (J (J (J (J (J (V 249) (V 250)) (J (J (V 17) (V 18)) (J (V 114) (V 130)))) (V 109)) (V 127)) (J (J (V 246) (J (J (J (V 151) (V 155)) (V 14)) (V 186))) (J (V 213) (J (V 247) (J (J (V 262) (V 57)) (V 51)))))))
def n34h : Code := (J (J (J (J (J (V 18) (J (J (V 11) (V 15)) (J (V 20) (V 22)))) (J (J (J (J (V 8) (V 21)) (J (V 25) (V 26))) (V 14)) (V 16))) (V 1)) (J (V 0) (J (V 4) (J (J (V 19) (V 23)) (V 17))))) (J (J (V 27) (J (J (V 2) (V 13)) (J (J (V 7) (J (V 12) (V 24))) (V 10)))) (J (J (V 9) (V 6)) (J (V 5) (V 3)))))
def n34d3 := F Wd 246 (Y n34w 262 256 [0x2ead4dd55ee1137ff3d6eb])
def n34x3 := (B n34d3)
def n34d4 := F Wd 246 (Y n34w 262 256 [0xb9b7b9a5d3d1b7b9b25188dc6c9b9abcd66f9b84e6af7854522b19fccd64899b2d6af0135feb])
def n34x4 := (B n34d4)
def n34d5 := F Wd 246 (Y n34w 262 256 [0x2e6a66cb50b988c2ec9809acfe66b344cd6b])
def n34x5 := (B n34d5)
def n34d6 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 7 := by
  have f3 := S n34cfg (nx := B []) (nl := 0) (Z n34T 2) rfl rfl
  have q3 : L n34T 3 n34d3 := (f3 n34d3 (U 16 128 [0xf9fb9b]) (by decide +kernel))
  have e3 : 5 = n34d3.length := by decide +kernel
  have f4 := S n34cfg (nx := n34x3) q3 e3 rfl
  have q4 : L n34T 4 n34d4 := (f4 n34d4 (U 32 102 [0x109ad4a52e4b539c0ef7bedd6759221971f10d89ea43c6040a575304a529879ad4b49fe192a29a1ec00318edd1929a2ab234dd23304e70846311492a52a12]) (by decide +kernel))
  have e4 : 18 = n34d4.length := by decide +kernel
  have f5 := S n34cfg (nx := n34x4) q4 e4 rfl
  have q5 : L n34T 5 n34d5 := (f5 n34d5 (Y n34h 27 64 [0x624928b177777870f64311edf6fb8f84fbbbf7e03efeff8bfc87f7f6cc67fafedf41fff7f897bffffbb33fffdfce7e25e06033379d2de70b640f1079a4924924,0x66291b19b19c86335b0d4ddddeeeea376f6f43c4b61a495cae5b2d94d35fdfcd34d36eeeea8dd6a28e96398e51d2f94a566711a4a4a45128a28a27ca64ebeed4,0xc92a9566ad56]) (by decide +kernel))
  have e5 : 9 = n34d5.length := by decide +kernel
  have f6 := S n34cfg (nx := n34x5) q5 e5 rfl
  have q6 : L n34T 6 n34d6 := (f6 n34d6 (U 64 85 [0x15c14410684679d16214611b0638012011411817c1]) (by decide +kernel))
  exact lowSearch n34B q6 (by decide +kernel)
def n35T := 0xfb1aa000fb1aa
def n35R : List Nat := [0,1,2,3,4]
def n35E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,9,13),(3,0,8),(4,0,16)]
theorem n35B : Bp n35T n35R n35E := by decide +kernel
def n35z0 : List SliceD := [(0x55555555,5,[3,4,1,2],false),(0x33333333,7,[0,2,3,4],false),(0xcccccccc,5,[2,4,3,0],false),(0xf0f0f0f,5,[0,4,1,3],false),(0xffff,5,[1,3,2,0],true),(0x11111111,4,[3,2,4],false),(0x5050505,4,[4,1,3],false),(0xf0f,4,[0,1,3],false)]
def n35Z : List SliceD := n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : GoodSlices n35R n35T n35Z :=
  (show GoodSlices n35R n35T n35z0 from zCons (mkMap (m := 0x42860) n27B n27L (by decide +kernel)) (zCons (mkMap (m := 0x86402) n24B n24L (by decide +kernel)) (zCons (mkMap (m := 0x56319) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0x48062) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x5628) n11B n11L (by decide +kernel)) (zCons (mkMap (m := 0x62400) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x26040) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n3B n3L (by decide +kernel)) (zNil)))))))))
def n35C := (BC (C 16 33554432 20 [0x28003514001a78000005000472800229400188a000c2500043280020e000000800000c000004000005000002000000000000]))
def n35X := cutIndex n35Z n35C
def n35t : Tabs := (n35C.flatten.map (mkCut true n35Z),[],[],[1,3,5,7,8,12,13,15,16,17,18,19],[0,2,4,6,9,10,11,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 16 12 20 n35X := mkDagCfgOf n35B n35tp (cutIndex_flat _ _) (by decide +kernel)
def n35w : Code := (J (J (V 237) (V 262)) (J (J (V 109) (V 127)) (J (V 158) (V 189))))
def n35d7 := F Wd 246 (Y n35w 262 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 8 := by
  have f7 := S n35cfg (nx := B []) (nl := 0) (Z n35T 6) rfl rfl
  have q7 : L n35T 7 n35d7 := (f7 n35d7 (U 16 128 [0x1fe114d4c4b415253153235242341a099080704060520530]) (by decide +kernel))
  exact lowSearch n35B q7 (by decide +kernel)
def n36T := 0xef03e000ef03e
def n36R : List Nat := [0,1,2,3,4]
def n36E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,4,20)]
theorem n36B : Bp n36T n36R n36E := by decide +kernel
def n36z0 : List SliceD := [(0x55555555,5,[2,1,3,4],false),(0xaaaaaaaa,5,[1,2,4,3],false),(0x33333333,4,[0,2,3,4],false),(0x44444444,4,[2,4,3],false),(0xff00ff,5,[0,1,4,2],false),(0xffff,6,[0,3,1,2],true),(0x22222222,3,[3,2,4],false),(0xaaaa,4,[3,1,2],true)]
def n36z1 : List SliceD := [(0xc3c3c3c3,5,[1,3,0,4],false),(0x330033,3,[0,2,4],false),(0xcccc3333,5,[0,2,3,1],false)]
def n36Z : List SliceD := (n36z0 ++ n36z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : GoodSlices n36R n36T n36Z :=
  (zAppend (show GoodSlices n36R n36T n36z0 from zCons (mkMap (m := 0x86350) n6B n6L (by decide +kernel)) (zCons (mkMap (m := 0x68531) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x86402) n16B n16L (by decide +kernel)) (zCons (mkMap (m := 0x46310) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x60842) n11B n11L (by decide +kernel)) (zCons (mkMap (m := 0x4872) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x63401) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x2651) n3B n3L (by decide +kernel)) (zNil))))))))) (show GoodSlices n36R n36T n36z1 from zCons (mkMap (m := 0x84337) n27B n27L (by decide +kernel)) (zCons (mkMap (m := 0x60402) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x86482) n12B n12L (by decide +kernel)) (zNil)))))
def n36C := (BC (C 11 67108864 19 [0x140000070000028000008000000c00000400000040000090000000000006000000800000]))
def n36X := cutIndex n36Z n36C
def n36t : Tabs := (n36C.flatten.map (mkCut true n36Z),[],[],[1,2,3,4,5,12,13,14,15,17,18,19],[0,6,7,8,9,10,11,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 11 12 20 n36X := mkDagCfgOf n36B n36tp (cutIndex_flat _ _) (by decide +kernel)
def n36w : Code := (J (J (V 237) (V 262)) (J (J (V 109) (V 127)) (J (V 158) (V 189))))
def n36d6 := F Wd 246 (Y n36w 262 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 7 := by
  have f6 := S n36cfg (nx := B []) (nl := 0) (Z n36T 5) rfl rfl
  have q6 : L n36T 6 n36d6 := (f6 n36d6 (U 16 128 [0x53539a99993553806035053070601212122513122412021410]) (by decide +kernel))
  exact lowSearch n36B q6 (by decide +kernel)
def n37T := 0x3dcdc0003dcdc
def n37R : List Nat := [0,1,2,3,4]
def n37E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
theorem n37B : Bp n37T n37R n37E := by decide +kernel
def n37z0 : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[2,4,0,3],false),(0x5050505,4,[1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xaa00aa,4,[1,2,4],false)]
def n37Z : List SliceD := n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : GoodSlices n37R n37T n37Z :=
  (show GoodSlices n37R n37T n37z0 from zCons (mkMap (m := 0x86420) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x86421) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x48206) n27B n27L (by decide +kernel)) (zCons (mkMap (m := 0x64020) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x80642) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x60421) n3B n3L (by decide +kernel)) (zNil)))))))
def n37C := (BC (C 6 33554432 20 [0x20000014000006000001000001000000000000]))
def n37X := cutIndex n37Z n37C
def n37t : Tabs := (n37C.flatten.map (mkCut true n37Z),[],[],[2,3,4,6,7,10,11,12,14,15,16,17],[0,1,5,8,9,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 6 12 20 n37X := mkDagCfgOf n37B n37tp (cutIndex_flat _ _) (by decide +kernel)
def n37w : Code := (J (J (V 237) (V 262)) (J (J (V 109) (V 127)) (J (V 158) (V 189))))
def n37h : Code := (J (J (J (J (V 2) (J (V 5) (V 6))) (V 4)) (V 3)) (J (V 1) (V 0)))
def n37d6 := F Wd 246 (Y n37w 262 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 7 := by
  have f6 := S n37cfg (nx := B []) (nl := 0) (Z n37T 5) rfl rfl
  have q6 : L n37T 6 n37d6 := (f6 n37d6 (Y n37h 6 8 [0x144924aaaaa55555555fc3ffc3fffdf]) (by decide +kernel))
  exact lowSearch n37B q6 (by decide +kernel)
def n38T := 0x18a018a018a018a
def n38R : List Nat := [0,1,2,3]
def n38E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem n38B : Bp n38T n38R n38E := by decide +kernel
def n38z0 : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,5,[0,1,3],false)]
def n38Z : List SliceD := n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok : GoodSlices n38R n38T n38Z :=
  (show GoodSlices n38R n38T n38z0 from zCons (mkMap (m := 0x4602) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6242) n19B n19L (by decide +kernel)) (zNil)))))
def n38C := (BC (C 5 16777216 21 [0xd00043c00000800000400000000000]))
def n38X := cutIndex n38Z n38C
def n38t : Tabs := (n38C.flatten.map (mkCut true n38Z),[],[[]],[1,3,7,8],[0,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 5 4 12 n38X := mkDagCfgOf n38B n38tp (cutIndex_flat _ _) (by decide +kernel)
def n38w : Code := (J (J (V 158) (J (V 246) (J (V 14) (V 74)))) (J (J (J (J (V 57) (V 97)) (J (V 213) (V 262))) (V 109)) (J (V 127) (V 189))))
def n38h : Code := (J (V 0) (J (V 1) (J (J (V 4) (J (V 2) (V 3))) (V 5))))
def n38d3 := F Wd 246 (Y n38w 262 256 [0x3ca143e6])
def n38x3 := (B n38d3)
def n38d4 := F Wd 246 (Y n38w 262 256 [0xa78eae3b15c77971d6])
def n38x4 := (B n38d4)
def n38d5 := F Wd 246 ((U 256 64 [0xbd9e7f6d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 6 := by
  have f3 := S n38cfg (nx := B []) (nl := 0) (Z n38T 2) rfl rfl
  have q3 : L n38T 3 n38d3 := (f3 n38d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n38d3.length := by decide +kernel
  have f4 := S n38cfg (nx := n38x3) q3 e3 rfl
  have q4 : L n38T 4 n38d4 := (f4 n38d4 (U 8 170 [0x21c0b0ad]) (by decide +kernel))
  have e4 : 4 = n38d4.length := by decide +kernel
  have f5 := S n38cfg (nx := n38x4) q4 e4 rfl
  have q5 : L n38T 5 n38d5 := (f5 n38d5 (Y n38h 5 16 [0x554006ebe3bf550]) (by decide +kernel))
  exact lowSearch n38B q5 (by decide +kernel)
def n39T := 0x193f0a00193f0a
def n39R : List Nat := [0,1,2,3,4]
def n39E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,1,5),(3,0,8),(4,0,16)]
theorem n39B : Bp n39T n39R n39E := by decide +kernel
def n39z0 : List SliceD := [(0x55555555,6,[3,2,4,1],false),(0xaaaaaaaa,5,[2,1,3,4],false),(0x33333333,6,[2,3,0,4],false),(0xcccccccc,4,[0,3,4,2],false),(0xf0f0f0f,6,[1,3,0,4],true),(0xf0f0f0f0,5,[3,0,4,1],false),(0xff00ff,5,[0,1,4,2],false),(0xffff,4,[3,0,1,2],false)]
def n39z1 : List SliceD := [(0xffff0000,5,[0,2,1,3],false),(0x5050505,4,[3,1,4],false),(0x50505050,4,[3,4,1],false),(0xaaaa5555,6,[3,1,2,0],false),(0x3030303,4,[0,3,4],false),(0xc0c0c0c,3,[0,3,4],false),(0x30303030,4,[3,0,4],false),(0xcc33cc33,5,[4,0,1,2],false)]
def n39z2 : List SliceD := [(0x330033,4,[4,2,0],false),(0xf00ff00f,7,[0,1,4,2],false),(0xf000f,4,[1,4,0],true),(0xf0f0000,4,[0,1,3],false),(0xff0000,4,[0,2,1],false)]
def n39Z : List SliceD := (n39z0 ++ (n39z1 ++ n39z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : GoodSlices n39R n39T n39Z :=
  (zAppend (show GoodSlices n39R n39T n39z0 from zCons (mkMap (m := 0x62480) n26B n26L (by decide +kernel)) (zCons (mkMap (m := 0x86351) n20B n20L (by decide +kernel)) (zCons (mkMap (m := 0x84206) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x64812) n17B n17L (by decide +kernel)) (zCons (mkMap (m := 0x94026) n33B n33L (by decide +kernel)) (zCons (mkMap (m := 0x62184) n28B n28L (by decide +kernel)) (zCons (mkMap (m := 0x70843) n6B n6L (by decide +kernel)) (zCons (mkMap (m := 0x2864) n15B n15L (by decide +kernel)) (zNil))))))))) (zAppend (show GoodSlices n39R n39T n39z1 from zCons (mkMap (m := 0x18463) n28B n28L (by decide +kernel)) (zCons (mkMap (m := 0x62040) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x42160) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x82658) n38B n38L (by decide +kernel)) (zCons (mkMap (m := 0x64002) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x64012) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x62104) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x26864) n6B n6L (by decide +kernel)) (zNil))))))))) (show GoodSlices n39R n39T n39z2 from zCons (mkMap (m := 0x20406) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x68842) n34B n34L (by decide +kernel)) (zCons (mkMap (m := 0x50026) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x16043) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x10463) n3B n3L (by decide +kernel)) (zNil))))))))
def n39C := (IC 32 (IC 16 (BC (C 16 134217728 18 [0xb400186000000210006172000433400104200000200000038000006000000a0000034000001800000a000000a800119500021])) (BC (C 16 134217728 18 [0x5a000d32000001200000190004404102d004001a1c8002239000237800001040011c80000050000001000000e0000026000002c00000]))) (IC 16 (BC (C 16 134217728 18 [0x20008344000820800222e08b6132000c0640011e7020a3220616a840d447040008e080010b10002102000814400088c80031010006a])) (IC 16 (BC (C 16 134217728 18 [0x42000d334001190800355100044420008f1000000080030b000000420004464001144800358100069520008d34001090800311608144])) (BC (C 4 134217728 18 [0x200086682351e8800238208f41])))))
def n39X := cutIndex n39Z n39C
def n39t : Tabs := (n39C.flatten.map (mkCut true n39Z),[],[[]],[1,3,8,9,10,11,12,13,16,19,20],[0,2,4,5,6,7,14,15,17,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 68 11 21 n39X := mkDagCfgOf n39B n39tp (cutIndex_flat _ _) (by decide +kernel)
def n39w : Code := (J (J (J (J (V 109) (V 248)) (V 127)) (J (J (J (J (J (V 224) (V 244)) (J (J (V 228) (V 40)) (V 36))) (V 199)) (J (J (V 167) (J (V 251) (V 262))) (J (J (J (V 56) (V 63)) (J (V 66) (V 77))) (J (J (V 116) (V 123)) (J (V 128) (V 178)))))) (J (J (J (J (J (V 203) (V 227)) (J (V 231) (J (V 3) (V 11)))) (J (J (J (V 16) (V 17)) (J (V 54) (V 61))) (J (J (V 62) (V 74)) (J (V 110) (V 115))))) (J (J (J (J (V 117) (V 137)) (J (V 147) (V 149))) (J (J (V 164) (V 165)) (J (V 168) (V 173)))) (V 60))) (V 213)))) (J (J (J (J (V 247) (J (J (J (J (V 187) (V 191)) (J (V 210) (V 218))) (V 57)) (V 209))) (V 246)) (V 189)) (J (J (J (J (V 249) (J (V 119) (V 250))) (J (J (J (V 14) (V 22)) (J (V 31) (V 67))) (J (J (V 151) (V 155)) (J (V 159) (V 186))))) (V 158)) (V 237))))
def n39h : Code := (J (J (J (V 5) (V 3)) (J (J (J (V 0) (J (J (V 16) (J (J (J (J (V 46) (V 48)) (J (V 52) (V 54))) (V 36)) (J (V 50) (V 59)))) (J (V 30) (J (V 19) (J (J (J (V 57) (V 60)) (V 23)) (V 24)))))) (V 7)) (V 6))) (J (J (J (V 68) (V 9)) (J (J (V 20) (J (J (V 29) (V 15)) (V 10))) (J (V 17) (J (J (J (V 34) (J (V 55) (J (V 37) (V 40)))) (V 12)) (J (J (J (J (V 47) (V 58)) (J (V 61) (J (V 64) (V 28)))) (V 21)) (J (V 33) (J (V 14) (V 43)))))))) (J (J (J (V 13) (V 18)) (V 8)) (J (V 2) (J (J (J (V 42) (J (J (V 49) (J (V 22) (V 44))) (J (J (V 45) (V 63)) (J (J (V 38) (V 41)) (J (V 51) (V 53)))))) (J (V 11) (J (J (J (J (V 56) (V 62)) (J (V 65) (V 66))) (J (J (V 67) (J (V 25) (V 26))) (J (J (V 27) (V 31)) (J (V 35) (V 39))))) (J (V 1) (V 32))))) (V 4))))))
def n39d3 := F Wd 246 (Y n39w 262 256 [0xe3669cf945a9f74e8ca36318ca62])
def n39x3 := (B n39d3)
def n39d4 := F Wd 246 (Y n39w 262 256 [0x7f48a0feb560fea560f632b0fe959c9fd288e7f59a73ec5ada7f4ae8cf46e8fd28f0d631ae71ebd40e366c1f76a21f60d62])
def n39x4 := (B n39d4)
def n39d5 := F Wd 246 (Y n39w 262 256 [0x19f5ad1ed85826a7f52a3f483ec6dc7eb6703fac47b4feb7b519fd6e0d4fc43fd11b1fab9c7c6dc0feb360fb28e2985ec0539f6029c9cfb7004d3e9523d88f613,0xfea507f4a3c3758fd5cec3fadbd49fd6e5d4f952a382060ff483e456e3dbcb40fb72e83e56230fa548f6233a0])
def n39x5 := (B n39d5)
def n39d6 := F Wd 246 (Y n39w 262 256 [0x819a7db81a69fd6e07d283fcabcadc8f6238f6e1d06d3fadc0fb7028cfeb728a7f58fd6e07d818a7d80a73ef9e3f7eac3f6cce049cfb7024d3edcd84e7db81c6,0x7f07d221fec6c7ebe761fd6ce4fb73cd3edc734fc8db0fbd68f4a8f8e3e0d8fcadc42f6cce3db4b47b716813c15b81b53edc7b7026a7db])
def n39x6 := (B n39d6)
def n39d7 := F Wd 246 (Y n39w 262 256 [0xfeb72612af3d4abbf52aeed5f1fe6d58f82c7fa87e8443f7cc3f7eae3db33813edc0da9f6e059a7db81b4fb7014d3edc0a29f6e049cfb704e7db80c6])
def n39x7 := (B n39d7)
def n39d8 := F Wd 246 ((U 256 64 [0xedbd9e7f6d]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 9 := by
  have f3 := S n39cfg (nx := B []) (nl := 0) (Z n39T 2) rfl rfl
  have q3 : L n39T 3 n39d3 := (f3 n39d3 (U 2 512 []) (by decide +kernel))
  have e3 : 5 = n39d3.length := by decide +kernel
  have f4 := S n39cfg (nx := n39x3) q3 e3 rfl
  have q4 : L n39T 4 n39d4 := (f4 n39d4 (U 128 73 [0x448f2230a4f1e2b0880a2c4911810a]) (by decide +kernel))
  have e4 : 17 = n39d4.length := by decide +kernel
  have f5 := S n39cfg (nx := n39x4) q4 e4 rfl
  have q5 : L n39T 5 n39d5 := (f5 n39d5 (U 128 73 [0x4fa8a230ea2ae80aa73534f011660c881810a00b1622440814645124c84429101022a42c148658a191a2ac88865009d1458b2d1e202042448b162858324d9901,0x2020290000528aa1a0814aa0a144c1a51529532432f011c1060028383a81c3830470d9c0a10307073e14283042034b50506]) (by decide +kernel))
  have e5 : 35 = n39d5.length := by decide +kernel
  have f6 := S n39cfg (nx := n39x5) q5 e5 rfl
  have q6 : L n39T 6 n39d6 := (f6 n39d6 (Y n39h 68 128 [0x667e5577527c0fe936bca67618f1ef3de793fe44ff90f1ed2697cbe5863c55a5105deeef8a2d22793fde51fbc7eff7bfbdc7d5483e7c63a838dfc83f248f094,0x17d1d7d9ce737d9cdf65dddddf5de5df5dde5dc00000000000008e2a7c8153e4e4e4e4ddddddde5dde47f8f8f8f8fc9ff8f82c9456855b7bc716964a9247333f2,0x3333386475f475f5dde50af1d5f24666665f57a9efb30443a29652fa29a225e25e29962eef10e8994884ca4426427d5f2bc425f8c45745a8b09908425e25e21d,0x183f0acb032c0d917924724657ccd011cccaf18f10ddbb3c657e71ed442d6660c7073ffc992a5cd1e7e7e48f26d23bbee884216abf5d45a8b51616a210b516a29,0x22cc22aa3addbaced57ea49273f146a8d46766018dfc91e5919753fc9fbed8c99af095777ecb8faa83e541d25a1c029eb6aa4927957e7e20d11ffea1cf96864,0x11fbbbb7772bbfc0fdcb93938dfc1f8f1e5c859f2ccca97342cfcfc91e1285a623c7fbc6bd7ca1a43757dd5f40463c7ebaaf5f845fb33c7618f288ea0e65ad11,0xdc8f307256be3f9ce58f1f63c7dfefe3fedfdddd8f294a51ff6b7f72e0f858dfcae3f8cf656183c7cb970707cfcf8c63907534d071bf907e491e4cbbbb1f1f1f,0x321ecd61fa743a1f43e41f1f4f53db2cd07e1f20f8df1be5e5c63ca23bc32e5c1902d939355d1afd0a925caa25adf2adf3564aa5ca918669f9f95f3e4894a7ff,0x10eeef5d2e9557c50f8fce94a939313f07eba5d2a777cc2eff03ef23d5516b3d57c55164e555512aabd5a8b2edf35b555550f8fcbca4cb7c49e4fbc5c4fbd2599,0xddddedb5dddedb35ad6ddddedb6cd96b5ad9999967caadab49abf67d7e4fefefd59f67d0e41edb6df64cbf49d4ed501400149d4ed4e73980052753b4eef2ee00,0x22d842a90842d44212f9d7590a5fdd7fb25675d75d6594ff7565fda43aea67ccccff4cf33ffba99f52d76d97fd7ff7f7e2f8be69a7e7e66676db6fccfe649db6,0x333b6da885ad5dbb55b56db6d576ed4eb3aedb55dbb53333b6da8c7abf6edd97ebf6edd2964af8ba70ccb19916a2d6989678afc82bddde2ba2a90a4552154862,0x17eddbb3b6cfb0ae8b5916a29d45858776eaf99]) (by decide +kernel))
  have e6 : 40 = n39d6.length := by decide +kernel
  have f7 := S n39cfg (nx := n39x6) q6 e6 rfl
  have q7 : L n39T 7 n39d7 := (f7 n39d7 (Y n39h 68 128 [0x17a2e2e72ae57157d144651e18f15772b55cafac6ad577771bd57bdb6daeeef6d8777777b6cd6b5b7777b6db35ad68c631dedb66e186da7b61edaabedb6519db6,0x1779c2ee000eeeed1580a6814006814d029c0a702af6bbd557759a5d5775863cd1c916d5dd6294a5cd2df205a32df1c47b55ddb5a2815b531c41a29674e525525,0x1252688bcdb69fe7fdbf3df2c9c1cf5e5b4da7e7ca52976db6fce7f9c932ed2f69b6bd6ef891e8dfd07a557db4cc33b695775600028002756dba9ce73000abba7,0x1db6d9b861b69ed87b6d633b50eec753afceea7f9fee777274593859b67e37f577438a3efac35047f9cff392739d61c4197c698e97ada43f13108aa3f6cbb8fef,0x1b6256bbb6deeedea6abccbbd57977979777ac489560125aaf5a49a2b18824eda992255704912abbbdb672ae576d86318f6d8abb959797cfb6d9ddde5e5cbb6b,0x21c000070eef2ef1c477846ff7fbfdfe4a5cdcba33a461999a5b25089f897ad9fc9c9c9c9cfcfbbc97979aaf32ff9bcbfe66665e4ddeaeeaaee9daedabba2fcf,0x10de040de04c07c7c7c7c0fc6c9c9c986c107c4feeeeeeefa05ddc08238f81f791e40b5ac80b001500150060000000009b5b39ce732a0000a8000977777777977,0xd577cfa5eabcbb2799aaf3237d5b5ec5d5b6abbadb6157b9ba3dc36a1d58eeb6db53969ec8387b534636d5dd6db6daaae7da874ed4d64c9a318c7245ad189604,0xe939e9e653f07fb62528f291bc98e3c318c7bf39fe724c94dcdce1192e2e77772ae5658c876c87bd96ce2afaa08ca39e33333339c31e2aee5664af3355f6db55,0x2eef2f2e05801902e6e0d00a00000000c04dad9cc0004c4f4e73c00130eeeee0001c67764f8001ddde20cb1dc18c787a739cff3f8fb608dfcf7e73fc1ccb27b4,0x1fb7edfdb94b97773b859964e7e7e6ee5c7bbbbb194a528fed6fe724eeecb7aeef5dddd8bbb16dbbbbb76bb6b8dddddceeeeeca5295aeedb25777776f72579977,0x94a5cd6b5a30f6f08c5828000c2eeec000016006800581130000e426277777739ce6000d0e0001c5dddbbb95dc001c3bbbddd96f4b9aeeeec763f7046fdb7fbb,0x971755ab567094aca68cc199ce2cb3265ab08ca3a03323c31e643d023db596eef6bd85dd8b6ddddde6b75a1bb2377776e573bbbbbc31e6b5ad9bbbbb7bbbbbc5,0x192ce91]) (by decide +kernel))
  have e7 : 20 = n39d7.length := by decide +kernel
  have f8 := S n39cfg (nx := n39x7) q7 e7 rfl
  have q8 : L n39T 8 n39d8 := (f8 n39d8 (U 128 73 [0x2344ad3e395aa55d15a456493a84e413a24ca939c5658fa63e5451f5e80f2a3e695263e613]) (by decide +kernel))
  exact lowSearch n39B q8 (by decide +kernel)
def n40T := 0xf7370000f7370
def n40R : List Nat := [0,1,2,3,4]
def n40E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
theorem n40B : Bp n40T n40R n40E := by decide +kernel
def n40z0 : List SliceD := [(0xaaaaaaaa,5,[4,2,3,1],false),(0x11111111,4,[2,3,4],false),(0xcccccccc,5,[2,4,0,3],false),(0x5050505,4,[4,1,3],false),(0xff00ff,5,[0,1,4,2],false),(0xffff,4,[2,3,0,1],false)]
def n40Z : List SliceD := n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : GoodSlices n40R n40T n40Z :=
  (show GoodSlices n40R n40T n40z0 from zCons (mkMap (m := 0x26481) n6B n6L (by decide +kernel)) (zCons (mkMap (m := 0x64200) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x48216) n27B n27L (by decide +kernel)) (zCons (mkMap (m := 0x26040) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x60842) n25B n25L (by decide +kernel)) (zCons (mkMap (m := 0x4286) n15B n15L (by decide +kernel)) (zNil)))))))
def n40C := (BC (C 6 33554432 20 [0x20000004000006000002000002800000000000]))
def n40X := cutIndex n40Z n40C
def n40t : Tabs := (n40C.flatten.map (mkCut true n40Z),[],[],[4,5,6,8,9,12,13,14,16,17,18,19],[0,1,2,3,7,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 6 12 20 n40X := mkDagCfgOf n40B n40tp (cutIndex_flat _ _) (by decide +kernel)
def n40w : Code := (J (J (V 237) (V 262)) (J (J (V 109) (V 127)) (J (V 158) (V 189))))
def n40d6 := F Wd 246 (Y n40w 262 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 7 := by
  have f6 := S n40cfg (nx := B []) (nl := 0) (Z n40T 5) rfl rfl
  have q6 : L n40T 6 n40d6 := (f6 n40d6 (U 8 170 [0xda4b66daed31245249248b001000000600010]) (by decide +kernel))
  exact lowSearch n40B q6 (by decide +kernel)
def n41T := 0xff222000ff222
def n41R : List Nat := [0,1,2,3,4]
def n41E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,4,12),(4,0,16)]
theorem n41B : Bp n41T n41R n41E := by decide +kernel
def n41z0 : List SliceD := [(0xaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f,4,[0,4,1,3],false),(0xff00ff,4,[0,4,1,2],false),(0xa0a0a0a,3,[1,4,3],false),(0xaa00aa,3,[1,4,2],false),(0x3030303,3,[0,4,3],false),(0x330033,3,[0,4,2],false)]
def n41Z : List SliceD := n41z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : GoodSlices n41R n41T n41Z :=
  (show GoodSlices n41R n41T n41z0 from zCons (mkMap (m := 0x86431) n21B n21L (by decide +kernel)) (zCons (mkMap (m := 0x48062) n16B n16L (by decide +kernel)) (zCons (mkMap (m := 0x40862) n16B n16L (by decide +kernel)) (zCons (mkMap (m := 0x46031) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x40631) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x46002) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x40602) n0B n0L (by decide +kernel)) (zNil))))))))
def n41C := (BC (C 15 33554432 20 [0x4001ac2000d210006708003284001142000c6100062c0000040000010000004000000800308000002800000c00000]))
def n41X := cutIndex n41Z n41C
def n41t : Tabs := (n41C.flatten.map (mkCut true n41Z),[],[],[1,5,9,12,13,14,15,16,17,18,19],[0,2,3,4,6,7,8,10,11,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 15 11 21 n41X := mkDagCfgOf n41B n41tp (cutIndex_flat _ _) (by decide +kernel)
def n41w : Code := (J (J (V 237) (V 262)) (J (J (V 109) (V 127)) (J (V 158) (V 189))))
def n41d6 := F Wd 246 (Y n41w 262 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 7 := by
  have f6 := S n41cfg (nx := B []) (nl := 0) (Z n41T 5) rfl rfl
  have q6 : L n41T 6 n41d6 := (f6 n41d6 (U 16 128 [0xe5d5c4b454a49813315175411402220256054004022222021]) (by decide +kernel))
  exact lowSearch n41B q6 (by decide +kernel)
def n42T := 0x1bfaaa001bfaaa
def n42R : List Nat := [0,1,2,3,4]
def n42E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,0,16)]
theorem n42B : Bp n42T n42R n42E := by decide +kernel
def n42z0 : List SliceD := [(0x55555555,5,[3,4,2,1],false),(0x33333333,7,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f0,5,[0,3,1,4],false),(0xff00ff,5,[1,4,2,0],true),(0x11111111,4,[4,2,3],false),(0x50505050,4,[3,1,4],false),(0xc3c3c3c3,6,[0,1,3,4],false)]
def n42z1 : List SliceD := [(0xf000f0,4,[0,1,4],false)]
def n42Z : List SliceD := (n42z0 ++ n42z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : GoodSlices n42R n42T n42Z :=
  (zAppend (show GoodSlices n42R n42T n42z0 from zCons (mkMap (m := 0x42780) n27B n27L (by decide +kernel)) (zCons (mkMap (m := 0x86402) n23B n23L (by decide +kernel)) (zCons (mkMap (m := 0x86412) n20B n20L (by decide +kernel)) (zCons (mkMap (m := 0x84162) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x50728) n11B n11L (by decide +kernel)) (zCons (mkMap (m := 0x26500) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x62140) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x86442) n21B n21L (by decide +kernel)) (zNil))))))))) (show GoodSlices n42R n42T n42z1 from zCons (mkMap (m := 0x60142) n3B n3L (by decide +kernel)) (zNil)))
def n42C := (BC (C 16 67108864 19 [0x14001ac50006914001985000648000001c00000140018c50006114001058000001000000c0000020000014000004000000000000]))
def n42X := cutIndex n42Z n42C
def n42t : Tabs := (n42C.flatten.map (mkCut true n42Z),[],[],[1,3,5,7,9,11,12,13,14,15,16,17,19,20],[0,2,4,6,8,10,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 16 14 18 n42X := mkDagCfgOf n42B n42tp (cutIndex_flat _ _) (by decide +kernel)
def n42w : Code := (J (J (V 237) (V 262)) (J (J (V 109) (V 127)) (J (V 158) (V 189))))
def n42d7 := F Wd 246 (Y n42w 262 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 8 := by
  have f7 := S n42cfg (nx := B []) (nl := 0) (Z n42T 6) rfl rfl
  have q7 : L n42T 7 n42d7 := (f7 n42d7 (U 16 128 [0xf1e14d4c4b41532352152531a442908010706040520530]) (by decide +kernel))
  exact lowSearch n42B q7 (by decide +kernel)
def n43T := 0x11301f38bb88ff88
def n43R : List Nat := [0,1,2,3,4,5]
def n43E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,32,36),(3,0,8),(4,10,26),(5,4,36)]
theorem n43B : Bp n43T n43R n43E := by decide +kernel
def n43z0 : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[2,4,1,3,5],true),(0x3333333333333333,7,[2,4,5,0,3],true),(0xf0f0f0f0f0f0f0f,7,[4,5,1,0,3],false),(0xff00ff00ff00ff,7,[1,4,5,2,0],false),(0xff00ff00ff00ff00,6,[1,2,0,4,5],true),(0xffff0000ffff0000,8,[3,2,0,5,1],false),(0xf0f0f0f,4,[0,1,4,3],true),(0x9999999999999999,7,[4,2,0,5,3],true)]
def n43z1 : List SliceD := [(0x2222222222222222,6,[4,5,2,3],false),(0x5050505050505050,4,[3,5,4,1],false),(0xa0a00000a0a0,4,[1,3,5],false),(0xaa55aa55aa55aa55,7,[4,5,2,1,0],false),(0xaa00aa00aa00aa,6,[4,5,2,1],false),(0x555500005555,4,[1,2,5,3],true),(0xaaaa0000aaaa,5,[1,2,5,3],true),(0xaaaa0000aaaa0000,5,[1,3,2,5],false)]
def n43z2 : List SliceD := [(0xaaaaaaaa55555555,9,[2,1,4,0,3],false),(0x5555555500000000,4,[3,2,4,1],false),(0xaaaaaaaa00000000,5,[2,1,3,4],false),(0xc0c0c0c0c0c0c0c,4,[0,3,5,4],false),(0x303000003030,4,[3,0,5],true),(0xcc33cc33cc33cc33,7,[0,4,5,2,1],false),(0xcc00cc00cc00cc00,4,[4,0,2,5],false),(0x333300003333,5,[2,5,0,3],true)]
def n43z3 : List SliceD := [(0x3333000033330000,5,[2,5,0,3],true),(0x3333333300000000,5,[4,3,0,2],true),(0xf0000000f0,4,[5,0,1],false),(0xf000f000f000f00,4,[5,0,1,4],true),(0xf000f000f000f000,4,[1,0,4,5],true),(0xf0f00000f0f0,7,[3,0,1,5],false),(0xf0f00000f0f0000,5,[0,1,5,3],false),(0xf0f00000f0f00000,7,[3,0,5,1],false)]
def n43z4 : List SliceD := [(0xf0f0f0f0,4,[0,1,4,3],true),(0xf0f0f0f00000000,5,[3,0,1,4],false),(0xff000000ff,5,[1,2,5,0],false),(0xff000000ff0000,5,[1,5,0,2],false),(0xf0000000f000000,3,[1,0,5],false),(0xff00ff0000ff00ff,7,[2,4,0,1,3],false),(0xff00ff00000000,5,[2,0,4,1],false),(0xffff00000000ffff,8,[3,2,0,1,4],false)]
def n43z5 : List SliceD := [(0xf0f0000,3,[3,1,0],false),(0xffff00000000,7,[3,0,1,2],false),(0xffff000000000000,4,[2,3,0,1],false),(0x222200002222,4,[2,5,3],true),(0x2222000022220000,4,[3,2,5],false),(0x2222222200000000,4,[2,4,3],false),(0x505000005050,3,[3,5,1],false),(0xa0a00000a0a00000,4,[1,3,5],false)]
def n43z6 : List SliceD := [(0xaa000000aa,4,[2,5,1],true),(0xaa000000aa0000,4,[1,2,5],false),(0xaa00aa00000000,4,[2,4,1],false),(0x555500000000,3,[3,2,1],false),(0xaaaa00000000,4,[1,3,2],false),(0x3030000030300000,4,[3,0,5],true),(0x333300000000,4,[2,0,3],true),(0x3333000000000000,3,[2,3,0],false)]
def n43z7 : List SliceD := [(0xf0000000f00000,4,[5,0,1],false),(0xf0000000f0000000,3,[1,0,5],false),(0xff00000000,4,[2,0,1],false)]
def n43Z : List SliceD := (((n43z0 ++ n43z1) ++ (n43z2 ++ n43z3)) ++ ((n43z4 ++ n43z5) ++ (n43z6 ++ n43z7)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok : GoodSlices n43R n43T n43Z :=
  (zAppend (zAppend (zAppend (show GoodSlices n43R n43T n43z0 from zCons (mkMap (m := 0xb58361) n10B n10L (by decide +kernel)) (zCons (mkMap (m := 0x75a309) n14B n14L (by decide +kernel)) (zCons (mkMap (m := 0x53b079) n22B n22L (by decide +kernel)) (zCons (mkMap (m := 0x74093b) n29B n29L (by decide +kernel)) (zCons (mkMap (m := 0xb91526) n32B n32L (by decide +kernel)) (zCons (mkMap (m := 0x8125a7) n35B n35L (by decide +kernel)) (zCons (mkMap (m := 0x78053) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x92a477) n36B n36L (by decide +kernel)) (zNil))))))))) (show GoodSlices n43R n43T n43z1 from zCons (mkMap (m := 0x529701) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x462180) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x604121) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x52b78b) n37B n37L (by decide +kernel)) (zCons (mkMap (m := 0x520791) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x708520) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x708521) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x814721) n7B n7L (by decide +kernel)) (zNil)))))))))) (zAppend (show GoodSlices n43R n43T n43z2 from zCons (mkMap (m := 0x96b349) n39B n39L (by decide +kernel)) (zCons (mkMap (m := 0x162480) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x186241) n6B n6L (by decide +kernel)) (zCons (mkMap (m := 0x684012) n15B n15L (by decide +kernel)) (zCons (mkMap (m := 0x603105) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x74b9b3) n40B n40L (by decide +kernel)) (zCons (mkMap (m := 0x831614) n15B n15L (by decide +kernel)) (zCons (mkMap (m := 0x508307) n7B n7L (by decide +kernel)) (zNil))))))))) (show GoodSlices n43R n43T n43z3 from zCons (mkMap (m := 0x518307) n11B n11L (by decide +kernel)) (zCons (mkMap (m := 0x125807) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x200165) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x291075) n17B n17L (by decide +kernel)) (zCons (mkMap (m := 0x971124) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x802164) n23B n23L (by decide +kernel)) (zCons (mkMap (m := 0x619052) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0x612185) n24B n24L (by decide +kernel)) (zNil))))))))))) (zAppend (zAppend (show GoodSlices n43R n43T n43z4 from zCons (mkMap (m := 0x78153) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x182064) n20B n20L (by decide +kernel)) (zCons (mkMap (m := 0x700539) n6B n6L (by decide +kernel)) (zCons (mkMap (m := 0x410927) n27B n27L (by decide +kernel)) (zCons (mkMap (m := 0x611034) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0xb4b397) n41B n41L (by decide +kernel)) (zCons (mkMap (m := 0x160285) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0xaa2586) n42B n42L (by decide +kernel)) (zNil))))))))) (show GoodSlices n43R n43T n43z5 from zCons (mkMap (m := 0x12047) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x102864) n23B n23L (by decide +kernel)) (zCons (mkMap (m := 0x114286) n17B n17L (by decide +kernel)) (zCons (mkMap (m := 0x506301) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x612501) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x146201) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x402160) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x614121) n1B n1L (by decide +kernel)) (zNil)))))))))) (zAppend (show GoodSlices n43R n43T n43z6 from zCons (mkMap (m := 0x500361) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x610521) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x140261) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x102460) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x104621) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x613105) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x106305) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x114206) n0B n0L (by decide +kernel)) (zNil))))))))) (show GoodSlices n43R n43T n43z7 from zCons (mkMap (m := 0x210165) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x611134) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x100265) n3B n3L (by decide +kernel)) (zNil)))))))
def n43C := (IC 112 (IC 48 (IC 16 (BC (C 16 268435456 18 [0x10000003c000000400000880000000000005c000004800000a8000004400000340000038000005800000dc000004c0000024000001800000])) (IC 16 (BC (C 16 268435456 18 [0x90000008900060050008c5d000681c0000070000000100069a40000030000000c00000200000094000007400000840000008000007800000])) (BC (C 16 268435456 18 [0x50004039000442d00044490004564000002c00000140000060000007500041a50004150000006c000009800000b4000007608441a608441])))) (IC 32 (IC 16 (BC (C 16 268435456 18 [0xb0000003d000215d00020b1000443e02168cc000003900061020a069d400000b8000008900047050004339000472d000463500044d800000])) (BC (C 16 268435456 18 [0xc80000005000680608c439900064610006869000440d00080a00000080000008d000644900047390006389000446800000c400000010006b]))) (IC 16 (BC (C 16 268435456 18 [0x280000095000680500088050008a3d000686100062210006a09000680500080010006205000824900061d50004406040680a068640a06468])) (BC (C 16 268435456 18 [0xb100023ac000007500046050008e1500067c500047d000000420a9603d0006b15000644206063c50004441000609900023090006a4000000]))))) (IC 64 (IC 32 (IC 16 (BC (C 16 268435456 18 [0x160a88115000810900064150006821000690100061310006929000210206941010004105000600a06a645100044ad00020a500046b100047])) (BC (C 16 268435456 18 [0x60b0681d00068e000000990006b1d000431d0004054000008d0006302069428c00000e400000420ac858d00040e8000001500063150008e]))) (IC 16 (BC (C 16 268435456 18 [0x6500044090008c01000425100020110004249000463900062010006a99000413a044613e06821020a269e1000448d000661d000671d00064])) (BC (C 16 268435456 18 [0x1606468b5000477500064a500066e9000236900023060408f050008f5d0006bc100020a500023c0000007500023050008d090008f060408c])))) (IC 32 (IC 16 (BC (C 16 134217728 18 [0x3c162c8182aa33f04230a10006862000d1740008c48004401000685a000d4182a204305640850008162000d4140018c0800201606864])) (BC (C 16 268435456 18 [0xa6061417608f41060438f51000228d00042610006b8900062bc0000099000670608f43060438c1e0b2640608c402d000662e0a1441e0a164]))) (IC 16 (BC (C 16 268435456 18 [0x7500066950008c2d0008c750006ba5000690100060150008279000679c00000060ae8a7d0006195000800608840a608c41a608f41a608d41])) (BC (C 14 268435456 18 [0x75000637608663160a164c9000217e08f41a608b61a608369160b164b50002176089667500061a5000617608b617500069]))))))
def n43X := cutIndex n43Z n43C
def n43t : Tabs := (n43C.flatten.map (mkCut true n43Z),[],[[]],[3,7,8,9,10,11,12,13,14,15,19,23,24,25,27,28,29,31,35,36,37,40,41,42,43,44,52,53,56,60],[0,1,2,4,5,6,16,17,18,20,21,22,26,30,32,33,34,38,39,45,46,47,48,49,50,51,54,55,57,58,59,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp : TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg : Cf n43R n43T n43E n43t 238 30 34 n43X := mkDagCfgOf n43B n43tp (cutIndex_flat _ _) (by decide +kernel)
def n43w : Code := (J (J (J (J (V 262) (V 246)) (J (J (V 242) (V 250)) (J (J (J (J (J (V 95) (V 151)) (J (V 169) (V 213))) (V 221)) (J (J (J (V 217) (V 220)) (J (V 10) (V 54))) (J (J (V 75) (V 143)) (J (J (V 20) (V 27)) (J (V 79) (V 103)))))) (V 249)))) (J (J (V 109) (J (J (V 224) (J (J (J (J (V 134) (V 142)) (J (V 160) (V 171))) (V 88)) (J (J (V 42) (V 102)) (J (V 174) (V 48))))) (V 247))) (V 189))) (J (J (V 237) (J (V 158) (J (V 157) (J (V 229) (J (J (V 97) (J (V 176) (J (V 6) (V 14)))) (J (J (J (V 34) (V 58)) (J (V 70) (V 85))) (J (J (V 121) (V 136)) (J (V 156) (V 192))))))))) (J (V 245) (J (V 127) (J (J (J (V 251) (V 104)) (V 248)) (J (J (V 144) (J (J (J (V 205) (V 233)) (V 64)) (V 185))) (J (V 108) (J (V 206) (J (J (V 51) (V 69)) (J (V 74) (V 94)))))))))))
def n43h : Code := (J (J (J (J (J (V 31) (J (J (V 24) (J (J (J (V 219) (J (V 77) (V 84))) (V 78)) (J (J (V 103) (J (V 126) (V 99))) (V 82)))) (V 37))) (V 9)) (V 0)) (J (J (J (J (V 13) (J (J (V 134) (J (J (V 93) (V 158)) (J (J (V 102) (V 154)) (J (J (V 80) (V 89)) (J (V 97) (V 115)))))) (J (V 29) (V 63)))) (J (J (J (V 100) (J (J (J (J (V 124) (V 140)) (J (V 147) (V 178))) (J (J (V 180) (V 185)) (J (V 211) (V 223)))) (V 27))) (J (J (V 61) (V 62)) (V 60))) (J (V 14) (V 17)))) (J (V 35) (J (J (J (J (V 39) (V 125)) (V 70)) (J (J (J (J (J (V 230) (V 235)) (V 164)) (V 28)) (J (V 30) (J (J (J (J (V 233) (V 234)) (V 68)) (V 45)) (V 69)))) (V 44))) (J (V 66) (J (V 48) (V 49)))))) (V 2))) (J (J (J (J (J (V 34) (J (J (J (V 32) (J (V 57) (J (V 75) (V 88)))) (J (J (J (V 110) (J (V 74) (V 96))) (J (J (V 112) (V 117)) (J (V 122) (V 128)))) (J (J (J (V 144) (V 156)) (J (V 225) (V 227))) (J (J (V 237) (J (V 81) (V 107))) (J (J (V 108) (V 116)) (J (V 169) (V 179))))))) (J (V 91) (V 40)))) (J (J (V 58) (J (V 51) (J (J (V 55) (V 92)) (V 33)))) (V 16))) (V 1)) (J (J (J (J (V 72) (J (V 71) (V 20))) (V 26)) (V 3)) (J (J (V 12) (J (V 43) (V 47))) (J (V 10) (J (V 19) (J (J (J (J (V 173) (J (J (V 187) (V 232)) (V 87))) (J (V 127) (V 131))) (J (J (J (V 98) (V 143)) (J (V 152) (V 172))) (J (J (V 224) (J (J (V 236) (V 59)) (V 50))) (V 86)))) (V 8))))))) (J (J (J (J (V 15) (V 6)) (J (J (J (V 65) (J (V 23) (V 95))) (V 46)) (V 5))) (J (V 36) (V 4))) (J (J (J (J (J (V 21) (V 22)) (J (V 25) (J (V 53) (J (J (V 151) (V 168)) (V 130))))) (J (J (J (V 38) (J (J (V 76) (V 226)) (J (J (V 42) (V 109)) (J (V 118) (V 141))))) (J (J (J (J (V 159) (V 161)) (J (V 163) (V 186))) (J (J (V 220) (J (V 56) (V 104))) (J (J (V 136) (V 137)) (J (V 145) (V 149))))) (J (J (J (J (V 160) (V 167)) (J (V 188) (V 189))) (J (J (J (V 83) (V 90)) (J (V 101) (V 106))) (J (J (V 114) (V 123)) (J (V 129) (V 132))))) (J (J (J (J (V 138) (V 139)) (J (V 142) (V 150))) (J (J (V 153) (V 155)) (J (V 170) (V 174)))) (J (J (J (V 176) (V 177)) (J (V 184) (V 190))) (J (J (V 191) (V 192)) (J (V 193) (V 198)))))))) (V 11))) (V 238)) (J (J (J (V 79) (J (J (J (J (J (J (J (V 199) (V 200)) (J (V 201) (V 202))) (J (J (V 203) (V 206)) (J (V 207) (V 208)))) (J (J (J (V 213) (V 214)) (J (V 218) (V 231))) (J (J (J (V 94) (V 111)) (J (V 113) (V 119))) (J (J (V 120) (V 121)) (J (V 135) (V 148)))))) (J (J (J (J (J (V 162) (V 165)) (J (V 166) (V 171))) (J (J (V 175) (V 181)) (J (V 182) (V 183)))) (J (J (J (V 194) (V 195)) (J (V 196) (V 197))) (J (J (V 204) (V 205)) (J (V 209) (V 210))))) (J (J (J (J (V 212) (V 215)) (J (V 216) (V 217))) (J (J (V 221) (V 222)) (J (V 228) (V 229)))) (V 64)))) (V 133)) (V 52))) (J (J (V 54) (J (J (V 105) (V 41)) (J (J (V 73) (V 85)) (J (V 146) (V 157))))) (J (V 67) (V 18)))) (V 7))))))
def n43d3 := F Wd 246 ((U 256 64 [0xe5e1f8e5db7f6df6f1f9f0e57f68]).take 14)
def n43x3 := (B n43d3)
def n43d4 := F Wd 246 (Y n43w 262 256 [0xf0866b943b2c727f1d814eb075afa23aefe7c11d79f6a86479e9c104cfeaa7d823ae4ac87658e5a23af3c04208ebcf000])
def n43x4 := (B n43d4)
def n43d5 := F Wd 246 (Y n43w 262 256 [0x30c99c9582196bcf4e0864ce492104ce4ff4c98af39afeaa7d82d79f6a1f6099c9f9d905da1335c95919aefe7eb35e7dab59ae4ac6f60bad79e02105d6bcf000,0xb9413232f397bc3b2a6be88e95c24bfb92ccd727f0c8edec997afa6475cb45da1335dfcf8397ad7d17684cd79f6a864cea73d826df77e0c823b9dfe991d73daa,0x591d3fa23b32f6ecb2f64cbd])
def n43x5 := (B n43d5)
def n43d6_0 := F Wd 246 (Y n43w 262 256 [0x39ae4ac8999ae5a2b35c9fe9e53f7bcd7bde6b95ef2bbf9fa795e7dab4f2bcf7b34f35cd9a795c958dec3caff6028437f6b902043cd3f7bca7ed85a794fcf020,0x1839ae4fc9c20cc6b96996bcf1f619cb7b39a7f4660f37c19bc39b0a0e5a250f3fee6f0e6854efeec864dc64dbee5a39ae4fcec864778c9b7dcbbd823c943ccc,0x1250cccd736433978ce6b92484326692fb04cd77f7fc325191dce5a39ae4ff4ce5e339a5553ec323ae5ac86477397aa19ca7c8b8219a32563f7b2ffc671f79e6a,0x9d43b7daefc190c8ee72d10797735dfe997578cbb464cd73daa8672f19cd725608646b96fb0666579ef643])
def n43d6_1 := F Wd 246 (Y n43w 262 256 [0x2cbff1928666e3397ad7d32ed19079999ae5a23c959aefe7c32feaff6411e4acd72d11e4acd79f6a86735d8c219cea5bd9cea6be991de326df723d864dbee40c,0x9cdb63e991dcef805073ab87231afa23bb84dbfc2e95432f8f2159ae4fe19cd76b08647739350432ffc666518b32dece69fd3394fdb34f29f8ab4ce5eadecbbc,0x6f64dbf6617b26af0bd933aaf64d5817b26465ec9a982f64c955ece5ef19d952de5d99c647fe17f17f878828499472ca3d30a117f719cbde33b2a6def36502f,0x9cd3f6cd3394fdfba6474abd925fd7b26b70])
def n43d6_2 := F Wd 246 (Y n43w 262 256 [0x2cbab7b2ef19336f672cc01f2])
def n43d6 := (n43d6_0 ++ (n43d6_1 ++ n43d6_2))
def n43x6 := (I 64 (B n43d6_0) (I 64 (B n43d6_1) (B n43d6_2)))
def n43d7_0 := F Wd 246 (Y n43w 262 256 [0x18647b250f6666572564339ae5a67391a824219cd7208087332f1959ae5a6565727fa795ef795ca7e9e573637b0f7832b9028437f5720408794fdef29f72020,0x578ce6bbffa672f19cd7f55d90ce57219086735c860219cae4b602e10cea33b7dae47643395c96434ce577f542410c99ae41e10cbb464d4676fb78ce5bf5cbbd,0xe5e339ae44e10ce5e339ae44a10c94d721f619cbc6735c880219cbc673618fa64a1ecffb978c943d9ff7378ce5a339a153968e6bde735c9fe99cbc6735cf74ce,0x2ce3f7b2ffc65ff719c7dcb4cd192b3dec8f64ace53f4ce73daad32e5bee99a3256736699c4be9aa19])
def n43d7_1 := F Wd 246 (Y n43w 262 256 [0x1572640afc33978c8f65dcd729f619cae46e10cbabc65da3266b96b219ca7cb4ce579fa672b93101ff0ce1865e320f65dcd72f543394fdece5722d086729f22c0,0x30ccca31665bd9a3256e3395b7b395fd73643266b93ff0ce579e9010cee3395a4bec3266b968ea1cad77f7fc3394fde6665e1cb060e5a672bb48699caf3f4ce,0x47b2ee6b968ea1cad77fa672bb20699caec41a67519cad73daa8668cab5cb7d8672b92a0432565725308672bd528843395c9402191ec9595cb4c8f64acaf3dec,0x59dbebc67519dbed720643395e7fff0ce579eb810ce577fa672b9ead843395c968219cae7ab210cba3d9c30cbc64])
def n43d7_2 := F Wd 246 (Y n43w 262 256 [0x91ec95a8ce56f19cafeb96991ec9595dfcf8668cef0657fb2191ec9595cb4c8f64acaf3ed50ce572650865da33b7d78cbb464d4676fb78ce5bf5c8f619cae40c,0x12b50edfa12b2b78ce5820727f0ce5e323d97735c9a8219cafa672b9348433464aca7f4cbff19a33328c5996f668c95b8ce56dece57f6f6729f7d33307b1665e3,0x33417b266c32f672c905ece5910bd9cd3f7b3978ce53f6cbde53f155ece58c0bd9cd870bd9cbc67342abd9cb020fa65dcd77c0d3266b9fa50ce3065e10797479,0xb3a9838ce4ab8cbfd0cccadbd97f5])
def n43d7_3 := F Wd 246 (Y n43w 262 256 [0xd78719ceae33ab038ce46719d4c1c67254b7b2e95c65ff8ccbf4642a84792a6519319465fe8ce10519ff7719d6e1c676fd98719d5e1c673ab8ceac0e33918d72,0x13fa6729fb669e53f156992b2c68699ca7e2834c8eebd936fdecbf8bfc6ff981c678828ceb8519d60a339e14645fa338a1b8ceb70e33ad438cea33ad82d038ce,0x167719cad])
def n43d7 := ((n43d7_0 ++ n43d7_1) ++ (n43d7_2 ++ n43d7_3))
def n43x7 := (I 128 (I 64 (B n43d7_0) (B n43d7_1)) (I 64 (B n43d7_2) (B n43d7_3)))
def n43d8_0 := F Wd 246 (Y n43w 262 256 [0x3a672b957f4ce572f5090433a8ce56b9699ce46a0f0867519cad72d3395cabfa672b91ffa67391abbd8672b906843395cb4ce572af86043395c824219595c9bd,0xb95ffa67396b34ce72f51aa19cd721f619cd721e08672f19cd72bb219caeec05a672b97ffa672b955699cae47fe99cae5ea1708672bbf01699cae4ff4ce572aa,0xab93fd3395c8f74ce572afe99cae5ac3fe19cae55f320867519cad72f543395c8bc219cae45610c9546719b8ce863dece73f4b4ce723dd339caab4ce727ff4ce,0x15f619d4672b5cb4ce577f7fc3395c910219cae48210c95978ce599072d3395c8f74ce572ffebf0cea3395ae5a672b957f590ce572af9a843256a33af015cb4ce,0xb3a8ce56b93ff0ce52])
def n43d8_1 := F Wd 246 (Y n43w 262 256 [0x2e47b0c9595cb4ce5727fffc3395c9fae843395c96c219cae4b210cea3395ae5a672bbfd3395cf6aa19cae4ae10cab96fb0ce5725308672b9288433464acae6c,0xb396102f672c185ece58207d3396641df834cea3395ae7ee99d780aeec050c95978750e56b93f8668c9595f4c8f64acae53e19cae4c810ce572620867519cad,0xe48519c80a338c14670c3719dbfc675b02dec9465da325519c66e33b7f8ceb10e3250f671995b7b25657f6f67519cad865ece5960bd9ca7ef672c685ece5bf6f,0x2c954677c28cef05191ec95328ca16519d80a33a814674028cbfd19])
def n43d8_2 := F Wd 246 (Y n43w 262 256 [0xb394fe997fe32ee572])
def n43d8 := (n43d8_0 ++ (n43d8_1 ++ n43d8_2))
def n43x8 := (I 64 (B n43d8_0) (I 64 (B n43d8_1) (B n43d8_2)))
def n43d9 := F Wd 246 (Y n43w 262 256 [0xe5723d8672b97ff0ce572aa8672b93ff0ce5724708672b95ff0ce572afc3395cb590ce5723fe19cae5ea867391aa19cae42e10ce5721208672b907843395cbbd,0x164aa338cdc675e02decee3395b7b396642f672c31f4ce577e0d3395cfdd3395dd80a19cae4fe19])
def n43x9 := (B n43d9)
def n43d10 := F Wd 246 (Y n43w 262 256 [0x2ce572])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L : Lo n43R n43T 11 := by
  have f3 := S n43cfg (nx := B []) (nl := 0) (Z n43T 2) rfl rfl
  have q3 : L n43T 3 n43d3 := (f3 n43d3 (U 2 512 []) (by decide +kernel))
  have e3 : 4 = n43d3.length := by decide +kernel
  have f4 := S n43cfg (nx := n43x3) q3 e3 rfl
  have q4 : L n43T 4 n43d4 := (f4 n43d4 (U 256 64 [0xf1efeef1f0eeef]) (by decide +kernel))
  have e4 : 12 = n43d4.length := by decide +kernel
  have f5 := S n43cfg (nx := n43x4) q4 e4 rfl
  have q5 : L n43T 5 n43d5 := (f5 n43d5 (U 256 64 [0x976402021f00f1001f1f1f24f0f8000303f8f564003131f81f1f021f0224eef4f3246402852402eff5640002f5f5f4f485f202f3f2f224f2f1f1f92eeff6eef7,0x434602020202]) (by decide +kernel))
  have e5 : 37 = n43d5.length := by decide +kernel
  have f6 := S n43cfg (nx := n43x5) q5 e5 rfl
  have q6 : L n43T 6 n43d6 := (A (f6 n43d6_0 (Y n43h 238 512 [0x1d212fd0abcf2be7d6439e37cfbb643a5cc2c2006cf0bfee6925b3eec4f2d72aeabae92d75adf4005816b75fb6da2484bd4fea7db69a9adb11c925aa5bd528e3,0x8002424002d72016b9b4d2fe9e771ef4bd3fa9999c9c8f0bfd0325254c7a06db3c2e1400d985e5712ee9c2fd2496a96f54a3d2ed842f1be92c4b001b085e57,0x3b417ea9cc4907c8b00093ed893bdaea93f65ed2e7fa39999d3f5f533b6dfdb4cfffbfbf264993302fd44865e7a017ea205faa800006da27bd6f2017b4d9eb7,0x6b5ac3af7a1ad6b942ab421ad2f51f5f37cf8bc852d17b2f699f377bde69edf177bdd6df3471c4a49ad525b612db6d29245f33b53f94922fda96596667f34f2f,0xd6b55d0d6b5fdca0febbdef5cfdbe7ede017d2fcbfeb5ae0448d6b5d29a9a90029f81b2f66161cc2006db6c0832fabfeb5ae0448cd4d574ab5ad31212a8956b5,0x1fa3a2fa99067a159997fde9be2efebbf6efcbae697f5f4744febd6b5ad6b5ca15]) (by decide +kernel)) (A (f6 n43d6_1 (Y n43h 238 512 [0xc9302fd0323e3ea0377b5e05799981dc29e667ea6667a33332f1bfd023c1fafa99db699fffff805dbe68e3892d624fdbc9353514f3535a257d34b5beafab9ff7,0x181df41aeefbc16fb47d3cd06b8860977e9efa7fd8b90fbe99047e98bdf504b8f82dfea666419999986deb3333332f2bfd0334f6b71cff73332492053cfd4924,0x18e521dff0012eda117065ecb775e0577ddd67d3efafafad6b995ad6b995ffff0029f81b6845d7b03610c06efd3af41ef7d3efafada76d97320ac7e9e8ed2e0f7,0x11f02fd42af4e620584de42af0bbb0c12e259427d7d4ced32b935b8e7fb8e7f1cee773a38cbf471e8e38f47f5f533b6dfdb4cffffdbf8897ec4768e38e3d1c71e,0x57b2de9743335ad6b10f55875eb7a11212ad66b5ad38a71f424242523e6f0ab8942ee242424feb89094871ce3fd693d6f0abe96949a4ffbd6ba5a55ac85de0b7,0x192446eb933cef00002e9fb67a06da2175edbd27c26e0053d6b5ad6bd26161fa924924932643ef0dbfe7e197c686c254d876d2db30b0edb661924fa9249249336,0xe6f9a908e8bd8e3890012016bc006d3574a49d2446e08b923d2f0005ad6baac0b5ac005d6ba4002d75adf56bfafaffd6b5ae56b5cced6d7d492492602024868c,0x30abed5ac846b17b4d5d25b7cd48466a2f638e255ac846ab5d6b356b5d2ad74a017da9b0c74c308b0c5cd696cc2c2c2c35acc2b08d56b9ab5875eac35ab0896,0x1db6db6fafa9dffed6d6db4ce9002688de6da217068bc0cbd984f85df6845f41ae2580098d19b67a06cbc0db84f]) (by decide +kernel)) (f6 n43d6_2 (Y n43h 238 512 [0xab69adedb6d921decdedeadb44af359bf6db6ca1f9d3e74fb6cdf34ebf11db44af35b6db638e25ea7f53edb69]) (by decide +kernel))))
  have e6 : 132 = n43d6.length := by decide +kernel
  have f7 := S n43cfg (nx := n43x6) q6 e6 rfl
  have q7 : L n43T 7 n43d7 := (A (A (f7 n43d7_0 (Y n43h 238 512 [0x352a96ea5b373aa968e9ea5b3bae26455222a91bbdd4b5488b1a69b52a954aa5e4fb7ee0bb7b7b6da24b716dededb6d52deaec9f771474faa5b6e2cf1a6ed52,0xef6bdd775e1def877bdcbb5d4ab5e20ea5bd861ae595752aeea5bad41503ae8172cabaef60a902a40d9bb37c9dd6892785f1bb7b449677df6f6f6daa51255213,0x397b7b609fb04fdbdbdb664c993265bdb2d2cb996cc99019001bd834b2e65b019019037ee0bbdb7e4fb6db05db6d9665b3caf84c4f678ddd7619a32ae578dd6b,0x41d1027d0669df17e210f13defc59f6a5bdd4b3ee965c26c86a5b5499085fdfd0acaa5be1d86cb4b2ead4b11613aedc40e203bfbc5fbb213f6427c09f2e95e97,0x560d9f7764f7b89f74fb0522df0e8f79f779f734f2e95f37cbdbd990e643b7b7b6cf5b88442f6bf167dd87bcfba59709b21cfabe6429f40210037b06965cc876,0x41ffdfafebfd7fbfffedbdeff76142e7e5c2e974bb6dfb828579dd9050a142fe85fdc27fdd9f970bb2e5db6db6db2f09df777a5f30ecf9be7c5f496258007ac0,0x832e8153a4ddbb9fb791e82e7f5f533b6d33fffff5cbcffe3ff8f40fff1fdffd7f9fd37c43ffccccfe64fe605f3268fecccb20cf46664ccfafa995ae657f9ffc,0x645ae6ca58014f5816b5c06eb5ae01712120016c2b5c5fec02ff56b5c5ae5765cd2e01712fefae64f7c997fdff3249fcce399651ccc4ee64ccace991e778dfd7,0x62d72b32feba7fda0776f8eb3131d43a2d1d66000aac0b5ac005ecb5d6ba55d28bfd805feaf6c62d762bad72abd25b0ac00956b5c06e05ad63c7ae9ad7242d6b,0x1fa99da417dfcffe6fccefeffff3fb7ff9248e7ecdcdc924d26673ebea676999ffc23ffdfb7fd7fdfdfffe7d7cc5400255ad704b816b5eda27c0af3ff805feaf6,0x3bf33ffaff1f0d3fe7f1ffe205f4192664db7b8a71a78d3ad74e9c374f893e29c5f41569e444ffe4da1ba75ae9d37d0be856b9fc82fb32666999d33325d99fa,0x19899f51afa9fa9898989311322627ea66622667ea7ea5523e69cf424199244ce1267f244c999330cbe999dccccb53271667ebea648d442fb51491f9ffcffe177,0x16ffff18e69d599fc22f89182de6f82d93ebfffd050bf51afa91a0b07c8d4fa0a17e878307b83018d4fa9f52244892248913ea7ea47cc1af3111d00660b7e84c8,0x1901d33a9e7a2da9d38db4cad3cdb617d901dffc64f53cf45b631c483ac179d26ef3bb18e264d995fe157c48c1ef1f072a5ab5ffbea5eddf84df12306bc7fe3e5,0x72b6d26ca1fb436f8789602f2f2f6da5c6c3f6d4e7ff2365fbb671edbc6c4d33a49da574d3a71b6c3f688d4e47f7f09b63fbb3d11d979bf69fda577e349b617d,0x3bf0b5ac15ac15ad70ba73ff91b2fd5af38d7276b88b995c5ed599ae40085ad6b582b58310b5ae174e47d7fc22d78fead6f405cfad6b5af6aca6bf801343af36,0x97b1eb9f59ada29db828be4be58f2a99999ace7cd09fb2f69ffc8d97eed9c7a6f2e2699d26da73d200509fb6cbd9d27c3ef23fbf84db1fdd9e81a2f2f69b6fd3,0x6596d27ca693e55196259625065813e9f2cb93a7cb4f965965013e5965fe9fa32832ed6d6d6d2cb2ca47ff2f57fec72fad4bff3f92f92f9b45368a6bffd4beb5,0x6a5f563e7d67ad75a9db828be4be6b39f33332c7954d3d469ea32c4b12d3e5a7c44428d3e9ea2027cb2ff4f0a30a2a34fa7a8c4b2a8c28c28c64e29f2d3e5965,0x12f9fd95199cf9666b32a54cccfe6666664ccd39783328328f1ea3b52ed2bf31332942666598999e8ccfe48ffe5f5ffea5f5a97fe7f25f25f359eb52affd8e5f5,0xc887a3d12f92f996659d49f3343333332ffe219734f4f965e897cb4f96596524f2cb2a5089410651f12bed2ccb3f9fc97c97cedf493cccb32ea74a1320ccc9fc,0x1dada4a15951e8c42f2ea74a1b53b494276ef9df1d4ba923ff97cbff927969f297853ffe940be9f4f2f24f2ca943f3f92f92f9dbe927988de59753a50989de217,0x1347f659702f965ffd6cb594be658f2cb5cf965acaa332f4659dbecbb532cb3b5b4b5cb2592ccb33ff85e68fef93fee05ee94659615ffa8bdd7baf2f63a94c799,0x153a517c97cb1e552ea5d4cccc91ffcbe5ffd6ca68d65c0bebffd4beb52fcf965afe7f25f25f3b7dda9962379daaced6d4edc1697c97ccb32cd673e666667ff25,0x123ff97abff6397b1d8e5eaffd45fe4eebdd7ba2fda5298ff9fc97c97ced6d4ed6d4ba9f6a76a2779]) (by decide +kernel)) (f7 n43d7_1 (Y n43h 238 512 [0x3b6dadecac6c7b1154b47bdbda677ff929d91d21d3249b499c7232fd937372493f31664ac8eb6353ed3a77c4fded6ebfff8d8f622a968f7b7b699c94ec8e90e9,0x1db9d3b927ed8b4d0fffba31ec9f41a3dededa6674d0cc627313309a64f7cd2d22a1c4768adf696da5a5b661da6fd9a5bf74d65e9b4daba2b7db74bebfecadfdf,0xe6f9aad5d7e6fdb45af3597b6d8e3894d694dfb26b7eeaec66d63bed3612cc39d6c6a7da74e789fbdad97fff1b1ec4552d1ef6f6c6eda66676474874cd0ec0c0,0x3a2f79ffc23bf7562f4da6dfd4ff1abaf6acd93dbd3ff91efd8f737a4ccda76735dab69adeda6b5b937a4d87e6f6fad55b68b5e6b37ed943fad75a92a4b49b0f,0xc927e4c0a7814fbfbfb11db149fb62d2d68f023deded33bff9c14f33df66562d0ecb43bda3179ffc8f7ec7b9bd2666d3b395a15a15a1db46ef47dcbdb51f6337,0x22d3d6bd01fd0af42b11119e7158ac5e8666215bfbfb6dadecc5a3d528f7b7b4ce8db7ff3929d91d21d3349267249b9269349b92499c9a2d924d2491c04dcdc,0xcad6c977a2acad76a75ad37aa758e5eb4c4878f12ad6b5e8742a3fa15e857a15a75ad38888a7111588ad6b5ac562b115a8de2bd08ac4453ad69fd10ffa212fa2,0x2a6f99763c2bc35346336ba7ae9cdffe66d17ed17cba792e9e76d76d76d76d6b5ae15a62425512ad6b58e5eac35ab089661d5d53cafef7fed657f7f6b34b5d71,0xe992252ffca4455ffb791ad48e7e0a7a2358edea45bd4a6ffabff07e47e47f68bf68bf68bf68bf5ffea46b522df5db5db5db5fd6d17cbcbf054fff246b522dea,0x1db4ba5975361341d53a7353535a5a5a4c2c2b615b0c53b0b0e96a9e30fef7feb0c61fdfd619a61c630b0d96f14ec32bb556b9da6666666667f3a74c73a74cce9,0x801a236905c1d9e9706c5783017972edb6db6db65e04110e057b5b6800c9c6d181819797a5d9836640d97b7b6db6db688d4e36ce34bb6e5d2e974b97b7b6db6,0x768d3e8d3e06cf6f6f6db3cf3cf30033cf7bcf4b2ecf6cc14e9829d35c2e16058232705783486e0cbcbda34606a7979f43b6d114e229d30029c2d74f538d1b53,0x1998c1f8ffbfab5f99dfdf96bfffc8aef5b91047ff7d1f6cc00cf7bdc6e01d20b83a5d2edb4680410730730660cf6827ed04fde60cf60c9cba52bf4b9ece5cbdb,0x24747ff3f25fab5fffff1f99fe7bfffc92641ff9239f9f9f9249f9f98b327e4924c9bd3fe48e7e7e7e4927e7e62cc9f93f029107e3ff3f37fff9fcfffbd3ffff,0xd6a454dea6fab7edaffad75af9797e0a9ffe48d6a4665d8f0af0d4d18fffdb5db5db5db599eb5feb5f9ad4cd6a54dea6f51aa364992473f3f3f2493f3f267e05,0x193dfff8ffffbfffafff98de3fff887ff98d90ab528bcccaf8894bff2911cfc14f446b23bd48d7ffa91ad48edaedafd5ff83f23f23feb5feb5faffad7d5ffb791,0x31313325f3f5274523cbc5a79ff4266b3333333333333332ba1989999ffe73999d33f99dcc9df66607333ffce7333a6498e643dcccc4ccc599fafa992326b927,0x62f7aca6f1f93de497fafea5fd56bf4f5f55955ebf43ce8a5371ff55afd742bd0af42bd0afd4fd4c4c4c4c4c566227ea7ea7a1d09e87427a1d09a95fa131159,0x667f18bd739945e4b79dcab7c8673993df141d6b5c0891e432bbd6b5ad6b2abd74ab5d2935ebb30cfdfd95fdfdac8ef3555d7aebad7195ad9afc86b2b5da577,0x658b73332c5a6725a666648d492250c926924d6648933f93d7cc933a667739cc90e667ff92c9f33a4fe4731cbaeccee664ccacd3333f92266725a667739cc9c5,0x3f07fa7ff08fff7edff5fe7f6cacdfffe5d7965ffa9cfe66666667f3f9e8c7329f639935eb99dccccb1699d333321ccccfe66666667f3f9e8c7329f639935eb9,0xfe767f5f5324790fe65b7fc91f83f]) (by decide +kernel))) (A (f7 n43d7_2 (Y n43h 238 512 [0xad86a21212935e7efec9afdfd9a6161c64d4d59ef514d48edeb35adf7d3555ae5f78fc7affdfdbaa2993df33ed979ffe63906666749fc8e63936773266566999,0x640d522b5c6f95bdff398fde74edcdedea75e3cd4c2f355137b7a87d35ae9d443c7c9ef2453aa456b85f296b6f9a75ee88919a9a985e6aa2a8a5f738e24c2b,0x7f333f99997d999fcc731c82ad4cb16e6666658a5a99c9699997b5e39a5c11e083b62d3f9dd24f993f91cc739cdcc998ed6674ccca953534de1e7bde63e517,0x66717dccccce4a5f6725a77fe218de57cfbb0863dbfed8874e9d843b6de78107627a49bde4925f6648e4722477724925643749302c736b8323e36b7b5a666b7,0x6677333332c52d4ce9999fcccd66666662665ef78e737067483b62d9ed6231fe3dffead46ad6e310cfe443a74c73a76ffe5f63cfba3dbdbd33bf3f98e639055a,0x32bffab7fffffe7777c5c888673707f8158fca9b5e9ed2f6b4c7c4261ccdad6f83fd28f23433173e8b24d86f3269f4cb247dcb92c9966999d5ff3f98e639055a,0xc71e71c6eee38f472c79c719ba38e38febea648cf2e3e7b7f887f3f9d5ff247e0fdad127ffd7ffef83f1a10d3fffbff91f9fcdef248fff7f4fffdabffe7eaf7,0x1dbd33b7fec51e7dd1edede99d328fbd2d23e479d33bba3ca3c823c7c549478512a38cbc8c71918c8c71c71c62855a8e3dc71e8e58e2d4b51c7a38c8c64638e3,0x20c0cbcbd33d18f64fa0d19af5ec1ef6fff6db6da66d697bfd1fe9a1de46874bb6e5fff47a58e76f6d97b69d934ebd2e99648fba217dbfff69e34fa0dba31edb,0xaf069f6dbe21ffe6b7f91f83f6b449ff41baffbf3ebfc686527fe8d7df003087fbf3fb88767cdc1b084180bcb976db6db6db2f0866978c082b1f800e8f467ff9,0xcb1af6f623a5a8c1a3dbdbdb6231918e38e38c50ab5187b8f472c716a5a8e8f7d183a3fff448afff24eb02c1d1e8f44420d40b83436ebd42baf6ffc34f8188e,0x33f98e6394756a58b7333328f2d4e4b4ed18011ef7bfed5a10e9fdc43a74edb7f4b418722b8851e41e410c7d22e08c11ec8ed5a8fa200f71f465d288747d1dd1,0x31c46f3f9a0dd72b98e772bdfff2d460dc7bdef7b995fe7f31cc728e8e8f33328f2d4d26fb9047f8f7ffab518371f467f221d3a639d3b7ff2d460d1edede99df,0x1fd16f1bbaf9f7512f1edede99df9fcc731ca3ab5349bee666651d1d1f7ff48bc6fabe7dda8f78f1afdedc4afa74edb6db791f23a3ef23823fc7bffc38c306c3,0x67ff23068f6f6e4cc93f91cc721cee64cc913e74cfe4fe4731c873b9933244f9d327f2398e739dcc99959d32118ff1efff56a356b71c4ef3f9a35f4e98e74edf,0xcb1afcce62693f9d8f993f91cc739cdcc99959d333f5f53246a299fafe3c7fe7ff08fff7f4e2ff3ea95feffff4abfd6ba71523fc9ffc8c1b8c432410c993264c,0x3d02914a0189137bcdaf36b6a5076b694afa0a17e9502bd36ea8d6953efa51ae874249d09d08069cd396de59798d03d0e8148a5122600ad5a14be64c891f125,0x23e9d7a734e478f8d0f1f29bb7b7c48924a3d4afa249e15f770a57fd09f4b4ba1d013d32f0fbca6de0fa75d4a57415d08069cd39d5e7379dada83dc11fd0dada,0xd3ef1a8c2142b0b089308948d46a34c3239761d261955f487a70b028f4f3284ca121a32352650994277f7e50fa0a17ea48d09542e251a5295152337e8536fd0,0x1939ca9dd6b5ecbad6b854a5353596bd5acfdfd95fdfdaed8cad6d37a92ac5aeba55d261afe46a26e09050a245795e144a352a178d4d20a17484b4a997d28d4d2,0xed943e9ff7c4b03a7ff2365fbb671edbdb93337a66b34cc826d383b691fdfc26d8feecf44765e6f9b4076dff820d66ffff593e4911648e7ec766e4924d3fa77c,0x3b11de3edededb1bbc6b2c6e23bc7dbdbdb68e38cdd1a43bd9c7ba3a30e9f2431ed1c92473f61b37249269fd24e700056da47f7f09b63fbb3d0345e5cda6065e,0x3b3d11d97a26d37fead3588e566fdb6ffd40ed6d6dabfc21df1a1db5fdbf372552f2491cfd9137249249a4f9b34939c97d97dd305f1ffb4ff314befb4e9d3ba,0xcd4da696db66161db576cc2eb4ffe46cbf76ce3db7b72666f4ccceacc1e9d3a55a7ff2365fbb671edbdb9333ffde99d59b174e9d2dedeadb6d23fbf54bcdb1fd,0x4111622cc249245c5c924c5924c5dc926d2699115162d72ae77b997ff5c6b96399def7bdcbb5ad6b996554eaa7a6c2686a7b094effddb54f36c7f76aadd8765e,0x827ff00bfd5ad7a2d5ad762b816b5ad7b4ae5d56b415fe9fc15800b5ad782d9ffe40b02d6b5ae65d8d6be102e35ef6bffd75dabdd76b995ad7fdafae5219dada,0x5bdbe7ff08efdd58bcadb58ef359bf6db69b287efd3f8fc0]) (by decide +kernel)) (f7 n43d7_3 (Y n43h 238 512 [0x247f16df0ebc761b2dd8629dbdbe9d3503ababa5a511114feb94e9d3a784c3f1f8847f7f48b7ad6df183d56c97abd1090956b3fab5ac4546f1103e9ff4a74f6,0xc5c29d78f3567bcd544dedfffeaeaa87cfd3fffe52294ffe11fdfd22deb5b7adc1eab66bd790fff2bab5aad5b52bad04198de7e9ffffda9d3c23afc7e211fdfd,0x15ade80bffe55ad6b8b8b5e5ea8f58f1eba7178afebfafe52294ffe11fdfd23a2dbd583d56d37ad4937b7d6bb45ead6aa069fe9ff65da2ededf3ff847f7f48d3,0x107ff2ad6b5c5c5ad6bcbd5dab5d5682ba7f58857fb5a5ed7d6bfed6d00123fbeea6d8feecf40c05e5cbb6d34db4db65a0c6a7fd33befe92c0091f5fdd45af1fd,0x703b4fefa7777f5e6d70563f0013bff56bd53c5af1fd5aeb3702d6ba7ac0b5c5c5af2f57496bd261610016c2b5ad840091f5feb178b5e3fab5bd016bffd6ac0b,0x5704e095bb826123d921d75cafdd73033494692d32f3494da02003d47fddfb7066f78a5ad52157063496cd259f9706c27060023280bcbdb4d36db6d97a417,0x20db6dc27d36f1a9ff52efbe004effddab779b63fbb56ae0c05e5d3f036c74b55f69b5aeebd81b6cbdb09e99790df30ed40be9e5f49625a98580a7160582064f,0x2b56f1b816f40cfc16bd0175eb816b5ad75ffea440023b56baaebb57f5bff83f23f07ed6b6beba0dfebfed7f6abfdadaf80123fbef66d8feecf40d972edad57,0x3a7ff235fec6bde8b56b02d6b9930b9b4ae5d56b415ce7382c0002e6afde6da6dabd2edad77065ed34d97b6613e9d7da5ed42be9edc7e014bff29115adffebb7,0xb0b0b7b7d399311140eaeabad288ce7729d39ffc8ff7f63377b3622b5c04ab3262249d5ad62207e73a53a7b4ffe47bf63acde56d34dfb4c98d36d3650fd39cba,0x1fe9273937e4fe47fbfb1e7379a953534dedff9930a9abab332739ffe4fe47fbfb19bbd9ab76d6bf9931b64aead6ab656c8332bc9ce7ffda7ff23fdfd8e66cd88,0x772ba49ce491cfd9373fb92445924649f2574ef927393ff91feee3d37b56dad77bdcc98dcda6f6f7bce7732491c964cdc9249249fd24cb248e7ec366e4924934,0xc92b97924927e7ff2649fc9248e7ec927f72492493a49ce491cfd924dc9f766e492492ba49ce491cfd9373fb924924ae927392473f6493727dd9b92562f24924,0x7750c34865219dadad91d8608c11f0ba0c255caf4b5ef6b8dd5bb2c7b23b777bdee306e3dcbb5918c8c61a431ec38e38e38d71cb1a4290c690ee39239f93f3ff,0x73d143412f03bdaafad17143570a1505ad5c0b55d5d5c71da42856b4fbf64fd2ad74b4a017d297df4b6975ebb577ffec30f7b8c008fff5abaedd6ae572bdef75,0xc6ef1abaed575d4ef16bcd2ed775cd0952738e71ea178d68480012125ae9579a80dd6b985e684a2b71295dea6fb5a82d5450ad45005aad4168d1d5cf4507ad5,0x521ceb6deda67452fffe8f54a3376f6d32aa7553eda521906d09c7042d527345734b7b49de9605bd05275cd2e93cd42d2c0b85a0638ae939c738f49e1680085a,0x1745f8bfc7c5fb7b11de3edededb118c8c669b19bb8cdd19a5f1911a6918c8c690a431a43b8f465f1874e90c7a8978e38e38f606f6ce27e934376db7b4e9d89fb,0xe5699363d88aa5a334ddae37dedffedb6db6db4ced6d6fed7f432fa51f2433b6f6ad6dbab6fff3befe3ed1d4aa51ed6f66e99dffed6d274f45ba43290cec8ecd,0x245bdbc8a9d2bc723adf79aca6fd70bab657ff6dbab3c2f35bc723959bf6dbeaffc7fc8fc8ff6b6bfb5b5fd0bbfc7ed7c6876bfa8d7f9797ba54fff2474d66f,0x916fffdbc8abff6f]) (by decide +kernel))))
  have e7 : 234 = n43d7.length := by decide +kernel
  have f8 := S n43cfg (nx := n43x7) q7 e7 rfl
  have q8 : L n43T 8 n43d8 := (A (f8 n43d8_0 (Y n43h 238 512 [0x3b1cbdbdb87709111622dc3b22e1dedb7109f89eb7795c3641879967a5c379dc3e222d87b22d2cb84f8709ee15a001381e861a003877be106965dc3b03881c40,0xc731ca3a3ca3ee666651d1e51f4f36ff898fe2cbdcc38d94d5ec838f390c3de321ce121c8987b177070e43c270c3cf7b87b22d9170f0ec44f974af6be3470783,0x71649349205808b773177249268b62d942bc8f4164ea10b26e4922b4a05c1901890d9011fe3dffe1c60dc6f9bcfe5f57d3a639d3b7fe7a18c1a3dbdbd33bf3f9,0x41b009e482792c962e6e4b474c0d68ededcda452a02003d07bd8725965a3b5a227c58f73c50329193d96283381e2ef198b3098b158bb217c7df1717399f3c5c5,0x19ef9c2647f93ff9183718f920f93264c993ff918371ef7bdc99927f2398e6277326644ee44f16671b28ca3ce446f198b3098b1dde2c1fb762b166050498bb9b,0xd3e52f07ff04be9f4f2f54b2abf3f92f92f954444aa989891e94e3cbe4be659964194a7999991ff898f8f9c0bcd191e5f84c44b9e0be6f23f5a7cf952a709ef,0x5166f6dab627361ee56ef78b2529d6b04ee77bf5fbdbfafffee2d47bd898371ef7bdaf7333bce66d6c06c1bdee6d737b6dd6f19b0f7386f61c923ff97cbffaa5,0x57b3d0ed732b85ad7f8fae7398b8805816b5e316f57f1eb5e33f8c586b9135af164edd96a5820ff7fdee37b3d0ee3d823def7b5ccefff9de733758eec2ef7b9b,0x1885abebfc7e3f1f1ff8fc7c7fc7831fe207afc42f15be2ff1ebc7fb417d5fe3c4b6fd4af80094e3e7ff902c0b5ad6b998b51ad62605c626b5ec3dad7ffac14a7,0x21acf973f3ea0e7c4b19f9f2e12e7cbdf2e7ca01fffa24f22bffd4b02c03d29c7c24f02e01702c7ad701bad60ffe0910008a96b52c17fdd7f1fff8ff91f83ea8,0x415c2eb5ad65acaa96b2d3eb5ad6b5ad559f9f9f2e7d56d6ab729eb5ca754b2ab3eb9e0e7d76e0b69f2d65965965acb9f2e12e12adac4b15cf970ae7cb8573e5,0x31b76ac00c16ad75581605ad6b5cab740b5f0816b5ef6b5ad7b2d75dabdd76b5a0af0c16b055f57b418b8805817b6317b56b7ab5ed8bc62dd5ef7d75add9bdab,0x81702b816b5ad75ad6b5002aadbb76af6d575dab5ab6b50569480029296b52c1d25edaed076d56d61715dab7a06d5e20dab13ed5e2bdabd65d7b57b76d41db0b,0xcd27d7911d481c8b64c592c9f6989fb99dbbeed32a1b81b7b7a6d36b5fa677fff0a18f6e265a399db6da7673929c1e8eb60e600a55014aabaad4b02c19f82d7a,0xed63bfffc85d8f0af0d4d18e671f44eb6bed7d6bd794a1cf3e69432ecdaf0ed7c756bdd3b3248177249a4902c04dcdc924d20979df64923d0593a842c9b926,0x61b372492d7cd152490af8e40920b24c92a1329793338ea489224c5930e432d3cb4f84c89dd140ee942943df76efb2d7aa1a001ae8db5fb0f76bcd92cb3bef7d,0x33b7b6e779caa778bb8adef1664902aa4924d2058086cdc924b5f25d177d9248e8593842c88b24acb5f1d90391d48ec974522491a9205549249df47c0ef20580,0x54ecc9b924809b92493c7048ed3824dcdc93720f791240404dc924dcd26979ebe2a4c5915262c9fdff6083b8dee6e21bb06f7bdee6e59bdda3b0771ed947ffe9,0x738a931645498b27c627fc4d6ad5ab4939278dee244434003546da3b0f7689b2596446f65109c75ac7ff8f99e435b46d1ad76f249f3cf99279766d1c5b462ad1,0xe7af12bedfe38fe2e49249b92404045cdc92590189202022e4925668ec98b22a4764064f4f22e492491249e3824769c122e6e4968cdc96491c04fc924aa19a4c,0x20e20f2c75f7fafbffc46fafb10bfc8fc8fe1978fc43affc622231fc42aff8c5e3ef7e4235f7f1f7af7a4bef4471fe245ebea1ef8bff6978a5d5f888da0c22ff,0xe139c6ca59479c9a3c390e2d7367963ca73ce71312e83929cfde2777671c648f497ffd24447ffe3c8e3891e92e5dfc88e3cb1223f1e5883ff82471c488f062b7,0x1c0e8ac6db5231fe31fff8f8f1c63e929fcf2c64be639c67107ff063c718c78317b838cce3afbf9febecc731cc36f1310fbce3133138cc42ef319bc4bdfc4e7f,0x6b55a52ad4a59f82d7a296e55dcb72cb7576daeaeaeaeae3b76ddb72d5b5a82b4a55a94b481d20703a5abb556e8ac6db57adb6b8edb556db5dadf6daf2dbb6ed,0x1001bd4deb8e5d6debe5c96a52943d4de0037b78f5ad4deb1e24b121e243d4b86f85a9bde96a062b5014a5f252f6ad4dfa0baf6b78f5c37c2d4df52956a52aad,0x268c825f84a8a85f37904a85531119f9f20d93825f25f23e6c9e73e7099999ef9c27be709037b781bdbd4b6f5a9bd605814e95e3817c80b562b52d4b5294a6f,0xa9d298eebdd7b1d8ea531f3f0c33dd60eb0531f0577a94c723ff9783ff825e5425425eb7ffcf2fcfc0bc1cf073ff3f92f92f98989cf8888cf907f131f06702f,0x2c7531d8ea63ba63b1d59eacf63baf75ec7567e7a959ec75294a63baf75ec7531d40a98f9e0839ea5431e14a63e0c7531dd31d4c7cfcf638694a1ea863c294c7,0xe7d47e7d6146b58851ad5461461447c67c4428c562b158ac570ac570ac5551151f115cf8ac428c610a35aa8e18618573f3eb0a2a3115c23be22aebd8eebd8ea,0xc28c4428c28831110a3110a3828c28ba5185154467c4288310a310a30ea144d0341458ea531dd3a74ea14546214708ef8851ad6b58ad6146b551ad6b5ad6b5cf,0x73f3f3e659795df3f3f3e622a0e7cedc1697c97ce1384d673e666673e709ef9cf934144d051888851340d051888851340d051531d40a98ea30a30a2a2a2a2a88,0x12f92f963caa5d4ba9999954e13df2a923ff97adffd697d6a5f5ffea5f5a97e7d73eab7f3f5b25f25f20c4c496f315cf9cf885bf898fe7ce05f9f3817e7cc92ea,0x386047ff2f57fec72f63b1cbd5ffa8bdd7baf2f63a94c7fcfe4be4be62152a881f13125bcabf131f54e05ea9745ea988890df3d4a54cb6f2aba959f23d52a74a,0x2c7cfaab3f3d558ac573eb8573eb8573eaacf63e7e7d555aab29eb5ca763a94c7ae7e7d62a0e7c67e7d76e0aca7ad729d8ea531eb9f9f5cfae19fdf9f9f5c30,0x2a20839e3c1cf8061461461454545454614622146146233e223270a2681a0a3ad3e03f0ef8851851c233f0c33e145462b5ad555ab1f29eb5ca7ad6b5ad6b5cf,0x154428c28c464e29f2d3e5ef9625897096596594a86506589546534144d051888851340d0518518885188851dd09a30a30a2f708518511f10a2a8888851340d0,0x1965973e5c250d4a0cb4f51a7a8c4b1112c444bba134629f12bdc229f2c4b12d3e5a7c0f962221469f4f51062258973e0154a0caa51851851a7d3d46214614625,0x39f9f2adcf567e14fa7e7a94a52b3e5567e782a503853e9f848ef22bc02f9bcb12ca6f28bc9ef26b82a9419543f3c11e0e789c341aa7cb4f97be5c25ef970965,0x23cd366615946417386cb8b225362a3def54898aa8eaa1378a53b14ace66a1f29eaa7e02796151289c4f84bba134444fa79a32bdc0354f9552aa53469e68cb4f,0x199c6ca328f386ef1607b36633253098c88cb56cc0a16434d94d9285969ea8a9392b192c964aa8a96452a1a1429a6cb29b2596452a1a1429a6cb29b2596098f13,0xe9cfb39d1b4d130c0cacbd8ccf77c1db19fc66c969e2db193b6dd23fc9ffc8c2ee306480c993264c9ffc8c2e8f6f6e4cc93f91cc7313b99332a113aa13c592,0xff6c446dbf07f1f8f83f048e3fc48bd7d5a4fabfc1d257f1d08bfc1d8fe236ddbf2f2fb27067ff923b4b0fd64fa6450c7b7132d189edefff6db6da677e3fa177,0x18b66123d0593a842c9b9b920a1a03226121107ff369c883ff82474b4888364e0ac4f23a657d2c3f4c6fb7ffb76dc476ddb76dbe0ffe0fc8fc8fe3f1fd0abfc18,0x19122d9319387786dc3bdb6db3ade0a65b1dc0dbd8cdb0da6c0fbd7ec32b1aeec45c3b1bbdb0dedb6d86e4fc6ec1e986c6e924459a4d240b01373716c916c9a2d,0x136374c8899793c668619ac4c53367bccd0e79f39a193670c5d4c1d606cc92059a49a4902c04dcdc5b245b24d16cf5f30922d923d0593a842c9b9b9269848984,0xc923b345b2490af8e40920b22a66af249968bcc919c9849124498c8eaa23539a9e58a58bd7ef7ebd898a2d5b1d001df5febe618409d75a6d7ce9ddeedf7ffea2,0xec6e986f60f7b6db6191f4937205808b64902c924774851493f43ebe4921a164220b21b0386c98c98486c9222cfd0c89246a48165424927afa854240b011d4dc,0xc0b0ddc8b77249345b16ca0de40b02cdc92413e80c898b245ba6c41b600c0dede1b030da6c74c0db6dedb607debf69adf03f16c2d86560d0365a00db0d83d03,0xcc3036dd8ccad9eeca9b198ddb7f7d8d9b61fa3576ac16db7b656f04ee7770e377b2ddedb6db2ddc9fa8379b2dae8ee0bb7a6d360746c59a365bb1b349349205,0x1546852b3d37ab62deadb76b7e395b5b7cac27561ea8d0a566f6f5264f74ad959bf4d66fcacac6bbb1170ec69bb4e6fbdb65edb6db6d943d40e74eb61fc9fa68,0x3264e45b26324d37b7cd37b7a9bd4dedea6ff1dbdbd4e95e3b7e9bde6b29bf4e2eadb6edba6b37ab6ed56dadfb6ca52943d4df3534dea6f502a6fc3c1db76daa,0x302aab50ef955ded898a364ca33430cd0666a2ffecb790a7cf3e614f26cd65f7545aaa9b3249a49244923d0593a842c8a9b9269a22c923808ea2e4927e4cce2d,0x1db1748d8dd16ef60f7b6db6cb723e924dc9240b02c45924d24da41f1240b010d8b92486c909bc8b64364d07c513e295f62fb146f70c4c52b58e850aec444545,0x516577babaeccc2b28c82e70dde2c8d9b15308a98c776148dbb155ce6750645b5da8579b75085d9e9dd5dedadda6816db05b6dbc0e8da7f7c0f16c2cee77032d,0x5946417386d716075362d8f7bd6c898ad8ed42915762dae733a832050b21b5d9b36176eaa48a88b11622cdc8ed76ecd85dd77bdee22ee4ad63a142ba6ef66c45,0xc562b5ad6b58ac562b15a8456222050b256b1d0a15d5b16c9c96e311622c4588b23b5abb2a142d42a8550a22848b256b1d0a15de20788188a8b2a105575d9985,0x1895c646715e05de8a3395db1b56b5ac56b19d6b9c4456b45bc512f19d6b9fd10ffa213ad6b5ad6b5a8542a3ea15a856a15cf3cf3ad7388881388888ad42222b5,0x18ac453a74f08c2b58a75ad3c07e02518679e156553473131e3c4eb5da3f6d76d76d76d6228978881f4e29c6719c68d1b424477c44c000852d718c8845abd458,0x1ad3121e3c4ab5ad6b5ad76eda8fdb5db5db58a715ad16f1114eb5a714e298f8a714e36c44538aed088ac54844562af558ae358aaa22a3e22b8c4575d788aed,0x1e176437c14aa45e8f7778785d35d606abea95f41778785d344d5f4d57dc15f41c274275d75d74d742742742742755f5dad3ad69d62b58a75ad38c21ea9d68d7,0x866c428105d3ad206e38371e2170b8a714e3386de29e338ce201da1223be22600042a319108b4dea2c44a78c8ce33e0de29e3399edda16be17785d51aa35de1,0xc45388a70cbc45388a714c18da111114c84444537aa714f1a714d5118c453d7de229ed88a60c45388a74e9ba8751114d85869b7a94df0eb3cdd3264cbc9f3343,0xb0d3a6c34e9c444536161a70ea3c7a6c34abb0d36f529be22229b0b0d3537a8153783a40e95388a7114e9d3a6a8]) (by decide +kernel)) (A (f8 n43d8_1 (Y n43h 238 512 [0x1d87be2007b05c7b8fb915e5d2d36fa5d2ec9e0f07a977cbdbdae3eb8f81ae3862783d71f61dc7dedb028e0a3f10008f8bb860e1868fbda3a3e965d71d1f64747,0x188a75e997cd932cc4c30c4c188b8f9b265989dc70ee383dc7c9dc78ce33cf3cf3cf9e7cf3e79f3cf9e7cc00805087a038d50b879e795d906065a9f7cc306c3,0x214291354a3622a2c8affc7c23f0bf8fc7e7d160f8fc55aff34d99fd9465fce1bfc591fce2a6115318efe5f78afbb15fce67fc58cb36598710279b2659c8ef93,0x1fff2708fc2fe3f1f89f84591f8fe38ccfeca32fe70dfe2c0fe6ccf1ef7f7c899c477f939dff7677ff399ff093ff90dffcd84428522a922a22c4588b1164ffe11,0xab93c1778785de4fc393c1dd0b93dd51aa35de1e175d1b81ae9a13a266f279b3ff93ff84428523df3193977e311622c4588b27ff08850a4478357b83115164ef,0xfc1847e17f1f8fcfa2cafe3eebb33fb28cbf9c37f8b03f9b16cc22d98c77e148fe716ff399ff25385de176497c14aad5eb37778785d09d09d75d75d09d09de4f,0x32c52d314b11af629fcfe6398e5895a6290d898a666673e79698a58a717735ec5333ff93ff84428522b648b622c4588b116477ff76110a1488550ab1151645bf,0x6a133333115a84c4908a84c918ff1927ffd5a8d90b218e4b79fcd72f5bbc97cc729432ad317ff2d472d4b51ab52d314b4c5332d55aff9f9af98e639cf9d5a999,0xe231fe35bffad8eb58d6cadfcd82eb6bf75b25f31cc0ef23ebffd63ad63a856a15a84cd73e7fc731c831306be666662b509a8444d43f13150fcc731cd42a1350,0x70af0d4d18c4f90d92e27ffedaedaedaedaad9afdd6c835bbc7e3f9ce731b448898001b6b3756d5eaeebdbb719b76a2fdea2eddb3f8cdaeed9e15f90ed764c46,0x1f91f831f8ae5ff1f8fc576ff6c42dfc7e3fb7ef4476ff123b7f5abab6eddbfde5f6d7dbb76ff1dbb7fb0beddbf88a83b7e5e5f82d9ffe48d6a470e4380f99763,0x326ad0e435a6ce32b67095b39d6256d5d9c92d92252ffca4456ffeb48d6a473f05af446b62bd488fe4361b8fafff5235a91db5db5db5db55bf5bffd82eb41f91,0x3929c307671c648c7f8d6ffeb63ad635b3f95ab64be639825e47d7ffac75ac6b6ab6ab666ab7f3f5b31cc720c4c596f3333355b2b6242fc4e7f76738d94b28f3,0x338e1ffe49479258c78649619258cce4903fe7f68bcc731c83faf9f5f67bce33338cfafc94e1ebe6b17fc4c7f09ce3652ca3ce4dc0390f036429cf39cbb39faf,0x183e495080c99849124498c9246a4924c98992391c88b91248922693327215f1c81251c8a83e495080cd7d99848463fc707bffffa18f1c63c27f3cb192f98e71,0xece75aafa51d7b64747d57be560d0365a00db27b07a07b63a43af60f7b6c16dba77db4ba48d49249924c4c91c8e445c892449226933272489215f1c81251c8a,0x58a6616b88fc7f387dea29ce3f391f5bbc8898000a88c62948bf7a8aa54fe3146aa7877a8946c9a3df6ab75af95b56b9ffc8f106d938f017961ad3266db2f67,0x48abf89157e223152bfb1ba95fa45f6a94aff5efa5ba95b7e3d5f2f2f74a9ffe48cd4d116f529be64d8dd322265e4f19a6a83ba5c3a88dffea274e81a898ae77,0x1fb79157fede45bdbc8a9d2bc7233571bcd11537aae57537abff5119a9a22dea537d440dc2e0fd5ff8ff91f91fc42bea888875fe3e3e3e3f15cbfd5f8fc7d5f7a,0x7ff546089c6a0c354d2f320abf3f54c7e3c8f8e60390e264b7d91f323e262bb7957e273f9b39c6ca59479ce71121866ce32a9c2552ea953a6ba9d9c5c5922dff,0x10e43efb38ccce3293efb3df6bd79aadff131f7539c6ca59479ce7df4390c336719cf39c9b2ebac94e9eee9d90c39231fe3c5ffd51a838d53f952a4be6390e54a,0x54abc5dd001dcd1d1d1cd47d85b0cdd2cb91dd47d0f926eec463fc61ffeea3c438dd4fe796325f31c8738cfafffdd1478e31ba0c3758cce3fef9effcc731cf7d,0x176430e43fff0778de77e20c3c15e30f8836262935f01790e6fd70c4c3620d881c420f7cb83801d1070d1c3d21e47070d1f61ed1c3d2cb926c48f92791d8aa77,0x7a3264e64e8e8e1c868e8e6be41e7a320f36abce49891d1f2520e8e8ec5354bfe263f79bce71b29651e739a3a3bb21040e19b38ce1384e339a3a39b30f0e9307,0x39c3070c1c3d87b0f4b2e49b16c6df31118ff187ff89c7c41c727bcfe7037bfde4be6390e44c1ffd8a362e28c4d8836207996207f88641ff7dbc83c69f641e3,0x10f62ae1879e974fa1803d89bf44306c3d87b4fa00f606262dca2f2e970f7d2e977470783d85be5edecc598b0331066bf0798b61b16f6daa3710886ed7e8801d1,0x1e8f44d78619af9fdd8842c5d1624fac46bd883629add8ba2c552b8844377bf453ea7de8993993b1632e19afa4dfa3d1b4df24c592c75f0976207441d10f0843,0x189881f6626353391a98d6712897898afde700b02e1224488f700fb30891a99cc2678d44912277f7c887a221e8866bc335e19af0cd7ca6fd110f47117c35fa3d1,0x17b057c3d2be07c0f87a1f5ec46a0180481082f0a14bcaf98d40fb257c1f31a81f647c8d0591a0b07c8d48885e142978f072b706350190fb20c80c6a17c85989,0x1809bb5b0f7b46e965c13bb587eda754a2bc7901e40af8d666e40af1f1acc5c795e0900478397b831a072d7060af82be07c0f888de217da111aa2de018b05c1,0x64067a7901893ff91849057adc295f189f8b8aa150041cbdc1cade64c52955055411d4a4780739cefb7be5e76b687d436b6aa08e8ee800ec0318ba468bcdef17,0xc4c000dbb6336ed45abd45dbb65719b776d78f7a92dbb2ab5a81d2c30057a7057a706018db245c8160256492492ba490a29240b02c36070d91d9399791d92445,0x1aecefb76d76edaa955a82a2956a526f529bf481d206bb76d62a0ed8dbb6a522960ac2b5514ab52937a94df9f83aee15e1a9a2e9bbd9b5ae5af6daedaeebbac8,0xc8ec98fb20f8907a89f2a52ad4a55556ade52ad4a59f829e8a55cddea526f529beb5ad6b5ad76b7edaab6eddb5db55562b15db57aaedae35db556d6fc76ed,0x1dad7eb5fad7eb5f83d87b78edb1c187ae8bbfbf297c31c7075bdbad861b37592d9eb35dd5afdad7c922a4920581622c9249a571f64816021b172490d91d938d7,0x2a76452943e1a1429a6a946c454599c52b350f968820da38f7e386fbf6eb78ef075dfbbf96c5d6758ec36f3ad1df1b3b7759e658b2d9e06e0f61e7766e7705b1,0x1561e0ecd4ad9e1eab476b46050b21a6a8d86850a6aa48a88b11622c45869b330aca320b9c34dc590a762a611531941bcb454a86850a69b68a8d88a8b31645a2a,0x7bf099f8619ea5295bc5dab6ada94aca567ade3e56de3745a3194acf32532d9a8dc1ee33bb56c32b6395ad1cab475a3ad1c1ec3dbdb6c5c5ca529408f047ab7b,0xc4588b31c66615946417386f7e2c0fbcd8147bdfdf223b9f3099fdeb660142e7e19f867ccf4545cf9848cfefef7645ab660142e00bfae0dbef11516673bfbf3,0x7550eaa1d54381f7d3bede3b6c7638e727ef72705c9f1727c1c9f7bc9ec1c9f66e4f92d9ec9e4dc9f25b64ea86050b22d5b300a170ef98c9cbbf188bdf3045,0xe62cd1c3d9ec5df0970707c93123a3e4b23e620762c7bf1c37dfbb89fbc77864fbf77f2d8ec761b7b27a3be3686f93cf32c596cf03707b0f1bbcf3b82d9f6aa1,0x7477cf55ec9dd722659ee7a2b9b9e776163778ec361b1d43be5312b03b11b888888b1a69bad4fb87c6ee6d7ceb3ac0f8d3723a91c1348888d473768fb373a47,0x1dc63771b0d1b1d1a3446a86a860763f6f6da325a2222222237b8d11a3388d9e21111111b5422088d223766ecdd9bb365577595a5be37116376f4befa151b497,0x7620d9ee1b2f2a267bb46d8cd9cd1bbed9ed8cc0edb6db6da23453da337d19ecf68db444446e371be2d8f88d119eb7161fb7b3d111a233d57b288659ee711183,0x6232a2346afa363b468cc3a9e0768fdb76da01d4e229c453a74e9d38a71a31788a7a229c538db6229d3c9c6d1a9e61c2587e8d9e7b3265b09ededa77c6db426,0xcbb0d97b7b6db65edb6da977c9a7db0b7d7eba69d7a59711f730d3a6c34e9c444536161a719382be9ed45d870961fa3108888db4222231a2c629c67af514e30f,0xae42d78ae2d6b5cabcc0b5b202d71ebad79ee67b5e2b8bded6b5e5eda0ad7a40af6093f6b885c2d6b85c535ae335cefd3620d8340c05e5cbb07a07b6dcba5d2e,0x106cb401b482fb62e81ed8e90ebd83dedb6db2f6db6db09f2b7a65f46d86bebfdc15e0d03b45ee8f87e00277c2d7b422d78816b7a05ad79385ae1605816f56b8,0x20e903114e29ed8c7481c629c453da11114e9d3a714e298f888a714e23188a60c453800277c6daabcdb106cf4180bcb0d06b65606067bb63a3ddb1d1797a5c1a,0x300c22fa35b2f6bbee40edbb6d61a74d869d38888a6c2c34e29908888a6f622229e34e29bd538a63e229aa2327057d361e4c34c4b11f8c7288888a6c2c34c1d2,0x5e8a0f5b1c71cf4f4ad06bc16fbbbe56cae6fbcbbf963cb742e2872c772dcb6ddb850db70a1b76ddb76ddb71c763b6ec76e04505ab72d7041c717a05ff706e17,0x102e3b75c2e178ad6b5ae222298014c1885c2f6c02a582b52f4815d388a7114c00a7114e29c2d510b8a6ba714e3137d5ab4df5e8505ab4507ac717a7ba36c6,0x820800f54ebd36f00beafa3622f87be06f80b82a582b568adc1c3f6e1fb6829d3053a70b211110bda11110b3458c0216f5ea00b85c2c0b040f5c64e0af02f6f7,0xee6e27dc5c4ef58d162f6b831cf5e84e05a96a589c0275836ed5868341a13836eae0d1fbec76eefb1d1cbaf6f6ebdb6edb81b6a9595b6ad5b76edb022752b2f7,0x20f1e7979ddf6af7775edce5e71752f7b75a97cb92c7d2752b3171e3c00f1e07be2eb85e4af91baa0375aee5752f90f58f98dc7d86e00d2801a7a13e21027546,0x1b8df1e5cb1a35e657d45ec5706d0a81b43e3bd5c2a16f693bd2f1062b7a05275a9749d4b02c18e2bda1e5dfc81c97d1bd27e405a94b52f15ab15d2752a93f8e0,0xec7dc5ef7e2688810efef2068b1c4d13de5def7963cb963d1bf2c4877f7903458e268a6f7815f757cddf963cba17e589021dfdf99b903458e268a957805f6f7,0x7897cf32a7b2d9d3cdceec2c6ec352e9796974ba5dbcee0f05b1db1f763eea7e34ddbc6ecd3763b6c709a943cda7d3cd377b37313c96cf24d27a59709e3ee13,0x761b7b6bba305b972c70a1b6e1436edbb6edede38ec76ddb1db815ab41c31c70077bb9df30725b3d6ebdb6fb0c36ddb6d3cda79bb3766ee9fba7c26fa151b8b7,0xbb14186a88a8b22951d050aeb39dfdf9f7ba8a0c354454583e6771f63be2b56e1b5bb14378ef0c346d8cf4df73ccb165b3c0dc1ec3c6ecdf7bf2de5b1e58df71,0xec35cb2aca4b7b2928142cc5c59985651905ce62cc50c381850aac5918a1866cef98c9cbbf188bdf1d22c7bdfdf3191146c522c45548a5474142ba751defefef,0x3bcc1b0f61ec1b0061ef09572f25cb82f09566addd87b096b0f7bc57b292d9496c1b292c36eec3dbbbc37b0f7bdcbb5db4fdfdf9abe000619861ef3ddd6e187b,0x56c916c4588b308b62d98c4588b23b5abb2a142d428ed62aec0aa15622a2c8b6b5063a142bb9c5b5cea0c5061aa22a2ca841541de0c317701c6f9170f3db2032,0x10f78ad7bdaf75dd760dd56edddc6dddaddec3def72ed6b6b55a08000e6187bcf60861ef61ae59575deeb02858ebb330aca320b9cc5950eb1d0a15dc59150ea6c,0x20ba003a1e68e1ef3de2ee1838664e1a3a387b47d860e1ae59568eeed1f6e82a0abbb8ac6c2ae7b64065bcc18bbaed687b06c18b8bb5b2ae55ab9572af0587b,0xb20c0cb6f730c01ed6861ed261bbbe1070edd03aeee5779572edaeb9572af0587b0f78af0587b0f6935edddbbb06dd3779ec2dbbb0b6eec2dbbbdcbb5a3ad47,0x1587bde2bdf7eeda7d836ea757dbbb0f6eed27bd87bdee5dada87bda847b50800eb36a10f79ef261b5087bde4c35cb2ada877bc981d03b8bb80e37c9b879eeaf,0x1dc6e36eec1dec3def72ed7111100046711bcf71111bdc42e59571bdc03bc0eb17701c6f9570f3db2032de60d87b0f60d8030f7939572f25cab9566af3d87bceb,0x15a0ba003b9861ef3d8387c41ec3d86b9655bbbdba080467b888dc467babd940196dee7008dc6e2360d82317712ae585cab95782e371bc56bded7b8dc6c1b041,0x1ce81d03b8bb80e37cbb879ed90196f306d6861ec3df083876075dd86a55cbc972ae559ab0f61ef15ac3def15edddbbb06dd376eec2dbbbdbbbdbbbdcbb5f12d,0x1777b0d003d80352e944fb0c1e0f06b4a1ac1a972f6f6773a69bb033a6e7766bbbdb6142f4f427a7dc3cc30f67b1370f0570dd001d1426ec3d9ba59745a7745a,0x1001d80d5bd89c3288a2d9bb344fb71713e4588b25d2ed8356773a1944194550b860861e2ae1e0ee8efcba3de2e0863c7879e830f09c303a076af0c340d9bb35d,0xcc622c45942bc2884ea8f41429446c828a1c4eec5144194511516452a02142bd671fb77ddf306f378a0c35445458510209458b32830f06f7b850c289de83d9d,0x104d2222373a4f30725b3d7bbdeae93499bbd9b9d3ac2651613c5140a1662e2ccc2b28c82e731662861c0c28553b231420cd8278279373713eaaf11622cc26330,0x1777b7488d2237174145184e27cf55ec9e3722659ee6273766ecdd9bb35ddc60b1bb13baca13e37116c363b0d8e376f09f14584e51622c69a6e376f1bbdb6054a,0x38bb1387be1070ec0ebbb13cab944eb9572af0587b0f78af05ec3daf6eeddd836e9bb8d85b777b777b777b976be2528174007730c3de7b070f883d87b0d72cab,0x43d8e5edecee77033a69b8dceecd777b6c8ea4705d001dce1e68e1ecf62ee183868e6ed1f66e965c8eee47ce81d03b8bb8c58d89c3cf757b20c0cb6f730c18bb,0x81d03b8ba038c270f3d57b20c0cb3dcc306cdd9bbe1070ec0ebbb0d4ba513e974bb0c1e]) (by decide +kernel)) (f8 n43d8_2 (Y n43h 238 512 [0x2b9792f68655866ae361ef9078ac3587bd878af6add27d836ea7b7dbbb0f6eee737dec3def72ed63d4a1ee800759861ef3de4ee1861ef774b86b96558fdeec97,0x5d09d75d75d09d09d09d09d475a8e0bbc3c2e993a3868f8cb83a3e08e0e8ee848e8ee8140758bb8c58dbd0f3db2032de60c5de2ee9387b06c18b8bbda19572f2,0x26da9e1cd975dd3ae95d1d48e3cd2222351cd134747351dd23a4f248f9247c75d27c2ef0ba1ad0f9f775e17e1e1e75dd965f05ab7797d5ddde1e17700c3d4dc2,0x2446911aa35469a69a6cb6ee94aebdfad7348888d35d3a3661752bab735df72222ea5cd]) (by decide +kernel))))
  have e8 : 131 = n43d8.length := by decide +kernel
  have f9 := S n43cfg (nx := n43x8) q8 e8 rfl
  have q9 : L n43T 9 n43d9 := (f9 n43d9 (Y n43h 238 512 [0x1074a707ce3f38fce279c4cc9f3e7cf9e1c4f3a4f3a4f383e7074989900d2626f2b869313abc34989bd0f3e7cfc84de869313e418426efb869313083878713,0x174276db7082e4104ebd08274209d070b3bb9c209d131e271683130c4c3130c4de774a71e3def77b5e2d0989c5a130c3137adc78f078b426271684c30c4de97,0xbbc3c2ebe2f82d5afabbe6eef0f0bb8061c384e84ebaebaeda9c208208274274277896ad05de1e1778830e1f8b0c01c27420709db15c209d20104ebd74276af,0x3defebbac7174e830dd62e9d62937ddd26fdbd82fdfc8321dfc837af7963c83abdef2c7906f79070f0f884eb9074cbba083a05dd670f3bae41f0bbc2e86b4387,0x17aae58a129e37c5a75d4162cfeeacf8b9d4f2be2e3df8ba0fbc3741e21ba7bdf8f7f2c71e58bdc7187e4eb9070f8bf2fdfdeffbbac7174e830dd62e9d6293ef,0xa9440878e742743e3a830d4414a21e39021e3a830d501b9d09d0c12e3d4a1e3c80ff1d4186a1e7423e0771f00b8f815e1e1d4f544314829ee290201f253dc5,0x5ebd7af61577c5e25787dc8102041ebd7af619779de237875e17784de21786dc83d7af5ebd7af5ebd7af5ebd7af5ebd7be3a95e3e2e2e2900e1d41a835103a1,0x107ce0f9c1c2cf9f3e708207e2219207e28a5f240fc557e481f89ee4a1f89df7c903f143e4b9713dc903f172c967cf9c20827af5ebd20408107af5ebd2040810,0x1e584e6f867c73e1cb1e2078850c02e08293143c5c4286137b270418b5e2b7143c5c428526fbbd93a4c10810b882e2081c207081c2070b3839c1cfc59f8b383e7,0x1ef0b00b10a3170a3b70b904172c02081fbfbe377c31c70077a5c1e357c70c31081c1c2a7dfbf96243bf962f5ef2c796357bde58f2c61f0e58d86f843e210413d,0x89854dbaa1cd20a8735e9b0e6d5e6c39a1046f2750e6bd750e6db6f0f0e9313ce6e71387371efc7080dfbfbe397c31c707bdf8f7f2c71e58bdc71c31c318cdc2,0x82446911aa35469b0e6e64f34d855dd29521bc82e691111a6ba746c7ee1282348888db5384143c3846c62e13a084d4a1e691111b0e68983899a26e9d24c207,0x10a33708a9c2056ad041200bd02f5b8323b8254e0c8ae10208410413d5a41e882d7af50eb5e37785ec775b0f1ebf25af4a9deade517b9020b67175b9c1ceb6297,0xe79f387cf9f349e7cf9f2cf9f37b9f3e6167773e7cde96ad7a20b56907a2041e88153ad5a4083d153953bd153bf2e54f24b9008220b4209e827a0a3f70a4b7,0x164cb385df088955e537cd932cf049e0261443b9b26598413a9309d09d09dcf9c6728bc679e79e7cf3e693cf9e7cf3859f3e7cf3bb94319f32119f37b9e7ceaf,0x3c40fc58f164f1ce338cf3cf3cf3e79f967cf9f3cf9f3cf9e7ca18cf9908cf9bdcf3e6f73cf9c3e7cf9a4f3e7cf967ce167cf983e7cf9e7cf9b2cd9663e204f3,0xe7cc1f3e50c67cc8467cdee79f3abf3cf9c3e737967cf9bdcf9f30b3e7cc1f3e7cf3e7cd966cb31f10279b2659bdef88e58e6c9966278e4f106238b364cb313,0x175e8413b9f3ba0e104cb3659aa20dcd932ce19775112dbcb2f9b26599ae9d1a0c47166c99670e6f103c39a0ee9d716719c679e79993e7cf9f3ce6e79f3cf9f3,0xbaebaeba13a13a13a13a0f9d6e79adc1778785d07ce0f9e69707cf86707cee841059f3ccee104e9008275eba13b57ba13b32bc384104edbef64b84104ef2082,0x7962f5ef2c796357bde58f2c61f27cb1b2df270f8e7cf9c2c9f2c6a17c9858bde593e17785d815d6ad49bbc3c2ec36f82d5b37bcdaeef0f0bb83f6f824c2742,0x1ef49e4f1c726f7bf1efe58e38e38e4f1c9e322bf7f783e4f1c72693079e5c1f1c9e4f1cfdf9e777cf8e7c9e749e749e7cfcb27cb3e7ce0f9c1e637efe5890ef,0x1ce6c389c3e7cf9dd6749a4f383e79a5c1e6175439a4150e6bd361cdabcd87373e73793a8735eba87365770a1e1e1cdb85ea37878708d49c389e3df8e4e077ef,0x8fe50f43ebd8e53ab85114b8352bc04090210446911aa35469a69a6c3aee94a9f5e7b7348888d35d3a364775281cd222234d87873635774e81f3ab38f348888d,0x902bc3e87d2bc7bfae1f478310095e0900478347b831bb821f41cf0420867882be0af81f03e03ec4eef28bc03135b839f3c3d820579087a57c3c3cae3ecd7887,0x9008275eba13af5d09d8708276cf70827790410413bc4b5682ef0f0bbc40fc40f8e1862e8413b9dd070b38413a57c415e3e20795e3c80f201f484451ae428b7,0x540bbc3c2e9a27c46f161803ba104ee7741c2ce104ef0bbc2ec12eb56d22eef0f0baf7bd6ade58bbc3c2ee18e1884e84ebaebae84e84e84104ef208293dc209d,0x17785d51aa35de1e1761f7c14aa55e937778785d35d60684e84ebaebae84684ec384104e84ec9ae104e9008275eba13b57ba13b0e11bc8209d7a104e8413bc4a,0x420827480413aebae84e84e84e84e900827ae84e90742761c209db65c209de4104ebd08274209de25ab41778785de207e207e2c300774209dcee83859c209de1,0x1e59c1880b364cb3130709260e10385930b383e7ce338cf3cf3cf3e79f3cf9e7cf9f3cf9e7ce167cfc2ef0ba416ad20ef0f0ba4305ab4810778785dc1ff7c2977,0x526279c4e1cd134989a4d966cb31f10279b2659c42f9388aa5ea77cd932cc4d279313cf9908cf9e50c67ceafabf3e79f37af73e79f349e7cf9c3e7cf9bdcf9f3,0x187361f187e4ea2775439a4150e6bd361cd7a6c39b0f0e6f287c649752a977348888d361e1cdc5d3ac61cd0a1ebd78708d1352879a444469a26266e2e9d639cd,0x38f2c42e55fbf20b12043bfbe8b720f71c5ecb2ef6bd5af3dbf2c5ef27bcb9639f1835f967e5cb194de2b7a9de6d7223488d51aa34d34d35ef7a95cb1348888d,0xbde5dfcb17bcbbdee3cb17b8f2c5ef2e58bde5cb17bcbbdebde58f2c6af7bcb1e58c3f2e58dbafca1f1e5cb121dfde41ee38bd905df37abde937e58bde4f7972,0x6b97e44081020f48107b21bbeaf5bbd2afca0f7acdf9102040851ae41e9020f65b77bdeb579f5f9416f58bf2955e2d7aa5e6f7c5ef7e2f5e90efef20f71c5ebd,0x187361cd0a1ed778708d8e5dd3aa45c4d4a1e691111a689899b9cd4989e71387344dd3a4989a4c4d2641ebd20f5e90204083d2041ebd7af483de55db90e508bf2,0x73e79f3c3e7cf9e7cf3e79f3ce446911b0ea8734843a8d34d34843a9e9b0e690361cd87873483a528810348888d35d3a361cde4e9eba8734829440d222234d87,0x17af73e61c409e6c99679d279e237c9c456af56be6c9966f73e7cf3e7cb389861898311c59b265983e7cf9e7cc2ce0e2618387c40fc593e2ce338cf3cf3cf9f3,0x31db841a081c4e0f47b83ad0070d4bef2ebe70777dc3ce1d12f43bd0af41b83c3860e1c3838681e79749840e930709966cb3cf9908cf9e50c67ceafabf3e79f3,0x2eebad0abc37af6d170d070e1c386b421d68070e104144ae1a1386ab77abdc341a0d069e86b906f43e555bc3861c3c96e109c20d04b402878787878708287082,0x44e1a13869e370c809c8076abda6ef43abeaf]) (by decide +kernel))
  have e9 : 26 = n43d9.length := by decide +kernel
  have f10 := S n43cfg (nx := n43x9) q9 e9 rfl
  have q10 : L n43T 10 n43d10 := (f10 n43d10 (U 512 56 [0xc41426291484de4130c04e09030984c261309bc027027b0603100098a452137abbe0eff7a04c26fe3006030fd098a452137cbba0cfc7c04c26fb7bbce02fa,0x30130c04de218]) (by decide +kernel))
  exact lowSearch n43B q10 (by decide +kernel)
def U0 := 0x22302f347744ff44
theorem B0 : baseOK U0 n43R [(0,2,3),(1,0,2),(2,32,36),(3,0,8),(4,11,27),(5,4,36)] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0 : LowN true n43R U0 11 :=
  lowerOfSlice (show SliceProp true n43R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],false) from mkMap (m := 0xca8643) n43B n43L (by decide +kernel))

def raw : Nat := 2463520898557476676
def wit : Circuit := ⟨[⟨.not,[0]⟩,⟨.and,[6,3]⟩,⟨.and,[5,2]⟩,⟨.or,[8,4]⟩,⟨.or,[7,1]⟩,⟨.or,[5,0]⟩,⟨.and,[10,6]⟩,⟨.or,[12,8]⟩,⟨.and,[10,9]⟩,⟨.and,[14,11]⟩,⟨.not,[15]⟩,⟨.or,[13,3]⟩,⟨.and,[17,16]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := U0) (V := 13) (p0 := 2) (p1 := 3) (p2 := 11) (p3 := 27)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_128106__k13

theorem PEqualNP.Outside.V_meta_128106__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2463520898557476676 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2463520898557476676 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128106__k13.upper, PEqualNP.Outside.V_meta_128106__k13.lower⟩
