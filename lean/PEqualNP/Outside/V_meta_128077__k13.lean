import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128077__k13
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

def Wd : Index Nat := (.branch 150 (.branch 75 (.branch 37 (.branch 18 (.branch 9 (.branch 4 (.leaf [0xbb00ff00,0xff00ff00,0xaaaa0000aaaa,0xf0f00000f0f0]) (.leaf [0xfafa0000fafa,0xfff00000fff0,0xa000a000a000a,0xc000c000c000c,0x33002200330022])) (.branch 4 (.leaf [0x50005000500050,0xaa00aa00aa00aa,0xae00ae00ae00ae,0xc400c400c400c4]) (.leaf [0xcc00cc00cc00cc,0xea00ea00ea00ea,0xec00ec00ec00ec,0xee00ee00ee00ee,0xf000f000f000f0]))) (.branch 9 (.branch 4 (.leaf [0xf400f400f400f4,0xf800f800f800f8,0xfa00fa00fa00fa,0xfc00fc00fc00fc]) (.leaf [0xff000000ff0000,0xff00aa00ff00aa,0x300030003000300,0x505000055550000,0xa0a0a0a0a0a0a0a])) (.branch 5 (.leaf [0xa0e0a0e0a0e0a0e,0xa2a0a2a0a2a0a2a,0xaaa0aaa0aaa0aaa,0xace0ace0ace0ace,0xafa0afa0afa0afa]) (.leaf [0xc0c0c0c0c0c0c0c,0xc0c0c0ccccccccc,0xc4c0c4c0c4c0c4c,0xcae0cae0cae0cae,0xccc0ccc0ccc0ccc])))) (.branch 19 (.branch 9 (.branch 4 (.leaf [0xe0a0e0a0e0a0e0a,0xe0e0e0e0e0e0e0e,0xf000f000f000f00,0xf040f040f040f04]) (.leaf [0xf080f080f080f08,0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c,0xf0f00000f0f0000,0xfaa0faa0faa0faa])) (.branch 5 (.leaf [0xff00ff00ff00ff0,0xffa0ffa0ffa0ffa,0x1010101010101010,0x10101010f0f0f0f0,0x1100110011001100]) (.leaf [0x1100510011005100,0x1100550011005500,0x1111000011110000,0x1111000055550000,0x1111111100000000]))) (.branch 9 (.branch 4 (.leaf [0x1212121212121212,0x1515000015150000,0x2222222222222222,0x22a222a222a222a2]) (.leaf [0x2a2a2a2a2a2a2a2a,0x30003000f000f000,0x3030303000000000,0x3030303030303030,0x30303030f0f0f0f0])) (.branch 5 (.leaf [0x30f030f030f030f0,0x3232323232323232,0x32fa32fa32fa32fa,0x3300220033002200,0x3300330000000000]) (.leaf [0x3300330033003300,0x33003300ff00ff00,0x3322332233223322,0x3330333033303330,0x3333222233332222]))))) (.branch 37 (.branch 18 (.branch 9 (.branch 4 (.leaf [0x3333330033333300,0x3333333300000000,0x3f003f00ff00ff00,0x3f2a3f2a3f2a3f2a]) (.leaf [0x3f3f0000ffff0000,0x3f3f3f3f00000000,0x4040000040400000,0x4040404040404040,0x40f000f040f000f0])) (.branch 4 (.leaf [0x4444000044440000,0x4444000055550000,0x4444444400000000,0x4444444444444444]) (.leaf [0x44f444f444f444f4,0x4545000045450000,0x4848484848484848,0x4c4c0c0c4c4c0c0c,0x4c4c4c4c4c4c4c4c]))) (.branch 9 (.branch 4 (.leaf [0x4f444f444f444f44,0x5050000050500000,0x50500000f0f0f0f0,0x5050505000000000]) (.leaf [0x5050505050505050,0x50dc50dc50dc50dc,0x50f050f050f050f0,0x5454545454545454,0x5500550055005500])) (.branch 5 (.leaf [0x5550555055505550,0x5554555455545554,0x5555000000000000,0x5555000055550000,0x5555555500000000]) (.leaf [0x555a555a555a555a,0x55f055f055f055f0,0x5a5a5a5a5a5a5a5a,0x5d0c5d0c5d0c5d0c,0x5f000f005f000f00])))) (.branch 19 (.branch 9 (.branch 4 (.leaf [0x5f4c5f4c5f4c5f4c,0x5f505f505f505f50,0x6666222266662222,0x7000300070003000]) (.leaf [0x7070303070703030,0x7070707070707070,0x7272727272727272,0x7300330073003300,0x7575303075753030])) (.branch 5 (.leaf [0x7722772277227722,0x7770777077707770,0x7777333355550000,0x8080c0c08080c0c0,0x8888888888888888]) (.leaf [0x88888888cccccccc,0x8888cccc8888cccc,0x88c888c888c888c8,0x88cc88cc88cc88cc,0x88f888f888f888f8]))) (.branch 9 (.branch 4 (.leaf [0x8a8a8a8a8a8a8a8a,0x8c8c8c8c8c8c8c8c,0x8c8ccccc8c8ccccc,0x8f888f888f888f88]) (.leaf [0x9900dd0000000000,0x9999cccc9999cccc,0xa000f000a000f000,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0f0f0f0f0])) (.branch 5 (.leaf [0xa0a0f0f0a0a0f0f0,0xa0a0f0f0f0f0f0f0,0xa0eca0eca0eca0ec,0xa0f0a0f0a0f0a0f0,0xa8a8a8a8a8a8a8a8]) (.leaf [0xaa00aa00aa00aa00,0xaa0aaa0aaa0aaa0a,0xaa22aa22aa22aa22,0xaa88aa88aa88aa88,0xaaa0aaa0aaa0aaa0])))))) (.branch 75 (.branch 37 (.branch 18 (.branch 9 (.branch 4 (.leaf [0xaaa2aaa2aaa2aaa2,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xaaaaffff00000000]) (.leaf [0xaaaeaaaeaaaeaaae,0xaaeeaaeeaaeeaaee,0xaafaaafaaafaaafa,0xae0cae0cae0cae0c,0xaeaeaeaeaeaeaeae])) (.branch 4 (.leaf [0xaf00af00af00af00,0xafa0afa0afa0afa0,0xafaaafaaafaaafaa,0xafafaaaaafafaaaa]) (.leaf [0xafafafaf00000000,0xafafffff00000000,0xb000f000b000f000,0xb0b0b0b0b0b0b0b0,0xb0b0f0f0b0b0f0f0]))) (.branch 9 (.branch 4 (.leaf [0xb2b2b2b2b2b2b2b2,0xb300f30000000000,0xb300f300b300f300,0xb3b3f3f300000000]) (.leaf [0xbabababababababa,0xbb00bb00ff00ff00,0xbb00ff0000000000,0xbb00ff00aa00ff00,0xbb00ff00bb00ff00])) (.branch 5 (.leaf [0xbbb0bbb0bbb0bbb0,0xbbbbbbbb00000000,0xbbbbbbbbaaaaaaaa,0xbbbbffff00000000,0xbf00ff0000000000]) (.leaf [0xbf00ff00bf00ff00,0xc0c0c0c000000000,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0f0f0f0f0,0xc0eac0eac0eac0ea])))) (.branch 19 (.branch 9 (.branch 4 (.leaf [0xc4c4c0c044440000,0xc888c888c888c888,0xc8c8c8c8c8c8c8c8,0xcc00cc00cc00cc00]) (.leaf [0xcc08cc08cc08cc08,0xcc0ccc0ccc0ccc0c,0xcc44cc44cc44cc44,0xcc88cc88cc88cc88,0xccc0ccc0ccc0ccc0])) (.branch 5 (.leaf [0xccc8ccc8ccc8ccc8,0xcccccccc00000000,0xcccccccccccccccc,0xcceecceecceeccee,0xccfcccfcccfcccfc]) (.leaf [0xce0ace0ace0ace0a,0xcfcfcfcf00000000,0xd0d0c0c050500000,0xd0d0c0c0d0d0c0c0,0xd0d0d0d0c0c0c0c0]))) (.branch 9 (.branch 4 (.leaf [0xd5c0d5c0d5c0d5c0,0xd5d5c0c0d5d5c0c0,0xd5d5d5d500000000,0xd5d5d5d5c0c0c0c0]) (.leaf [0xdc50dc50dc50dc50,0xdcdccccc50500000,0xdcdcccccdcdccccc,0xdcdcdcdcdcdcdcdc,0xddddcccc55550000])) (.branch 5 (.leaf [0xddddccccddddcccc,0xdddddddd00000000,0xddddddddcccccccc,0xe0e0e0e0e0e0e0e0,0xe0e0e0e0f0f0f0f0]) (.leaf [0xe0e0f0f0a0a0f0f0,0xe0e0f0f0e0e0f0f0,0xeac0eac0eac0eac0,0xeaeaeaeaaaaaaaaa,0xeaeaeaeaeaeaeaea]))))) (.branch 38 (.branch 19 (.branch 9 (.branch 4 (.leaf [0xeaeaeaeafafafafa,0xeafaaafaeafaaafa,0xeca0eca0eca0eca0,0xecececececececec]) (.leaf [0xececfcfca0a0f0f0,0xececfcfcececfcfc,0xee00ee00ee00ee00,0xeeaaeeaaeeaaeeaa,0xeeeeaaaaeeeeaaaa])) (.branch 5 (.leaf [0xeeeeeeee00000000,0xeeeeeeeeaaaaaaaa,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf030f030f030f030]) (.leaf [0xf050f050f050f050,0xf0a0f0a0f0a0f0a0,0xf0c0f0c0f0c0f0c0,0xf0f0f0f000000000,0xf0f0f0f0f0f0f0f0]))) (.branch 9 (.branch 4 (.leaf [0xf0f4f0f4f0f4f0f4,0xf0faf0faf0faf0fa,0xf0fcf0fcf0fcf0fc,0xf2f2f2f2f2f2f2f2]) (.leaf [0xf3a2f3a2f3a2f3a2,0xf444f444f444f444,0xf4f4f4f4f4f4f4f4,0xf500f500f500f500,0xf555f000f555f000])) (.branch 5 (.leaf [0xf5a0f5a0f5a0f5a0,0xf5c4f5c4f5c4f5c4,0xf5f0f5f0f5f0f5f0,0xf5f5f0f055550000,0xf888f888f888f888]) (.leaf [0xf8f8f8f8f8f8f8f8,0xfa00fa00fa00fa00,0xfa0afa0afa0afa0a,0xfa32fa32fa32fa32,0xfa50fa50fa50fa50])))) (.branch 19 (.branch 9 (.branch 4 (.leaf [0xfaaafaaafaaafaaa,0xfabafabafabafaba,0xfaf0faf0faf0faf0,0xfafafafaaaaaaaaa]) (.leaf [0xfafafafafafafafa,0xfc00fc00fc00fc00,0xfc54fc54fc54fc54,0xfcf0fcf0fcf0fcf0,0xfcfcfcfccccccccc])) (.branch 5 (.leaf [0xfcfcfcfcfcfcfcfc,0xfeaafeaafeaafeaa,0xfefefefefefefefe,0xff00ff0000000000,0xff00ff00ff00ff00]) (.leaf [0xff0aff0aff0aff0a,0xff0cff0cff0cff0c,0xff22ff22ff22ff22,0xff30ff30ff30ff30,0xff44ff44ff44ff44]))) (.branch 9 (.branch 4 (.leaf [0xff50ff50ff50ff50,0xff70ff70ff70ff70,0xff88ff88ff88ff88,0xffa0ffa0ffa0ffa0]) (.leaf [0xffaaffaaffaaffaa,0xffb0ffb0ffb0ffb0,0xffc0ffc0ffc0ffc0,0xffccffccffccffcc,0xfff0fff0fff0fff0])) (.branch 5 (.leaf [0xfff4fff4fff4fff4,0xfff8fff8fff8fff8,0xfffafffafffafffa,0xfffcfffcfffcfffc,0xffff0000ffff0000]) (.leaf [0xffffaaaaffffaaaa,0xfffff0f0fffff0f0,0xffffff00ffffff00,0xffffffff00000000,0xffffffff44440000])))))))
def n0T := 0x1a1a1a1a1a1a1a1a
def n0R : List Nat := [0,1,2]
def n0E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n0B : Bp n0T n0R n0E := by decide +kernel
def n0Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : GoodSlices n0R n0T n0Z :=
  zNil
def n0C := (BC [])
def n0X := cutIndex n0Z n0C
def n0t : Tabs := (n0C.flatten.map (mkCut true n0Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 3 5 n0X := mkDagCfgOf n0B n0tp (cutIndex_flat _ _) (by decide +kernel)
def n0w : Code := (J (J (V 152) (J (J (V 236) (V 302)) (V 301))) (J (V 243) (J (J (V 317) (J (V 63) (V 87))) (J (J (V 166) (V 184)) (J (V 198) (V 224))))))
def n0d1 := F Wd 301 (Y n0w 317 512 [0x2ff1c])
def n0x1 := (B n0d1)
def n0d2 := F Wd 301 (Y n0w 317 512 [0xa54dcc9bc8b])
def n0x2 := (B n0d2)
def n0d3 := F Wd 301 ((U 256 64 [0xf3c698]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 4 := by
  have f1 := S n0cfg (nx := B []) (nl := 0) (Z n0T 0) rfl rfl
  have q1 : L n0T 1 n0d1 := (f1 n0d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n0d1.length := by decide +kernel
  have f2 := S n0cfg (nx := n0x1) q1 e1 rfl
  have q2 : L n0T 2 n0d2 := (f2 n0d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 4 = n0d2.length := by decide +kernel
  have f3 := S n0cfg (nx := n0x2) q2 e2 rfl
  have q3 : L n0T 3 n0d3 := (f3 n0d3 (U 4 256 [0x27]) (by decide +kernel))
  exact lowSearch n0B q3 (by decide +kernel)
def n1T := 0x1aa01aa01aa01aa
def n1R : List Nat := [0,1,2,3]
def n1E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n1B : Bp n1T n1R n1E := by decide +kernel
def n1z0 : List SliceD := [(0x3333,4,[0,2,3],false)]
def n1Z : List SliceD := n1z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : GoodSlices n1R n1T n1Z :=
  (show GoodSlices n1R n1T n1z0 from zCons (mkMap (m := 0x6402) n0B n0L (by decide +kernel)) (zNil))
def n1C := (BC (C 5 2097152 24 [0x1000478002240008e0004200000]))
def n1X := cutIndex n1Z n1C
def n1t : Tabs := (n1C.flatten.map (mkCut true n1Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 5 5 11 n1X := mkDagCfgOf n1B n1tp (cutIndex_flat _ _) (by decide +kernel)
def n1w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n1d4 := F Wd 301 (Y n1w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 5 := by
  have f4 := S n1cfg (nx := B []) (nl := 0) (Z n1T 3) rfl rfl
  have q4 : L n1T 4 n1d4 := (f4 n1d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact lowSearch n1B q4 (by decide +kernel)
def n2T := 0x2e2e2e2e2e2e2e2e
def n2R : List Nat := [0,1,2]
def n2E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n2B : Bp n2T n2R n2E := by decide +kernel
def n2Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : GoodSlices n2R n2T n2Z :=
  zNil
def n2C := (BC [])
def n2X := cutIndex n2Z n2C
def n2t : Tabs := (n2C.flatten.map (mkCut true n2Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 0 4 4 n2X := mkDagCfgOf n2B n2tp (cutIndex_flat _ _) (by decide +kernel)
def n2d2 := F Wd 301 ((U 256 64 [0xf3c698]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 3 := by
  have f2 := S n2cfg (nx := B []) (nl := 0) (Z n2T 1) rfl rfl
  have q2 : L n2T 2 n2d2 := (f2 n2d2 (U 2 512 []) (by decide +kernel))
  exact lowSearch n2B q2 (by decide +kernel)
def n3T := 0x2ee02ee02ee02ee
def n3R : List Nat := [0,1,2,3]
def n3E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n3B : Bp n3T n3R n3E := by decide +kernel
def n3Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : GoodSlices n3R n3T n3Z :=
  zNil
def n3C := (BC [])
def n3X := cutIndex n3Z n3C
def n3t : Tabs := (n3C.flatten.map (mkCut true n3Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 0 7 9 n3X := mkDagCfgOf n3B n3tp (cutIndex_flat _ _) (by decide +kernel)
def n3w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n3d3 := F Wd 301 (Y n3w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 4 := by
  have f3 := S n3cfg (nx := B []) (nl := 0) (Z n3T 2) rfl rfl
  have q3 : L n3T 3 n3d3 := (f3 n3d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n3B q3 (by decide +kernel)
def n4T := 0x606060606060606
def n4R : List Nat := [0,1,2]
def n4E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n4B : Bp n4T n4R n4E := by decide +kernel
def n4Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : GoodSlices n4R n4T n4Z :=
  zNil
def n4C := (BC [])
def n4X := cutIndex n4Z n4C
def n4t : Tabs := (n4C.flatten.map (mkCut true n4Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 0 2 6 n4X := mkDagCfgOf n4B n4tp (cutIndex_flat _ _) (by decide +kernel)
def n4w : Code := (J (J (J (V 317) (V 26)) (J (V 152) (V 198))) (J (J (V 272) (V 301)) (J (J (V 32) (V 267)) (V 243))))
def n4d1 := F Wd 301 (Y n4w 317 512 [0x26e9c])
def n4x1 := (B n4d1)
def n4d2 := F Wd 301 (Y n4w 317 512 [0x27abf4])
def n4x2 := (B n4d2)
def n4d3 := F Wd 301 ((U 256 64 [0xf3c698]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 4 := by
  have f1 := S n4cfg (nx := B []) (nl := 0) (Z n4T 0) rfl rfl
  have q1 : L n4T 1 n4d1 := (f1 n4d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n4d1.length := by decide +kernel
  have f2 := S n4cfg (nx := n4x1) q1 e1 rfl
  have q2 : L n4T 2 n4d2 := (f2 n4d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n4d2.length := by decide +kernel
  have f3 := S n4cfg (nx := n4x2) q2 e2 rfl
  have q3 : L n4T 3 n4d3 := (f3 n4d3 (U 4 256 [0x93]) (by decide +kernel))
  exact lowSearch n4B q3 (by decide +kernel)
def n5T := 0x1e1e1e1e1e1e1e1e
def n5R : List Nat := [0,1,2]
def n5E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n5B : Bp n5T n5R n5E := by decide +kernel
def n5Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : GoodSlices n5R n5T n5Z :=
  zNil
def n5C := (BC [])
def n5X := cutIndex n5Z n5C
def n5t : Tabs := (n5C.flatten.map (mkCut true n5Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 0 4 4 n5X := mkDagCfgOf n5B n5tp (cutIndex_flat _ _) (by decide +kernel)
def n5w : Code := (J (J (V 236) (J (V 152) (V 198))) (J (J (V 301) (J (V 58) (V 317))) (V 243)))
def n5d1 := F Wd 301 ((U 256 64 [0xf3ec]).take 2)
def n5x1 := (B n5d1)
def n5d2 := F Wd 301 (Y n5w 317 512 [0x70e23e5])
def n5x2 := (B n5d2)
def n5d3 := F Wd 301 ((U 256 64 [0xf3c698]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 4 := by
  have f1 := S n5cfg (nx := B []) (nl := 0) (Z n5T 0) rfl rfl
  have q1 : L n5T 1 n5d1 := (f1 n5d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n5d1.length := by decide +kernel
  have f2 := S n5cfg (nx := n5x1) q1 e1 rfl
  have q2 : L n5T 2 n5d2 := (f2 n5d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n5d2.length := by decide +kernel
  have f3 := S n5cfg (nx := n5x2) q2 e2 rfl
  have q3 : L n5T 3 n5d3 := (f3 n5d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact lowSearch n5B q3 (by decide +kernel)
def n6T := 0x25e025e025e025e
def n6R : List Nat := [0,1,2,3]
def n6E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n6B : Bp n6T n6R n6E := by decide +kernel
def n6z0 : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true),(0x9999,4,[0,2,3],false),(0xcc33,4,[0,2,1],false)]
def n6Z : List SliceD := n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : GoodSlices n6R n6T n6Z :=
  (show GoodSlices n6R n6T n6z0 from zCons (mkMap (m := 0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x247) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x6462) n4B n4L (by decide +kernel)) (zNil))))))
def n6C := (BC (C 6 33554432 20 [0x20000009000214000003000000000000400000]))
def n6X := cutIndex n6Z n6C
def n6t : Tabs := (n6C.flatten.map (mkCut true n6Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 6 6 10 n6X := mkDagCfgOf n6B n6tp (cutIndex_flat _ _) (by decide +kernel)
def n6w : Code := (J (J (V 276) (J (V 198) (V 272))) (J (J (J (V 26) (V 301)) (J (J (V 21) (V 267)) (J (V 302) (V 317)))) (J (V 152) (V 243))))
def n6h : Code := (J (J (J (V 5) (J (V 2) (V 4))) (V 1)) (J (V 0) (J (V 3) (V 6))))
def n6d3 := F Wd 301 (Y n6w 317 512 [0x4cc67765])
def n6x3 := (B n6d3)
def n6d4 := F Wd 301 (Y n6w 317 512 [0x137695e9c9d31])
def n6x4 := (B n6d4)
def n6d5 := F Wd 301 (Y n6w 317 512 [0x9d3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 6 := by
  have f3 := S n6cfg (nx := B []) (nl := 0) (Z n6T 2) rfl rfl
  have q3 : L n6T 3 n6d3 := (f3 n6d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n6d3.length := by decide +kernel
  have f4 := S n6cfg (nx := n6x3) q3 e3 rfl
  have q4 : L n6T 4 n6d4 := (f4 n6d4 (U 8 170 [0x68211c7]) (by decide +kernel))
  have e4 : 3 = n6d4.length := by decide +kernel
  have f5 := S n6cfg (nx := n6x4) q4 e4 rfl
  have q5 : L n6T 5 n6d5 := (f5 n6d5 (Y n6h 6 16 [0xb5a05351e5b6d6efd44a]) (by decide +kernel))
  exact lowSearch n6B q5 (by decide +kernel)
def n7T := 0x24e024e024e024e
def n7R : List Nat := [0,1,2,3]
def n7E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n7B : Bp n7T n7R n7E := by decide +kernel
def n7z0 : List SliceD := [(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n7Z : List SliceD := n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : GoodSlices n7R n7T n7Z :=
  (show GoodSlices n7R n7T n7z0 from zCons (mkMap (m := 0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x624) n2B n2L (by decide +kernel)) (zNil)))
def n7C := (BC (C 2 8388608 22 [0x200000000000]))
def n7X := cutIndex n7Z n7C
def n7t : Tabs := (n7C.flatten.map (mkCut true n7Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 2 5 11 n7X := mkDagCfgOf n7B n7tp (cutIndex_flat _ _) (by decide +kernel)
def n7w : Code := (J (J (V 198) (V 243)) (J (J (V 13) (V 276)) (J (V 317) (V 152))))
def n7d3 := F Wd 301 (Y n7w 317 256 [0x639])
def n7x3 := (B n7d3)
def n7d4 := F Wd 301 (Y n7w 317 512 [0x6c7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 5 := by
  have f3 := S n7cfg (nx := B []) (nl := 0) (Z n7T 2) rfl rfl
  have q3 : L n7T 3 n7d3 := (f3 n7d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n7d3.length := by decide +kernel
  have f4 := S n7cfg (nx := n7x3) q3 e3 rfl
  have q4 : L n7T 4 n7d4 := (f4 n7d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact lowSearch n7B q4 (by decide +kernel)
def n8T := 0x3ee03ee03ee03ee
def n8R : List Nat := [0,1,2,3]
def n8E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n8B : Bp n8T n8R n8E := by decide +kernel
def n8z0 : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n8Z : List SliceD := n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : GoodSlices n8R n8T n8Z :=
  (show GoodSlices n8R n8T n8z0 from zCons (mkMap (m := 0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x4602) n2B n2L (by decide +kernel)) (zNil)))
def n8C := (BC (C 4 8388608 22 [0x20008e40011000000400000]))
def n8X := cutIndex n8Z n8C
def n8t : Tabs := (n8C.flatten.map (mkCut true n8Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 4 8 8 n8X := mkDagCfgOf n8B n8tp (cutIndex_flat _ _) (by decide +kernel)
def n8w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n8d4 := F Wd 301 (Y n8w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 5 := by
  have f4 := S n8cfg (nx := B []) (nl := 0) (Z n8T 3) rfl rfl
  have q4 : L n8T 4 n8d4 := (f4 n8d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact lowSearch n8B q4 (by decide +kernel)
def n9T := 0x2e002e002e002e
def n9R : List Nat := [0,1,2,3]
def n9E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n9B : Bp n9T n9R n9E := by decide +kernel
def n9Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : GoodSlices n9R n9T n9Z :=
  zNil
def n9C := (BC [])
def n9X := cutIndex n9Z n9C
def n9t : Tabs := (n9C.flatten.map (mkCut true n9Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 0 4 12 n9X := mkDagCfgOf n9B n9tp (cutIndex_flat _ _) (by decide +kernel)
def n9w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n9d3 := F Wd 301 (Y n9w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 4 := by
  have f3 := S n9cfg (nx := B []) (nl := 0) (Z n9T 2) rfl rfl
  have q3 : L n9T 3 n9d3 := (f3 n9d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n9B q3 (by decide +kernel)
def n10T := 0x2ce02ce02ce02ce
def n10R : List Nat := [0,1,2,3]
def n10E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n10B : Bp n10T n10R n10E := by decide +kernel
def n10z0 : List SliceD := [(0xaaaa,3,[2,1,3],false)]
def n10Z : List SliceD := n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : GoodSlices n10R n10T n10Z :=
  (show GoodSlices n10R n10T n10z0 from zCons (mkMap (m := 0x6341) n2B n2L (by decide +kernel)) (zNil))
def n10C := (BC (C 1 2 512 [0x0]))
def n10X := cutIndex n10Z n10C
def n10t : Tabs := (n10C.flatten.map (mkCut true n10Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 1 6 10 n10X := mkDagCfgOf n10B n10tp (cutIndex_flat _ _) (by decide +kernel)
def n10w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n10d3 := F Wd 301 (Y n10w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 4 := by
  have f3 := S n10cfg (nx := B []) (nl := 0) (Z n10T 2) rfl rfl
  have q3 : L n10T 3 n10d3 := (f3 n10d3 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n10B q3 (by decide +kernel)
def n11T := 0x1ee01ee01ee01ee
def n11R : List Nat := [0,1,2,3]
def n11E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n11B : Bp n11T n11R n11E := by decide +kernel
def n11z0 : List SliceD := [(0x5555,4,[1,2,3],false)]
def n11Z : List SliceD := n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : GoodSlices n11R n11T n11Z :=
  (show GoodSlices n11R n11T n11z0 from zCons (mkMap (m := 0x6420) n0B n0L (by decide +kernel)) (zNil))
def n11C := (BC (C 5 2097152 24 [0x1000478002240008e0004200000]))
def n11X := cutIndex n11Z n11C
def n11t : Tabs := (n11C.flatten.map (mkCut true n11Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 5 7 9 n11X := mkDagCfgOf n11B n11tp (cutIndex_flat _ _) (by decide +kernel)
def n11w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n11d4 := F Wd 301 (Y n11w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 5 := by
  have f4 := S n11cfg (nx := B []) (nl := 0) (Z n11T 3) rfl rfl
  have q4 : L n11T 4 n11d4 := (f4 n11d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact lowSearch n11B q4 (by decide +kernel)
def n12T := 0x1818181818181818
def n12R : List Nat := [0,1,2]
def n12E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n12B : Bp n12T n12R n12E := by decide +kernel
def n12Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : GoodSlices n12R n12T n12Z :=
  zNil
def n12C := (BC [])
def n12X := cutIndex n12Z n12C
def n12t : Tabs := (n12C.flatten.map (mkCut true n12Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 0 2 6 n12X := mkDagCfgOf n12B n12tp (cutIndex_flat _ _) (by decide +kernel)
def n12w : Code := (J (J (V 243) (J (J (J (V 267) (V 303)) (J (V 317) (V 26))) (J (J (V 125) (V 236)) (J (V 302) (J (V 58) (V 60)))))) (J (J (J (J (J (V 63) (V 66)) (J (V 97) (V 138))) (J (J (V 144) (V 166)) (J (V 228) (V 247)))) (V 152)) (J (V 301) (V 198))))
def n12d2 := F Wd 301 (Y n12w 317 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n12x2 := (B n12d2)
def n12d3 := F Wd 301 (Y n12w 317 512 [0x11122deb3dc59e999e82cf5e67ba])
def n12x3 := (B n12d3)
def n12d4 := F Wd 301 ((U 256 64 [0xf3c698]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 5 := by
  have f2 := S n12cfg (nx := B []) (nl := 0) (Z n12T 1) rfl rfl
  have q2 : L n12T 2 n12d2 := (f2 n12d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n12d2.length := by decide +kernel
  have f3 := S n12cfg (nx := n12x2) q2 e2 rfl
  have q3 : L n12T 3 n12d3 := (f3 n12d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n12d3.length := by decide +kernel
  have f4 := S n12cfg (nx := n12x3) q3 e3 rfl
  have q4 : L n12T 4 n12d4 := (f4 n12d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact lowSearch n12B q4 (by decide +kernel)
def n13T := 0x18a018a018a018a
def n13R : List Nat := [0,1,2,3]
def n13E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem n13B : Bp n13T n13R n13E := by decide +kernel
def n13z0 : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,5,[0,1,3],false)]
def n13Z : List SliceD := n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : GoodSlices n13R n13T n13Z :=
  (show GoodSlices n13R n13T n13z0 from zCons (mkMap (m := 0x4602) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6242) n12B n12L (by decide +kernel)) (zNil)))))
def n13C := (BC (C 5 16777216 21 [0xd00043c00000800000400000000000]))
def n13X := cutIndex n13Z n13C
def n13t : Tabs := (n13C.flatten.map (mkCut true n13Z),[],[[]],[1,3,7,8],[0,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 5 4 12 n13X := mkDagCfgOf n13B n13tp (cutIndex_flat _ _) (by decide +kernel)
def n13w : Code := (J (J (V 243) (J (V 301) (J (V 10) (V 101)))) (J (J (J (J (V 72) (V 145)) (J (V 286) (V 317))) (V 152)) (J (V 198) (V 276))))
def n13h : Code := (J (V 0) (J (V 1) (J (J (V 4) (J (V 2) (V 3))) (V 5))))
def n13d3 := F Wd 301 (Y n13w 317 512 [0x3ca143e6])
def n13x3 := (B n13d3)
def n13d4 := F Wd 301 (Y n13w 317 512 [0xa78eae3b15c77971d6])
def n13x4 := (B n13d4)
def n13d5 := F Wd 301 (Y n13w 317 512 [0xf1d])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 6 := by
  have f3 := S n13cfg (nx := B []) (nl := 0) (Z n13T 2) rfl rfl
  have q3 : L n13T 3 n13d3 := (f3 n13d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n13d3.length := by decide +kernel
  have f4 := S n13cfg (nx := n13x3) q3 e3 rfl
  have q4 : L n13T 4 n13d4 := (f4 n13d4 (U 8 170 [0x21c0b0ad]) (by decide +kernel))
  have e4 : 4 = n13d4.length := by decide +kernel
  have f5 := S n13cfg (nx := n13x4) q4 e4 rfl
  have q5 : L n13T 5 n13d5 := (f5 n13d5 (Y n13h 5 16 [0x554006ebe3bf550]) (by decide +kernel))
  exact lowSearch n13B q5 (by decide +kernel)
def n14T := 0x1ac01ac01ac01ac
def n14R : List Nat := [0,1,2,3]
def n14E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n14B : Bp n14T n14R n14E := by decide +kernel
def n14z0 : List SliceD := [(0x5555,4,[1,3,2],false),(0x3333,5,[0,2,3],false),(0xf0f,4,[1,0,3],false),(0xff,3,[1,2,0],false),(0x9999,4,[0,2,3],false)]
def n14Z : List SliceD := n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : GoodSlices n14R n14T n14Z :=
  (show GoodSlices n14R n14T n14z0 from zCons (mkMap (m := 0x4620) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x6402) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x6024) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x427) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n0B n0L (by decide +kernel)) (zNil))))))
def n14C := (IC 16 (BC (C 16 33554432 20 [0x1022a094000892000425000433033a0940010420008b000000480023c400084a000424000004000003000000000000100041])) (BC (C 5 8388608 22 [0x100046c0c68b40011680023a04145])))
def n14X := cutIndex n14Z n14C
def n14t : Tabs := (n14C.flatten.map (mkCut true n14Z),[],[[]],[2,3,5,7,8],[0,1,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 21 5 11 n14X := mkDagCfgOf n14B n14tp (cutIndex_flat _ _) (by decide +kernel)
def n14w : Code := (J (J (J (J (J (J (J (V 39) (V 42)) (J (V 103) (V 161))) (J (J (V 273) (V 274)) (J (V 294) (V 317)))) (V 290)) (V 301)) (J (V 243) (J (V 302) (V 198)))) (J (J (V 272) (J (J (V 267) (J (V 21) (V 268))) (J (J (V 305) (V 102)) (J (V 286) (V 304))))) (J (J (J (J (J (V 20) (V 24)) (J (V 100) (V 101))) (J (J (V 149) (V 255)) (J (V 293) (V 303)))) (V 152)) (V 276))))
def n14h : Code := (J (J (J (J (J (J (J (V 11) (V 13)) (J (V 14) (V 16))) (J (J (V 19) (V 20)) (V 5))) (J (V 9) (V 15))) (J (V 0) (V 7))) (J (V 1) (V 2))) (J (V 21) (J (J (J (J (V 10) (V 18)) (J (J (V 6) (V 8)) (J (V 12) (V 17)))) (V 4)) (V 3))))
def n14d2 := F Wd 301 (Y n14w 317 512 [0x275b61b55])
def n14x2 := (B n14d2)
def n14d3 := F Wd 301 (Y n14w 317 512 [0xbbc967205467cb41d5b9a77239273948247bcb7376ce4a8e41b6570d59cd83])
def n14x3 := (B n14d3)
def n14d4 := F Wd 301 (Y n14w 317 512 [0xbbcaba472dc95981aeff7d03cf9d53472f367fdf4d7375d82e475c4e41bd7375d76ce55e39cab473aeb8139570e72ad59d7583])
def n14x4 := (B n14d4)
def n14d5 := F Wd 301 (Y n14w 317 512 [0x3ca6835dfef2aeb9d75e39d7580])
def n14x5 := (B n14d5)
def n14d6 := F Wd 301 ((U 512 56 [0x8a3cd8c98]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 7 := by
  have f2 := S n14cfg (nx := B []) (nl := 0) (Z n14T 1) rfl rfl
  have q2 : L n14T 2 n14d2 := (f2 n14d2 (U 16 128 [0xf]) (by decide +kernel))
  have e2 : 2 = n14d2.length := by decide +kernel
  have f3 := S n14cfg (nx := n14x2) q2 e2 rfl
  have q3 : L n14T 3 n14d3 := (f3 n14d3 (U 32 102 [0x3d9e73d6cf3c1f5]) (by decide +kernel))
  have e3 : 14 = n14d3.length := by decide +kernel
  have f4 := S n14cfg (nx := n14x3) q3 e3 rfl
  have q4 : L n14T 4 n14d4 := (f4 n14d4 (U 64 85 [0x28830c41177da6d981d3cf5601800226000c045c00382238d7c31008422601de1c27476c11c76874c91d92491c37981802d64965c40d5]) (by decide +kernel))
  have e4 : 21 = n14d4.length := by decide +kernel
  have f5 := S n14cfg (nx := n14x4) q4 e4 rfl
  have q5 : L n14T 5 n14d5 := (f5 n14d5 (Y n14h 21 64 [0x14ff6df78ee3bfe87c6e2eadaa153ca423c4a4c3e17874c3b0e576cb254a83cab0bbc4a5853c2ff9df82a5eba499b4e5b62dbe81d799e5b7dbfa1b6faf73cb3ee,0x575666637ff43fdfed292a8ca9229fa4ef]) (by decide +kernel))
  have e5 : 6 = n14d5.length := by decide +kernel
  have f6 := S n14cfg (nx := n14x5) q5 e5 rfl
  have q6 : L n14T 6 n14d6 := (f6 n14d6 (U 32 102 [0x2a3c8c842106426883b0701186e120481]) (by decide +kernel))
  exact lowSearch n14B q6 (by decide +kernel)
def n15T := 0x3ce03ce03ce03ce
def n15R : List Nat := [0,1,2,3]
def n15E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n15B : Bp n15T n15R n15E := by decide +kernel
def n15z0 : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n15Z : List SliceD := n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : GoodSlices n15R n15T n15Z :=
  (show GoodSlices n15R n15T n15z0 from zCons (mkMap (m := 0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6341) n2B n2L (by decide +kernel)) (zNil)))
def n15C := (BC (C 4 8388608 22 [0x20004640008400000400000]))
def n15X := cutIndex n15Z n15C
def n15t : Tabs := (n15C.flatten.map (mkCut true n15Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 4 7 9 n15X := mkDagCfgOf n15B n15tp (cutIndex_flat _ _) (by decide +kernel)
def n15w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n15d4 := F Wd 301 (Y n15w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 5 := by
  have f4 := S n15cfg (nx := B []) (nl := 0) (Z n15T 3) rfl rfl
  have q4 : L n15T 4 n15d4 := (f4 n15d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact lowSearch n15B q4 (by decide +kernel)
def n16T := 0x3da03da03da03da
def n16R : List Nat := [0,1,2,3]
def n16E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem n16B : Bp n16T n16R n16E := by decide +kernel
def n16z0 : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0xff,4,[0,1,2],true),(0xa5a5,5,[0,1,3],false),(0xc3c3,4,[3,0,1],true),(0xcc33,4,[0,2,1],false)]
def n16Z : List SliceD := n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : GoodSlices n16R n16T n16Z :=
  (show GoodSlices n16R n16T n16z0 from zCons (mkMap (m := 0x6240) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6341) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x4602) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x4062) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x643) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6242) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x2774) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6462) n4B n4L (by decide +kernel)) (zNil)))))))))
def n16C := (IC 16 (BC (C 16 33554432 20 [0x800227400106200041100047880011040011d200043400000080010f0000030000008000008000003000000000000400000])) (BC (C 2 33554432 20 [0x2a00042900022])))
def n16X := cutIndex n16Z n16C
def n16t : Tabs := (n16C.flatten.map (mkCut true n16Z),[],[[]],[1,3,4,6,7,8,9],[0,2,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 18 7 9 n16X := mkDagCfgOf n16B n16tp (cutIndex_flat _ _) (by decide +kernel)
def n16w : Code := (J (J (V 276) (J (J (J (V 290) (J (J (V 294) (V 317)) (V 63))) (V 286)) (V 198))) (J (J (J (J (V 303) (J (V 72) (V 267))) (J (V 272) (J (V 304) (V 305)))) (J (V 152) (J (V 302) (J (J (V 10) (V 17)) (J (V 21) (V 42)))))) (J (V 243) (J (J (J (J (V 280) (V 289)) (J (J (V 16) (V 20)) (J (V 38) (V 43)))) (J (J (J (V 66) (V 73)) (J (V 194) (V 195))) (J (J (V 200) (V 236)) (J (V 240) (V 279))))) (V 301)))))
def n16h : Code := (J (J (J (J (V 4) (J (J (V 7) (V 11)) (V 12))) (V 2)) (V 0)) (J (J (J (J (J (J (V 14) (V 16)) (J (J (V 8) (V 13)) (J (V 15) (V 17)))) (V 6)) (J (J (V 5) (V 10)) (V 9))) (V 3)) (J (V 1) (V 18))))
def n16d3 := F Wd 301 (Y n16w 317 512 [0x341defaf768f8d1fbf4f3d])
def n16x3 := (B n16d3)
def n16d4 := F Wd 301 (Y n16w 317 512 [0x42271092e438c2337cd10f5d7c5c8c23cb2ff436d0f34611e547c7945fe879a21931cb978f2f3fd0f34797ef8f2b3f8f2bdf1e5a7f1396ef8f293f8979a3d91d,0x684b6d0ddf7d0d5fe3896d109])
def n16x4 := (B n16d4)
def n16d5 := F Wd 301 (Y n16w 317 512 [0x343de2e63f343225931611dbe5f1e5cbc796ef8f1d])
def n16x5 := (B n16d5)
def n16d6 := F Wd 301 ((U 512 56 [0x8a3cd8c98]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 7 := by
  have f3 := S n16cfg (nx := B []) (nl := 0) (Z n16T 2) rfl rfl
  have q3 : L n16T 3 n16d3 := (f3 n16d3 (U 16 128 [0xe]) (by decide +kernel))
  have e3 : 4 = n16d3.length := by decide +kernel
  have f4 := S n16cfg (nx := n16x3) q3 e3 rfl
  have q4 : L n16T 4 n16d4 := (f4 n16d4 (U 32 102 [0x4869001e04b9a9488613b1956198c02a60025744a5630a80a02d4a02d41030752cc1200401]) (by decide +kernel))
  have e4 : 31 = n16d4.length := by decide +kernel
  have f5 := S n16cfg (nx := n16x4) q4 e4 rfl
  have q5 : L n16T 5 n16d5 := (f5 n16d5 (Y n16h 18 64 [0x92485be484c04fe1e73e1af9044b7acdff40e7afbaaa4e94f598f49b9d54e8efc6213225def1cf653e4811d4b248afb6c90251e3a96db6da97829f835b6db6db,0x5b6d7abfdb6c7e2f577cdcdb6bdf387cc96d964be6f278d5c27e0efb3ce76c62df957918c63685be73b66cfa90fa0f41066d4dce9ce738afeaf55f67]) (by decide +kernel))
  have e5 : 10 = n16d5.length := by decide +kernel
  have f6 := S n16cfg (nx := n16x5) q5 e5 rfl
  have q6 : L n16T 6 n16d6 := (f6 n16d6 (U 32 102 [0x73d0c64c8e84b90720ef01406c1206a1]) (by decide +kernel))
  exact lowSearch n16B q6 (by decide +kernel)
def n17T := 0x3d8fa0003d8fa
def n17R : List Nat := [0,1,2,3,4]
def n17E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,0,16)]
theorem n17B : Bp n17T n17R n17E := by decide +kernel
def n17z0 : List SliceD := [(0x55555555,5,[2,1,3,4],false),(0xaaaaaaaa,4,[3,1,2,4],false),(0x33333333,6,[2,0,4,3],false),(0xf0f0f0f,5,[1,4,3,0],false),(0xff00ff,5,[0,2,1,4],false),(0xff00ff00,4,[2,0,1,4],false),(0xffff,4,[3,0,1,2],true),(0x11111111,4,[2,3,4],false)]
def n17z1 : List SliceD := [(0xa0a0a0a,3,[3,1,4],false),(0xaa55aa55,7,[1,2,0,4],false),(0x550055,4,[2,1,4],false),(0x330033,4,[4,0,2],true),(0x3333,3,[2,0,3],false),(0xf00ff00f,7,[0,1,2,4],false),(0xf000f,3,[0,4,1],false),(0xff00,3,[2,0,1],false)]
def n17Z : List SliceD := (n17z0 ++ n17z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : GoodSlices n17R n17T n17Z :=
  (zAppend (show GoodSlices n17R n17T n17z0 from zCons (mkMap (m := 0x86240) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x83641) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x68204) n6B n6L (by decide +kernel)) (zCons (mkMap (m := 0x56039) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x80462) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x81274) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x2865) n10B n10L (by decide +kernel)) (zCons (mkMap (m := 0x64200) n0B n0L (by decide +kernel)) (zNil))))))))) (show GoodSlices n17R n17T n17z1 from zCons (mkMap (m := 0x63041) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x86426) n14B n14L (by decide +kernel)) (zCons (mkMap (m := 0x60240) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x20704) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6204) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x86642) n16B n16L (by decide +kernel)) (zCons (mkMap (m := 0x40062) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x1274) n2B n2L (by decide +kernel)) (zNil))))))))))
def n17C := (IC 16 (BC (C 16 67108864 19 [0x40019e900047f000001100061a0000010000007000000c000000000000900045e000002000000c0000014000006000000400000])) (BC (C 14 67108864 19 [0xd4001a750006b640010910006b2400107400000b000000800000340019d10006294001a6d000212823d1650006b])))
def n17X := cutIndex n17Z n17C
def n17t : Tabs := (n17C.flatten.map (mkCut true n17Z),[],[[]],[1,3,4,5,6,7,11,12,14,15,16,17],[0,2,8,9,10,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 30 12 20 n17X := mkDagCfgOf n17B n17tp (cutIndex_flat _ _) (by decide +kernel)
def n17w : Code := (J (J (J (J (J (V 44) (V 74)) (V 296)) (V 198)) (J (V 301) (J (J (V 297) (J (V 2) (V 4))) (J (J (V 267) (V 306)) (J (J (V 8) (V 22)) (J (V 23) (V 68))))))) (J (J (V 276) (V 243)) (J (J (J (J (J (V 75) (V 105)) (J (V 162) (V 298))) (J (J (V 302) (V 303)) (J (V 304) (V 317)))) (V 152)) (V 295))))
def n17h : Code := (J (J (V 0) (J (V 2) (V 1))) (J (J (J (V 13) (J (V 10) (J (J (J (V 27) (V 28)) (J (V 29) (V 11))) (V 6)))) (J (V 30) (V 4))) (J (J (J (J (V 5) (J (V 12) (J (V 15) (V 17)))) (J (J (J (V 19) (V 21)) (J (V 23) (V 26))) (V 8))) (V 3)) (J (V 7) (J (V 9) (J (J (J (J (V 14) (V 16)) (J (V 18) (V 24))) (V 20)) (J (V 22) (V 25))))))))
def n17d4 := F Wd 301 (Y n17w 317 512 [0x18f61f947b4fdb81e465836])
def n17x4 := (B n17d4)
def n17d5 := F Wd 301 (Y n17w 317 512 [0x1347362e6c46b9b60d47349f36e0b93a58147b1f2e6cbd91b9b16])
def n17x5 := (B n17d5)
def n17d6 := F Wd 301 (Y n17w 317 512 [0xc7362c771ae8e59f27596b9b2e1ae6cb02e6cbbcb9b16])
def n17x6 := (B n17d6)
def n17d7 := F Wd 301 (Y n17w 317 512 [0x1e6cb])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 8 := by
  have f4 := S n17cfg (nx := B []) (nl := 0) (Z n17T 3) rfl rfl
  have q4 : L n17T 4 n17d4 := (f4 n17d4 (U 32 102 [0x232]) (by decide +kernel))
  have e4 : 4 = n17d4.length := by decide +kernel
  have f5 := S n17cfg (nx := n17x4) q4 e4 rfl
  have q5 : L n17T 5 n17d5 := (f5 n17d5 (Y n17h 30 64 [0x6ef0008674d08ad318c342e058558cd1f50fd8f2b82008f1bca3e]) (by decide +kernel))
  have e5 : 9 = n17d5.length := by decide +kernel
  have f6 := S n17cfg (nx := n17x5) q5 e5 rfl
  have q6 : L n17T 6 n17d6 := (f6 n17d6 (Y n17h 30 64 [0x81a397780c06234d2cb390dbb5ded9c2bb0696cf5ebcef8954db24ad6c93925a9655ab4ee81312c23b49bcbaf88dfd779f7ede37276fbe5def88df777777b77b,0x10d24b2994b52a454a693d5a508711dd41a0f6dbb447fdffbffff3fe38ef2cca3c7c40903d0d894783cb7bc07730088cd3472c7d4c2038577764d7bde17af700c,0x5dde05101347847686ed99723d1d8d790e6f5dee51df237b7cea]) (by decide +kernel))
  have e6 : 9 = n17d6.length := by decide +kernel
  have f7 := S n17cfg (nx := n17x6) q6 e6 rfl
  have q7 : L n17T 7 n17d7 := (f7 n17d7 (U 64 85 [0x7ca94a80890828860a58958958a2565ca20958885e1e68c72872ca207887247247]) (by decide +kernel))
  exact lowSearch n17B q7 (by decide +kernel)
def n18T := 0x246024602460246
def n18R : List Nat := [0,1,2,3]
def n18E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n18B : Bp n18T n18R n18E := by decide +kernel
def n18z0 : List SliceD := [(0xf0f,4,[0,3,1],false)]
def n18Z : List SliceD := n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : GoodSlices n18R n18T n18Z :=
  (show GoodSlices n18R n18T n18z0 from zCons (mkMap (m := 0x4062) n0B n0L (by decide +kernel)) (zNil))
def n18C := (BC (C 5 2097152 24 [0x1000478002240008e0004200000]))
def n18X := cutIndex n18Z n18C
def n18t : Tabs := (n18C.flatten.map (mkCut true n18Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 5 4 12 n18X := mkDagCfgOf n18B n18tp (cutIndex_flat _ _) (by decide +kernel)
def n18w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n18d4 := F Wd 301 (Y n18w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 5 := by
  have f4 := S n18cfg (nx := B []) (nl := 0) (Z n18T 3) rfl rfl
  have q4 : L n18T 4 n18d4 := (f4 n18d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact lowSearch n18B q4 (by decide +kernel)
def n19T := 0x256025602560256
def n19R : List Nat := [0,1,2,3]
def n19E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n19B : Bp n19T n19R n19E := by decide +kernel
def n19z0 : List SliceD := [(0x3333,4,[0,3,2],false)]
def n19Z : List SliceD := n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : GoodSlices n19R n19T n19Z :=
  (show GoodSlices n19R n19T n19z0 from zCons (mkMap (m := 0x4602) n0B n0L (by decide +kernel)) (zNil))
def n19C := (BC (C 3 2097152 24 [0x20004700021]))
def n19X := cutIndex n19Z n19C
def n19t : Tabs := (n19C.flatten.map (mkCut true n19Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 3 5 11 n19X := mkDagCfgOf n19B n19tp (cutIndex_flat _ _) (by decide +kernel)
def n19w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n19d4 := F Wd 301 (Y n19w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 5 := by
  have f4 := S n19cfg (nx := B []) (nl := 0) (Z n19T 3) rfl rfl
  have q4 : L n19T 4 n19d4 := (f4 n19d4 (U 4 256 [0x2aa4]) (by decide +kernel))
  exact lowSearch n19B q4 (by decide +kernel)
def n20T := 0x3e003e003e003e
def n20R : List Nat := [0,1,2,3]
def n20E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n20B : Bp n20T n20R n20E := by decide +kernel
def n20z0 : List SliceD := [(0x5555,4,[1,2,3],false)]
def n20Z : List SliceD := n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : GoodSlices n20R n20T n20Z :=
  (show GoodSlices n20R n20T n20z0 from zCons (mkMap (m := 0x6420) n4B n4L (by decide +kernel)) (zNil))
def n20C := (BC (C 5 2097152 24 [0x10004680022c0010a0008200000]))
def n20X := cutIndex n20Z n20C
def n20t : Tabs := (n20C.flatten.map (mkCut true n20Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 5 5 11 n20X := mkDagCfgOf n20B n20tp (cutIndex_flat _ _) (by decide +kernel)
def n20w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n20d4 := F Wd 301 (Y n20w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 5 := by
  have f4 := S n20cfg (nx := B []) (nl := 0) (Z n20T 3) rfl rfl
  have q4 : L n20T 4 n20d4 := (f4 n20d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact lowSearch n20B q4 (by decide +kernel)
def n21T := 0xe323e000e323e
def n21R : List Nat := [0,1,2,3,4]
def n21E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,4,20)]
theorem n21B : Bp n21T n21R n21E := by decide +kernel
def n21z0 : List SliceD := [(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,4,3],false)]
def n21Z : List SliceD := n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : GoodSlices n21R n21T n21Z :=
  (show GoodSlices n21R n21T n21z0 from zCons (mkMap (m := 0x86402) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x68042) n3B n3L (by decide +kernel)) (zNil)))
def n21C := (BC (C 2 8388608 22 [0x200000000000]))
def n21X := cutIndex n21Z n21C
def n21t : Tabs := (n21C.flatten.map (mkCut true n21Z),[],[],[1,2,3,4,5,9,12,13,17,18,19],[0,6,7,8,10,11,14,15,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 2 11 21 n21X := mkDagCfgOf n21B n21tp (cutIndex_flat _ _) (by decide +kernel)
def n21w : Code := (J (J (V 295) (V 317)) (J (J (V 152) (V 198)) (J (V 243) (V 276))))
def n21d5 := F Wd 301 (Y n21w 317 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 6 := by
  have f5 := S n21cfg (nx := B []) (nl := 0) (Z n21T 4) rfl rfl
  have q5 : L n21T 5 n21d5 := (f5 n21d5 (U 2 512 [0xcc]) (by decide +kernel))
  exact lowSearch n21B q5 (by decide +kernel)
def n22T := 0x1a001a001a001a
def n22R : List Nat := [0,1,2,3]
def n22E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n22B : Bp n22T n22R n22E := by decide +kernel
def n22z0 : List SliceD := [(0x3333,4,[0,2,3],false)]
def n22Z : List SliceD := n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : GoodSlices n22R n22T n22Z :=
  (show GoodSlices n22R n22T n22z0 from zCons (mkMap (m := 0x6402) n4B n4L (by decide +kernel)) (zNil))
def n22C := (BC (C 5 2097152 24 [0x10004680022c0010a0008200000]))
def n22X := cutIndex n22Z n22C
def n22t : Tabs := (n22C.flatten.map (mkCut true n22Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 5 3 13 n22X := mkDagCfgOf n22B n22tp (cutIndex_flat _ _) (by decide +kernel)
def n22w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n22d4 := F Wd 301 (Y n22w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 5 := by
  have f4 := S n22cfg (nx := B []) (nl := 0) (Z n22T 3) rfl rfl
  have q4 : L n22T 4 n22d4 := (f4 n22d4 (U 8 170 [0x23000440]) (by decide +kernel))
  exact lowSearch n22B q4 (by decide +kernel)
def n23T := 0x2fe02fe02fe02fe
def n23R : List Nat := [0,1,2,3]
def n23E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n23B : Bp n23T n23R n23E := by decide +kernel
def n23z0 : List SliceD := [(0x3333,3,[0,2,3],false)]
def n23Z : List SliceD := n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : GoodSlices n23R n23T n23Z :=
  (show GoodSlices n23R n23T n23z0 from zCons (mkMap (m := 0x6402) n2B n2L (by decide +kernel)) (zNil))
def n23C := (BC (C 1 2 512 [0x0]))
def n23X := cutIndex n23Z n23C
def n23t : Tabs := (n23C.flatten.map (mkCut true n23Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 1 8 8 n23X := mkDagCfgOf n23B n23tp (cutIndex_flat _ _) (by decide +kernel)
def n23w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n23d3 := F Wd 301 (Y n23w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 4 := by
  have f3 := S n23cfg (nx := B []) (nl := 0) (Z n23T 2) rfl rfl
  have q3 : L n23T 3 n23d3 := (f3 n23d3 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n23B q3 (by decide +kernel)
def n24T := 0x8e8e8e8e8e8e8e8e
def n24R : List Nat := [0,1,2]
def n24E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n24B : Bp n24T n24R n24E := by decide +kernel
def n24Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : GoodSlices n24R n24T n24Z :=
  zNil
def n24C := (BC [])
def n24X := cutIndex n24Z n24C
def n24t : Tabs := (n24C.flatten.map (mkCut true n24Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 0 4 4 n24X := mkDagCfgOf n24B n24tp (cutIndex_flat _ _) (by decide +kernel)
def n24d3 := F Wd 301 ((U 256 64 [0xf3c698]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 4 := by
  have f3 := S n24cfg (nx := B []) (nl := 0) (Z n24T 2) rfl rfl
  have q3 : L n24T 3 n24d3 := (f3 n24d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n24B q3 (by decide +kernel)
def n25T := 0x26e026e026e026e
def n25R : List Nat := [0,1,2,3]
def n25E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
theorem n25B : Bp n25T n25R n25E := by decide +kernel
def n25z0 : List SliceD := [(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true),(0xaa55,4,[1,2,0],false)]
def n25Z : List SliceD := n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : GoodSlices n25R n25T n25Z :=
  (show GoodSlices n25R n25T n25z0 from zCons (mkMap (m := 0x4271) n24B n24L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x6142) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x563) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6426) n0B n0L (by decide +kernel)) (zNil))))))
def n25C := (BC (C 12 33554432 20 [0x480023340011120008ad0002248002134000812000830000006000002000000000000400000]))
def n25X := cutIndex n25Z n25C
def n25t : Tabs := (n25C.flatten.map (mkCut true n25Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 12 6 10 n25X := mkDagCfgOf n25B n25tp (cutIndex_flat _ _) (by decide +kernel)
def n25w : Code := (J (J (J (V 301) (J (V 302) (J (J (J (V 17) (V 92)) (J (V 112) (V 147))) (J (J (V 241) (V 285)) (J (J (V 28) (V 43)) (J (V 59) (V 60))))))) (J (J (J (J (J (J (V 63) (V 131)) (J (V 146) (V 148))) (J (J (V 184) (V 192)) (J (V 193) (V 199)))) (V 58)) (J (V 289) (J (J (J (V 200) (V 254)) (J (V 279) (V 280))) (V 13)))) (V 152))) (J (J (V 243) (V 198)) (J (J (J (J (V 26) (J (J (V 284) (V 288)) (V 10))) (V 138)) (J (J (V 305) (J (V 228) (V 304))) (J (V 303) (J (J (V 317) (V 15)) (V 125))))) (V 276))))
def n25h : Code := (J (J (V 1) (V 0)) (J (V 12) (J (V 2) (J (J (J (J (V 9) (V 8)) (V 4)) (J (J (V 11) (J (V 10) (V 5))) (J (V 6) (V 7)))) (V 3)))))
def n25d2 := F Wd 301 ((U 512 56 [0x450e03a96a28740f]).take 7)
def n25x2 := (B n25d2)
def n25d3 := F Wd 301 (Y n25w 317 512 [0x7cd5c3dd931ee5839af815dbeae69cb7e73243dc780dc974eec1cb93ce5d0326e87d63])
def n25x3 := (B n25d3)
def n25d4 := F Wd 301 (Y n25w 317 512 [0x7087376c1cdc84145dcfafabba639ba082b9dec73727ba7307377e057393ebe6cd39bee415eebc0af706146e4f74d39ded39d24f70686e19d0e6c93d0d0ddd63,0x68cbb859197b45ad72da8be71be55b7c8d37cf154e6b127368b0e6e])
def n25x4 := (B n25d4)
def n25d5 := F Wd 301 (Y n25w 317 512 [0x1573539a4587d7cdd31cddec737010e6e90f70639b860e6ee873763])
def n25x5 := (B n25d5)
def n25d6 := F Wd 301 ((U 512 56 [0x8a3cd8c98]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 7 := by
  have f2 := S n25cfg (nx := B []) (nl := 0) (Z n25T 1) rfl rfl
  have q2 : L n25T 2 n25d2 := (f2 n25d2 (U 2 512 []) (by decide +kernel))
  have e2 : 2 = n25d2.length := by decide +kernel
  have f3 := S n25cfg (nx := n25x2) q2 e2 rfl
  have q3 : L n25T 3 n25d3 := (f3 n25d3 (U 16 128 [0xddcc]) (by decide +kernel))
  have e3 : 15 = n25d3.length := by decide +kernel
  have f4 := S n25cfg (nx := n25x3) q3 e3 rfl
  have q4 : L n25T 4 n25d4 := (f4 n25d4 (U 32 102 [0x2880f13d4004811180020804305c2206401b60002c0c20d4000d002988200d82375a7508442a08400684f03b21085ae62c4d1b107384203b1a1]) (by decide +kernel))
  have e4 : 38 = n25d4.length := by decide +kernel
  have f5 := S n25cfg (nx := n25x4) q4 e4 rfl
  have q5 : L n25T 5 n25d5 := (f5 n25d5 (Y n25h 12 64 [0x124569390195840177e7b5f9b805d8e82ab1c3500006db6db18ea3df9b9d53352d1b11efffa8f972e63e829a8a93ea3377fc884e63e079af700e409ba767a19cf,0x5acb9d6d8dffea3fe1c39392aab12d2f2ea9fd8b539d369374d896e00328037a1671a0618e74dd388613ec1a9d6a98925e405d0f9ef7e6e017673a77d73539f6,0x151f]) (by decide +kernel))
  have e5 : 11 = n25d5.length := by decide +kernel
  have f6 := S n25cfg (nx := n25x5) q5 e5 rfl
  have q6 : L n25T 6 n25d6 := (f6 n25d6 (U 32 102 [0x4e10c6db0e221542c08c2f106930c032]) (by decide +kernel))
  exact lowSearch n25B q6 (by decide +kernel)
def n26T := 0x8ee08ee08ee08ee
def n26R : List Nat := [0,1,2,3]
def n26E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n26B : Bp n26T n26R n26E := by decide +kernel
def n26z0 : List SliceD := [(0xf0f,4,[0,1,3],false)]
def n26Z : List SliceD := n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : GoodSlices n26R n26T n26Z :=
  (show GoodSlices n26R n26T n26z0 from zCons (mkMap (m := 0x6042) n24B n24L (by decide +kernel)) (zNil))
def n26C := (BC (C 1 2 512 [0x0]))
def n26X := cutIndex n26Z n26C
def n26t : Tabs := (n26C.flatten.map (mkCut true n26Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 1 7 9 n26X := mkDagCfgOf n26B n26tp (cutIndex_flat _ _) (by decide +kernel)
def n26w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n26d4 := F Wd 301 (Y n26w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 5 := by
  have f4 := S n26cfg (nx := B []) (nl := 0) (Z n26T 3) rfl rfl
  have q4 : L n26T 4 n26d4 := (f4 n26d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n26B q4 (by decide +kernel)
def n27T := 0x1ae01ae01ae01ae
def n27R : List Nat := [0,1,2,3]
def n27E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n27B : Bp n27T n27R n27E := by decide +kernel
def n27z0 : List SliceD := [(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
def n27Z : List SliceD := n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : GoodSlices n27R n27T n27Z :=
  (show GoodSlices n27R n27T n27z0 from zCons (mkMap (m := 0x4620) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n5B n5L (by decide +kernel)) (zNil))))
def n27C := (BC (C 3 16777216 21 [0x800000400000000000]))
def n27X := cutIndex n27Z n27C
def n27t : Tabs := (n27C.flatten.map (mkCut true n27Z),[],[],[1,2,3,5,7,8],[0,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 3 6 10 n27X := mkDagCfgOf n27B n27tp (cutIndex_flat _ _) (by decide +kernel)
def n27w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n27d5 := F Wd 301 (Y n27w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 6 := by
  have f5 := S n27cfg (nx := B []) (nl := 0) (Z n27T 4) rfl rfl
  have q5 : L n27T 5 n27d5 := (f5 n27d5 (U 4 256 [0xaa5556500000000]) (by decide +kernel))
  exact lowSearch n27B q5 (by decide +kernel)
def n28T := 0x8e008e008e008e
def n28R : List Nat := [0,1,2,3]
def n28E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n28B : Bp n28T n28R n28E := by decide +kernel
def n28z0 : List SliceD := [(0xff,4,[0,1,2],false)]
def n28Z : List SliceD := n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : GoodSlices n28R n28T n28Z :=
  (show GoodSlices n28R n28T n28z0 from zCons (mkMap (m := 0x642) n24B n24L (by decide +kernel)) (zNil))
def n28C := (BC (C 1 2 512 [0x0]))
def n28X := cutIndex n28Z n28C
def n28t : Tabs := (n28C.flatten.map (mkCut true n28Z),[],[],[1,2,3,7],[0,4,5,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 1 4 12 n28X := mkDagCfgOf n28B n28tp (cutIndex_flat _ _) (by decide +kernel)
def n28w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n28d4 := F Wd 301 (Y n28w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 5 := by
  have f4 := S n28cfg (nx := B []) (nl := 0) (Z n28T 3) rfl rfl
  have q4 : L n28T 4 n28d4 := (f4 n28d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n28B q4 (by decide +kernel)
def n29T := 0x3a8ee0003a8ee
def n29R : List Nat := [0,1,2,3,4]
def n29E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9),(4,0,16)]
theorem n29B : Bp n29T n29R n29E := by decide +kernel
def n29z0 : List SliceD := [(0x55555555,5,[1,2,4,3],false),(0x33333333,5,[2,4,3,0],false),(0xf0f0f0f,7,[4,1,0,3],false),(0xff00ff,5,[0,1,2,4],false),(0xffff,5,[1,3,2,0],true),(0x5050505,4,[1,4,3],false),(0x550055,4,[1,2,4],false),(0xf000f,4,[4,0,1],true)]
def n29z1 : List SliceD := [(0xf0f,4,[0,1,3],false)]
def n29Z : List SliceD := (n29z0 ++ n29z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : GoodSlices n29R n29T n29Z :=
  (zAppend (show GoodSlices n29R n29T n29z0 from zCons (mkMap (m := 0x68420) n22B n22L (by decide +kernel)) (zCons (mkMap (m := 0x56309) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x38057) n25B n25L (by decide +kernel)) (zCons (mkMap (m := 0x80642) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x4638) n26B n26L (by decide +kernel)) (zCons (mkMap (m := 0x46020) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x60420) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x20074) n0B n0L (by decide +kernel)) (zNil))))))))) (show GoodSlices n29R n29T n29z1 from zCons (mkMap (m := 0x6042) n24B n24L (by decide +kernel)) (zNil)))
def n29C := (BC (C 15 67108864 19 [0x90006170000009000212400194800000240010c90004160000014000002400114c0000010000020000004000000000000]))
def n29X := cutIndex n29Z n29C
def n29t : Tabs := (n29C.flatten.map (mkCut true n29Z),[],[],[1,2,3,5,6,7,11,13,15,16,17],[0,4,8,9,10,12,14,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 15 11 21 n29X := mkDagCfgOf n29B n29tp (cutIndex_flat _ _) (by decide +kernel)
def n29w : Code := (J (J (V 295) (V 317)) (J (J (V 152) (V 198)) (J (V 243) (V 276))))
def n29d7 := F Wd 301 (Y n29w 317 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 8 := by
  have f7 := S n29cfg (nx := B []) (nl := 0) (Z n29T 6) rfl rfl
  have q7 : L n29T 7 n29d7 := (f7 n29d7 (U 16 128 [0x14e4122142d413c143b4a23aa2190880407020603050]) (by decide +kernel))
  exact lowSearch n29B q7 (by decide +kernel)
def n30T := 0x188018801880188
def n30R : List Nat := [0,1,2,3]
def n30E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n30B : Bp n30T n30R n30E := by decide +kernel
def n30z0 : List SliceD := [(0xf0f,5,[0,1,3],false),(0x9999,4,[0,2,3],false)]
def n30Z : List SliceD := n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : GoodSlices n30R n30T n30Z :=
  (show GoodSlices n30R n30T n30z0 from zCons (mkMap (m := 0x6042) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n0B n0L (by decide +kernel)) (zNil)))
def n30C := (BC (C 12 8388608 22 [0x20008e400118800229000442000864001088002090004080000040008480010000000]))
def n30X := cutIndex n30Z n30C
def n30t : Tabs := (n30C.flatten.map (mkCut true n30Z),[],[],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 12 3 13 n30X := mkDagCfgOf n30B n30tp (cutIndex_flat _ _) (by decide +kernel)
def n30w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n30d5 := F Wd 301 (Y n30w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 6 := by
  have f5 := S n30cfg (nx := B []) (nl := 0) (Z n30T 4) rfl rfl
  have q5 : L n30T 5 n30d5 := (f5 n30d5 (U 16 128 [0xba9800000076540000003321]) (by decide +kernel))
  exact lowSearch n30B q5 (by decide +kernel)
def n31T := 0x7b207b207b207b2
def n31R : List Nat := [0,1,2,3]
def n31E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n31B : Bp n31T n31R n31E := by decide +kernel
def n31z0 : List SliceD := [(0x5555,4,[3,1,2],false),(0xaaaa,3,[1,2,3],false),(0x3333,4,[3,0,2],true),(0xcccc,5,[0,2,3],false),(0xf0f,3,[3,0,1],false),(0xff,4,[0,2,1],false),(0x9999,4,[2,0,3],false),(0xaa55,4,[0,2,1],false)]
def n31Z : List SliceD := n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : GoodSlices n31R n31T n31Z :=
  (show GoodSlices n31R n31T n31z0 from zCons (mkMap (m := 0x2640) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6431) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x2704) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6412) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x2064) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x462) n24B n24L (by decide +kernel)) (zCons (mkMap (m := 0x6244) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x2462) n4B n4L (by decide +kernel)) (zNil)))))))))
def n31C := (IC 16 (BC (C 16 33554432 20 [0x80010840011dc0ce82d00041480010f400109c0c68a900045680010f000001800000800000a000004000000800000000000])) (IC 16 (BC (C 16 33554432 20 [0x6800233400110200088d00047680022b40008da00040e02120503491a40008da00044a06146703491640011d20008cd00042])) (BC (C 14 16777216 21 [0xe04746e06045e06244e06144d00043206144e06441d00040e06640e06540e06923e06a22100023206a23]))))
def n31X := cutIndex n31Z n31C
def n31t : Tabs := (n31C.flatten.map (mkCut true n31Z),[],[[]],[1,4,5,7,8,9,10],[0,2,3,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 46 7 9 n31X := mkDagCfgOf n31B n31tp (cutIndex_flat _ _) (by decide +kernel)
def n31w : Code := (J (J (J (J (J (J (J (V 39) (V 125)) (J (J (V 42) (V 66)) (J (V 101) (V 109)))) (V 267)) (J (V 290) (J (J (J (V 156) (V 258)) (J (V 281) (V 282))) (V 277)))) (J (J (V 286) (V 305)) (V 317))) (J (J (J (J (J (V 87) (V 189)) (J (J (J (V 262) (V 10)) (V 17)) (J (V 26) (V 190)))) (V 304)) (J (J (J (J (V 245) (V 246)) (J (V 250) (V 263))) (J (J (J (V 47) (V 155)) (J (V 166) (V 239))) (V 306))) (V 303))) (V 198))) (J (J (J (V 302) (V 301)) (V 243)) (J (J (J (J (J (J (J (V 259) (V 270)) (V 97)) (J (V 102) (V 293))) (J (J (J (V 288) (V 13)) (V 32)) (J (V 138) (V 184)))) (J (J (J (J (V 36) (V 92)) (J (V 145) (V 158))) (J (J (V 161) (V 238)) (J (V 240) (V 251)))) (J (J (J (V 278) (V 284)) (J (J (V 31) (V 128)) (J (V 196) (V 249)))) (V 237)))) (V 152)) (V 276))))
def n31h : Code := (J (J (J (V 4) (V 2)) (V 46)) (J (J (V 0) (J (J (J (J (J (J (J (V 23) (V 34)) (J (V 35) (V 36))) (J (J (V 38) (V 44)) (J (J (V 10) (V 18)) (J (V 24) (V 37))))) (J (J (J (J (V 39) (V 40)) (J (V 43) (V 45))) (V 16)) (V 17))) (J (V 7) (J (V 19) (V 33)))) (J (J (V 29) (V 8)) (J (J (J (V 26) (J (V 14) (V 32))) (V 22)) (J (V 11) (J (J (V 41) (V 42)) (V 21)))))) (J (J (J (J (V 27) (J (V 30) (V 12))) (J (J (V 28) (V 31)) (J (J (V 13) (V 20)) (J (V 25) (J (V 9) (V 15)))))) (V 6)) (V 5)))) (J (V 3) (V 1))))
def n31d3 := F Wd 301 (Y n31w 317 512 [0x1d7153c3c56cee7d85c13ee35e4f1721cfbc05ac9e22a3ef0504fbc038c9bac553ac54413e113013c5b09c92e2ce493184961092d663ac543af5a06b0220a2,0x24ece8912b9e925e70a7c2aa327a7764e788ad70f4c])
def n31x3 := (B n31d3)
def n31d4_0 := F Wd 301 (Y n31w 317 512 [0x1bacd98375a1892e0424a7a5a6b20125dad6018a8a7dd60ec9e2eb91cf17583327dd60bc9e9575eb8330f9785843ee181f74a8447758fb90c7c2d048a7dc8606c,0x58a514f76bd8563ee803ee043edd00dd6002993eeb09e4fbac2592485c24b8607cc4bc54b854b0e84a4ce9c51ff964469ed7b0b5714ec49724b07dbacc497401,0x28e7ae8e7dd659cfbac3d93eea30ee4fbac3793b1458f2f95744bcf5eba330fb8a63eec98f8a97a9eb1f7218fb613])
def n31d4_1 := F Wd 301 (Y n31w 317 512 [0xd3d95e7ac7dd007dc08827dd629c9f758a327a54962833a7176bd85af95563e198c7db89809f7589727c2d84e7dd623c927b622c9f9570f0a9714e9d97d56ba3,0x646775b04fbacc593e07ae0e7dd65dc9f0a28f6e273eeb2c64f12e3cb855d12f3c0a7dd64ec9f7590f2780ed8f8563a09f0d641c9452eb176492eb16e4a3cb8,0xdd68ec9f0b087dd2a1f15ad8e7dd686c9f75a0b270fcbe55d12f3c3ee298fb86204fbacf5924f71e727c2e3b64a3eb3ae4fbace393eeb3764f9785dc1379eb43,0xf])
def n31d4_2 := F Wd 301 (Y n31w 317 512 [0x7d6f66bd6966bd6766bd64e6147ad98f172ff078bb8851e5c0775ef3843ee5d60f0a9714e9ddc63ee58e0fb94183ee4ee5ca3dc96c9c3f725727dd93111dd693,0x19f038691e6348f15a470ad216248a10672c3a23894932923ca47f291bca6c79782e4bc1325e0392fd9cbbe32e91da7a47d5691ea7ae952c3a4ce9c5e7af5c79a,0x63b9499d3628b1e1af08cd7808b44f31a277ee689d2a8f834c490bcf493d853f2ae5e64f86554a3dc9ac])
def n31d4 := (n31d4_0 ++ (n31d4_1 ++ n31d4_2))
def n31x4 := (I 64 (B n31d4_0) (I 64 (B n31d4_1) (B n31d4_2)))
def n31d5_0 := F Wd 301 (Y n31w 317 512 [0x2086eb003eeba31f75b1514a3513d3c2eb1f75b18fbae0c7dd6c43eeba291cf85c28f76bddc763ee043eeba31f75d10fbae47229f75827251eeb03e4a3dd606c,0x6eb01473ee0ee493dc28f65ef3daf7716bddc763ee831f7021f75801f75d1b14fa785d614c94509446a26af4f0bb5ee6066bdc3163eeb4960fbae00dd6c03eeb,0xf85ba09f75907249abdd6413e176bddc763eeb631f75c01f75c18fbac1009f6c2728d44f4f0b2f79eb1f75a4c7dd6c63eeb601f75c18f])
def n31d5_1 := F Wd 301 (Y n31w 317 512 [0xddc56c73eda07249e5e170a3d97bcf5c09f759d7251abdd6873eee3b609f7598f27c2e146ad8d5eed7bb8b5ee4fe58fbad099073edc4e49e5e170a3d97bcf582,0x6179ebd7466bd7066147b987824f730b07c2ee21f2f0baf0ba10a3513d3c2ee31f72a87dc531f764c7dc303ee955ca3dd695c9f771da4e7dd68fc9f0b851eed7,0x1e3cbc0e48d5e12f09c97ca97800e5e625dff92e9cba54bc54b855d1357ad3d7baad7b53d2284a7])
def n31d5_2 := F Wd 301 (Y n31w 317 512 [0x12786be55d3c4b0e987a91411d11a8948ee52674d8a2c5067eeb])
def n31d5 := (n31d5_0 ++ (n31d5_1 ++ n31d5_2))
def n31x5 := (I 64 (B n31d5_0) (I 64 (B n31d5_1) (B n31d5_2)))
def n31d6 := F Wd 301 (Y n31w 317 512 [0x28a13cbc2ebde787ddc43eee3b9f75a4e7dd6c73eeb813eeb609f75c1cfbac14fbac04fbae8e7dd6c53eeba29f75c8e7dd722])
def n31x6 := (B n31d6)
def n31d7 := F Wd 301 ((U 512 56 [0x8a3cd8c98]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 8 := by
  have f3 := S n31cfg (nx := B []) (nl := 0) (Z n31T 2) rfl rfl
  have q3 : L n31T 3 n31d3 := (f3 n31d3 (U 64 85 [0x20]) (by decide +kernel))
  have e3 : 28 = n31d3.length := by decide +kernel
  have f4 := S n31cfg (nx := n31x3) q3 e3 rfl
  have q4 : L n31T 4 n31d4 := (A (f4 n31d4_0 (U 128 73 [0x3040c0830c181838b10081410903e06d80813a15c81661993460198060cc01b066c192f680170072b97b862d58210d0a221850c09d2c580812c0d4013af1f3f,0x1a830a10103]) (by decide +kernel)) (A (f4 n31d4_1 (U 128 73 [0x808442010a24280140408802e9ebb80202370400146100841328509800048bc892040bb8c101b002c1806601978d00b86800a1809d02ddb863c101970c50045,0x140]) (by decide +kernel)) (f4 n31d4_2 (Y n31h 46 128 [0x1f3ffe47934bb75722f3f91ad1ee559d1effc91bfedfed65833ebbebffeadb6f9e49a4eea245dcc0b6994db3db66f2bc258f15e54afa1450afeb5]) (by decide +kernel))))
  have e4 : 191 = n31d4.length := by decide +kernel
  have f5 := S n31cfg (nx := n31x4) q4 e4 rfl
  have q5 : L n31T 5 n31d5 := (A (f5 n31d5_0 (Y n31h 46 256 [0x7cc9b6a6631526d4b7a5b714b5a2b76a6f13f9908dada9b5b52dd38c3a2d74ad7699c9d450bdab94e5b4ca1df6f6d9f42f38fdff868eec5b758dbd1756fd5b6a,0x2791ecd3291b27d1d1d9916ddd0ea7fb4fe8ab9f7e391d9551aba0ada0e9fc4c5f959d5cbcac130d8a486bad1d8a341d8d925f5a9ac695affcf192a930add0ad,0xc6cff0f72469d39209d87f8d3ea6a4ca9675e49d69f5351a538f88f34ca4e8b34da295d068e32a28d2e6d3a6ddb6b4490a1d3fc93bcc8a7948da452444e488d,0xf2714e293c8b1cdeef6c24f14b14df3843bcf4abcbb7eb32d5fcb4c1de87fbfd625bbbe5c4393e6e487d20c7f27c95367b2a48522c4a649f5ad94794eb5b8d02,0x5b8d52458db2dc261249321eccb62e2f2c5b25feea57e2ededeacbd7d5962cd3c4b3a2c93bc99bf99592d6b68a954b1a2931613fce50e2fd7159e909264a918f,0xb7d9e67e8fee5aee38db717a75a36dc0200036dd0c75bd8875d72efc3d7b9e8aa7f27b6d075aa72a9a3a6be62ca63a351d7331fc4ede47349a3adf263adc71b,0xf4d4beffff1771d2a5ee0922a71c90410ff3f41bc6793e9023fa1a838cd337f81a0a9075a4c2cff1de89f9579935ea788fecf0d8f13bc4db3874d245d4ce7a,0x7ac5e32]) (by decide +kernel)) (A (f5 n31d5_1 (Y n31h 46 256 [0xf7ff25e7f06ffe85fd5ebbd252849309958c000804249e606e8547ddeebfbae35fffbfffe48f59bf3eaff552fe9bbfffbf4ff9e7da5f4eef661d8f8f98f4f997,0xf69634d3c5a1cda49f84864734692083933f910e2eb943a6a30bafdde6f7f42f3be3f7fe3b3e05dc9e15931c7e413b0ff3cfff54ff9eafb39ffd54ffbfa179c7,0xd5924f529068eb98746dbedbeff2fe56db000e5ff94982a9e45a9675fdd5d71b8d75a18b679afd6aa789aa97a96ad5aa96a9eba82327fd069ea2add48cfdb90,0x3ff38bbfdf39e3d7cc57e3feb977cf9fbdfc0e677f3d1df83d7f7bed379cfedf32bfabbf1ffb6c2eeba8f0a8e7ee39f89d87f8f14322eaca3859d94e5374fe56,0x25786e5795e5795e57addeeae57bd29a5fffeb2feaa5ffbeaf309bd11d7f1d4fe8fad5f1e69048e6953f2641279bf4e9aa6be1ecf1227df7e12f3f78ed8efe92,0x169d36db65b8a2cb71f52cf1a6c91b733ac978a87f7df76bc3f8ed92fff1ceeef9f025e7f1c1b5fcfff1c06f7fefe7a236fdc55bb1ef524d775cc0000a81cd6,0x3095adcec6f3e654e19fc08b041d9d9e71d3f85cf264cfe85246ea41d969864ee39e4c89cec90412471c11829cc3d14f11a1c88a269236d249ab1a920ec6a1e,0xb4b9bffa3a1be7cfdb6db6db815be816d66db6c924925aada737eb1efe104037b92e7cfdf7b146db808c3039e586aa9ae5e285b55b6f47438d6f77d93211fd2a,0xb0dbbb9eb977cf7f7f1c1ffff3f3e36db7d1d182e0adfb7927becff3bf8efbffb35e7bd7d35fae5195d5cf6ad6a4d4adc890952ce000940079ae79249712e6db,0xdb6c253c7b932d5b12e8e8653a996f2f39b6d26462e36db6dc0001cf32f6ededed76]) (by decide +kernel)) (f5 n31d5_2 (Y n31h 46 256 [0x64e8e8f6f3693d95b6c0535289b62cfb007b79b49ebbf71c93a3a105417beff68baafdfe9a747db6676b200a2f7dfecf74df37e681d9d8f96c4e3007b7999b5e,0x1249264a2493d72f0927d8d77f7f1c7fe9eb5764fa1a0dbebd85236e39d1d1ede6471c91860001bede4c6ae8347b794ea1acab9ee12fe274fbf8fff7cfe647dc,0x3cfefffdfff8ef152e2b9f57fe1bbaf7db8e335fc6dbbd7fe0a3957ac85932d6b126539996f66570996dab6d]) (by decide +kernel))))
  have e5 : 142 = n31d5.length := by decide +kernel
  have f6 := S n31cfg (nx := n31x5) q5 e5 rfl
  have q6 : L n31T 6 n31d6 := (f6 n31d6 (Y n31h 46 256 [0x1319c47d36180d803a03318f66751cc791dc3a001d027600514006d900454086651b4d98d4574533a8a6b3b592d924de24d2249367133d136d0c4da09b7a4dadb,0x92b112a712492a51249a49924dcd5b12cd544824f4924968334d92e719c54d7102a6c43999499254e1fc91442a9b4d44ada4d92e6e047bb3b4d10a2c6148b91a,0x16489a4d669b76d361b7d6d96dc6cdb5a9026297e00740e80000b919cc32f4b7284c12ec00e80c015d063a0000802320428c7f2bcad7d4e6faaadf550beaa91,0x4f2dd230bd84ef3e4c0e777f46a3d54f376490a6f9ba00000740e69171b9ea5170b9048e4b03d7c1f8e80f4701c93d1da0cdb6db6c9ab5135a26db659466999e,0x4926062492412c9363165fa24d344904925a1cdb6db67aae47abdced6fb7cf3cf2db879bf4b37e0e0dbfdeb6fd9cfb2d1e28353a86aeb45b86b39e54e25e6e67,0x57a216226db65924924b6dea6dd4cdb0dbeb6cb6cf485a39a7739b0945d9cd84926130d12492c9965171da31ca0499de9261259a44a027f801d03a000093051,0x5b8dd2351aff36db6db0c001b6d936eb26d86db6dd655a56848001b2e666db452468000201d01812d60e744003dc6b48511454a3e83a00021131031b6db6c85,0x2494a792595badb7528fdf2949c24a4ac1258fb9bc6eee5e676bbcdc9868970b9f0316dc73936da4ce36dc5f91b1c63987d7d6e36e6e6e2b5354716665dd4ea2,0x4dab49bc4af55d0b37c1a1b01125aa6b8c2f7179fa82699255694dcfb8d1fbc4b4cf6c6bc6b0d8d909bef92cbeb11bbb971b9f0517d3e4eae2ee9e69922aba6a,0x5364992e6db69b25ce727d0d05f74344bccfa0d61ac506c8cf93ec4bab8ade3133]) (by decide +kernel))
  have e6 : 18 = n31d6.length := by decide +kernel
  have f7 := S n31cfg (nx := n31x6) q6 e6 rfl
  have q7 : L n31T 7 n31d7 := (f7 n31d7 (U 64 85 [0xcf0ffc16f17b17217adaefb9d71f78d05177]) (by decide +kernel))
  exact lowSearch n31B q7 (by decide +kernel)
def n32T := 0x3d403d403d403d4
def n32R : List Nat := [0,1,2,3]
def n32E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
theorem n32B : Bp n32T n32R n32E := by decide +kernel
def n32z0 : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,5,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f,4,[3,0,1],false),(0xff,4,[1,2,0],false),(0x9999,4,[2,0,3],false)]
def n32Z : List SliceD := n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : GoodSlices n32R n32T n32Z :=
  (show GoodSlices n32R n32T n32z0 from zCons (mkMap (m := 0x6420) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x6421) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x2604) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x2064) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x426) n24B n24L (by decide +kernel)) (zCons (mkMap (m := 0x6244) n0B n0L (by decide +kernel)) (zNil)))))))
def n32C := (BC (C 13 33554432 20 [0x500021a00000240011120008e100021503511b40008d2000460000002000003000001000001000000]))
def n32X := cutIndex n32Z n32C
def n32t : Tabs := (n32C.flatten.map (mkCut true n32Z),[],[[],[1]],[2,4,6,7,8,9],[0,1,3,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 13 6 10 n32X := mkDagCfgOf n32B n32tp (cutIndex_flat _ _) (by decide +kernel)
def n32w : Code := (J (J (J (V 152) (V 301)) (V 276)) (J (J (J (V 272) (J (V 10) (J (V 21) (V 43)))) (J (J (J (V 144) (V 269)) (J (V 289) (V 290))) (J (J (V 294) (V 303)) (J (V 304) (V 317))))) (J (V 198) (V 243))))
def n32h : Code := (J (J (J (V 3) (J (V 5) (J (V 6) (V 11)))) (V 0)) (J (J (V 4) (V 13)) (J (J (J (J (V 10) (V 8)) (J (V 12) (J (V 7) (V 9)))) (V 2)) (V 1))))
def n32d3 := F Wd 301 ((U 512 56 [0x8a435e6c6]).take 4)
def n32x3 := (B n32d3)
def n32d4 := F Wd 301 (Y n32w 317 512 [0x1d61b4dbb121ec5976399761990f69])
def n32x4 := (B n32d4)
def n32d5 := F Wd 301 (Y n32w 317 512 [0x2acec3d89769])
def n32x5 := (B n32d5)
def n32d6 := F Wd 301 (Y n32w 317 512 [0xdd8])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 7 := by
  have f3 := S n32cfg (nx := B []) (nl := 0) (Z n32T 2) rfl rfl
  have q3 : L n32T 3 n32d3 := (f3 n32d3 (U 8 170 [0x7]) (by decide +kernel))
  have e3 : 1 = n32d3.length := by decide +kernel
  have f4 := S n32cfg (nx := n32x3) q3 e3 rfl
  have q4 : L n32T 4 n32d4 := (f4 n32d4 (U 16 128 [0x13ba9345d4]) (by decide +kernel))
  have e4 : 6 = n32d4.length := by decide +kernel
  have f5 := S n32cfg (nx := n32x4) q4 e4 rfl
  have q5 : L n32T 5 n32d5 := (f5 n32d5 (Y n32h 13 32 [0x1f3edc6dd5ebe28e0353ac6d72bffc5bf7ffeda984c7018531dc7eaaa988da91984b1094]) (by decide +kernel))
  have e5 : 3 = n32d5.length := by decide +kernel
  have f6 := S n32cfg (nx := n32x5) q5 e5 rfl
  have q6 : L n32T 6 n32d6 := (f6 n32d6 (U 32 102 [0x290001780417040d20c601106209061]) (by decide +kernel))
  exact lowSearch n32B q6 (by decide +kernel)
def n33T := 0x1e001e001e001e
def n33R : List Nat := [0,1,2,3]
def n33E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n33B : Bp n33T n33R n33E := by decide +kernel
def n33z0 : List SliceD := [(0x5555,4,[1,2,3],false)]
def n33Z : List SliceD := n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : GoodSlices n33R n33T n33Z :=
  (show GoodSlices n33R n33T n33z0 from zCons (mkMap (m := 0x6420) n4B n4L (by decide +kernel)) (zNil))
def n33C := (BC (C 5 2097152 24 [0x10004680022c0010a0008200000]))
def n33X := cutIndex n33Z n33C
def n33t : Tabs := (n33C.flatten.map (mkCut true n33Z),[],[],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 5 4 12 n33X := mkDagCfgOf n33B n33tp (cutIndex_flat _ _) (by decide +kernel)
def n33w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n33d4 := F Wd 301 (Y n33w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 5 := by
  have f4 := S n33cfg (nx := B []) (nl := 0) (Z n33T 3) rfl rfl
  have q4 : L n33T 4 n33d4 := (f4 n33d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact lowSearch n33B q4 (by decide +kernel)
def n34T := 0x7b3b20007b3b2
def n34R : List Nat := [0,1,2,3,4]
def n34E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
theorem n34B : Bp n34T n34R n34E := by decide +kernel
def n34z0 : List SliceD := [(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,6,[4,0,3,1],false),(0xff00ff,8,[0,1,2,4],false),(0xaa55aa55,7,[1,0,2,4],false),(0xcc00cc,5,[0,2,4],false)]
def n34Z : List SliceD := n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : GoodSlices n34R n34T n34Z :=
  (show GoodSlices n34R n34T n34z0 from zCons (mkMap (m := 0x86412) n30B n30L (by decide +kernel)) (zCons (mkMap (m := 0x26084) n6B n6L (by decide +kernel)) (zCons (mkMap (m := 0x80642) n31B n31L (by decide +kernel)) (zCons (mkMap (m := 0x84624) n32B n32L (by decide +kernel)) (zCons (mkMap (m := 0x60412) n12B n12L (by decide +kernel)) (zNil))))))
def n34C := (IC 16 (BC (C 16 33554432 20 [0x480033240019120008c9000634800312400181800000800000480021240010520004690002020000040000012000c2000000])) (BC (C 2 16777216 21 [0x90006b900069])))
def n34X := cutIndex n34Z n34C
def n34t : Tabs := (n34C.flatten.map (mkCut true n34Z),[],[],[1,4,5,7,8,9,12,13,15,16,17,18],[0,2,3,6,10,11,14,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 18 12 20 n34X := mkDagCfgOf n34B n34tp (cutIndex_flat _ _) (by decide +kernel)
def n34w : Code := (J (J (V 295) (V 317)) (J (J (V 152) (V 198)) (J (V 243) (V 276))))
def n34h : Code := (J (J (V 2) (J (J (J (V 10) (V 11)) (J (V 12) (V 13))) (J (J (V 14) (V 15)) (J (V 16) (V 17))))) (J (J (V 3) (V 8)) (J (J (J (V 18) (J (V 1) (V 4))) (J (J (V 5) (V 6)) (J (V 7) (V 9)))) (V 0))))
def n34d8 := F Wd 301 (Y n34w 317 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 9 := by
  have f8 := S n34cfg (nx := B []) (nl := 0) (Z n34T 7) rfl rfl
  have q8 : L n34T 8 n34d8 := (f8 n34d8 (Y n34h 18 32 [0x1a53c5c686d3db9b9cfae5524c47742dd64bff3]) (by decide +kernel))
  exact lowSearch n34B q8 (by decide +kernel)
def n35T := 0xbf3e2000bf3e2
def n35R : List Nat := [0,1,2,3,4]
def n35E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8),(4,0,16)]
theorem n35B : Bp n35T n35R n35E := by decide +kernel
def n35z0 : List SliceD := [(0x55555555,7,[2,3,1,4],false),(0xf0f0f0f,7,[3,4,0,1],false),(0xff00ff,8,[1,0,4,2],false),(0x550055,5,[1,2,4],false)]
def n35Z : List SliceD := n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : GoodSlices n35R n35T n35Z :=
  (show GoodSlices n35R n35T n35z0 from zCons (mkMap (m := 0x84260) n14B n14L (by decide +kernel)) (zCons (mkMap (m := 0x53087) n25B n25L (by decide +kernel)) (zCons (mkMap (m := 0x60835) n31B n31L (by decide +kernel)) (zCons (mkMap (m := 0x60420) n12B n12L (by decide +kernel)) (zNil)))))
def n35C := (BC (C 8 16777216 21 [0x900043900042900041900040400000800000000000c00000]))
def n35X := cutIndex n35Z n35C
def n35t : Tabs := (n35C.flatten.map (mkCut true n35Z),[],[],[1,5,6,7,8,9,12,13,14,15,16,17,19],[0,2,3,4,10,11,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 8 13 19 n35X := mkDagCfgOf n35B n35tp (cutIndex_flat _ _) (by decide +kernel)
def n35w : Code := (J (J (V 295) (V 317)) (J (J (V 152) (V 198)) (J (V 243) (V 276))))
def n35d8 := F Wd 301 (Y n35w 317 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 9 := by
  have f8 := S n35cfg (nx := B []) (nl := 0) (Z n35T 7) rfl rfl
  have q8 : L n35T 8 n35d8 := (f8 n35d8 (U 8 170 [0x1041b6c363eb0241b6c8201080208208]) (by decide +kernel))
  exact lowSearch n35B q8 (by decide +kernel)
def n36T := 0xe333e000e333e
def n36R : List Nat := [0,1,2,3,4]
def n36E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,4,20)]
theorem n36B : Bp n36T n36R n36E := by decide +kernel
def n36z0 : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0x3030303,3,[0,3,4],false),(0x330033,3,[0,2,4],false)]
def n36Z : List SliceD := n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : GoodSlices n36R n36T n36Z :=
  (show GoodSlices n36R n36T n36z0 from zCons (mkMap (m := 0x86420) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x86402) n23B n23L (by decide +kernel)) (zCons (mkMap (m := 0x64002) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x60402) n2B n2L (by decide +kernel)) (zNil)))))
def n36C := (BC (C 4 16777216 21 [0x100045c00000800000400000]))
def n36X := cutIndex n36Z n36C
def n36t : Tabs := (n36C.flatten.map (mkCut true n36Z),[],[],[1,2,3,4,5,8,9,12,13,17,18,19],[0,6,7,10,11,14,15,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 4 12 20 n36X := mkDagCfgOf n36B n36tp (cutIndex_flat _ _) (by decide +kernel)
def n36w : Code := (J (J (V 295) (V 317)) (J (J (V 152) (V 198)) (J (V 243) (V 276))))
def n36d5 := F Wd 301 (Y n36w 317 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 6 := by
  have f5 := S n36cfg (nx := B []) (nl := 0) (Z n36T 4) rfl rfl
  have q5 : L n36T 5 n36d5 := (f5 n36d5 (U 4 256 [0x1790a50]) (by decide +kernel))
  exact lowSearch n36B q5 (by decide +kernel)
def n37T := 0x6000600060006
def n37R : List Nat := [0,1,2,3]
def n37E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n37B : Bp n37T n37R n37E := by decide +kernel
def n37z0 : List SliceD := [(0xf0f,4,[0,1,3],false)]
def n37Z : List SliceD := n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : GoodSlices n37R n37T n37Z :=
  (show GoodSlices n37R n37T n37z0 from zCons (mkMap (m := 0x6042) n4B n4L (by decide +kernel)) (zNil))
def n37C := (BC (C 5 2097152 24 [0x10004680022c0010a0008200000]))
def n37X := cutIndex n37Z n37C
def n37t : Tabs := (n37C.flatten.map (mkCut true n37Z),[],[],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 5 2 14 n37X := mkDagCfgOf n37B n37tp (cutIndex_flat _ _) (by decide +kernel)
def n37w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n37d4 := F Wd 301 (Y n37w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 5 := by
  have f4 := S n37cfg (nx := B []) (nl := 0) (Z n37T 3) rfl rfl
  have q4 : L n37T 4 n37d4 := (f4 n37d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact lowSearch n37B q4 (by decide +kernel)
def n38T := 0x18001800180018
def n38R : List Nat := [0,1,2,3]
def n38E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
theorem n38B : Bp n38T n38R n38E := by decide +kernel
def n38z0 : List SliceD := [(0xff,5,[0,1,2],false),(0x9999,4,[0,2,3],false)]
def n38Z : List SliceD := n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok : GoodSlices n38R n38T n38Z :=
  (show GoodSlices n38R n38T n38z0 from zCons (mkMap (m := 0x642) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n4B n4L (by decide +kernel)) (zNil)))
def n38C := (BC (C 12 8388608 22 [0x20008e400118800229000442000864001088002090004080000040008480010000000]))
def n38X := cutIndex n38Z n38C
def n38t : Tabs := (n38C.flatten.map (mkCut true n38Z),[],[],[3,4],[0,1,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 12 2 14 n38X := mkDagCfgOf n38B n38tp (cutIndex_flat _ _) (by decide +kernel)
def n38w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n38d5 := F Wd 301 (Y n38w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 6 := by
  have f5 := S n38cfg (nx := B []) (nl := 0) (Z n38T 4) rfl rfl
  have q5 : L n38T 5 n38d5 := (f5 n38d5 (U 16 128 [0xba9800000076543321]) (by decide +kernel))
  exact lowSearch n38B q5 (by decide +kernel)
def n39T := 0xa30ba000a30ba
def n39R : List Nat := [0,1,2,3,4]
def n39E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9),(4,4,20)]
theorem n39B : Bp n39T n39R n39E := by decide +kernel
def n39z0 : List SliceD := [(0xaaaaaaaa,4,[4,2,1,3],false)]
def n39Z : List SliceD := n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : GoodSlices n39R n39T n39Z :=
  (show GoodSlices n39R n39T n39z0 from zCons (mkMap (m := 0x38561) n3B n3L (by decide +kernel)) (zNil))
def n39C := (BC (C 1 2 512 [0x0]))
def n39X := cutIndex n39Z n39C
def n39t : Tabs := (n39C.flatten.map (mkCut true n39Z),[],[],[1,3,4,5,7,12,13,17,19],[0,2,6,8,9,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 1 9 23 n39X := mkDagCfgOf n39B n39tp (cutIndex_flat _ _) (by decide +kernel)
def n39w : Code := (J (J (V 295) (V 317)) (J (J (V 152) (V 198)) (J (V 243) (V 276))))
def n39d4 := F Wd 301 (Y n39w 317 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 5 := by
  have f4 := S n39cfg (nx := B []) (nl := 0) (Z n39T 3) rfl rfl
  have q4 : L n39T 4 n39d4 := (f4 n39d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n39B q4 (by decide +kernel)
def n40T := 0xbe00be00be00be
def n40R : List Nat := [0,1,2,3]
def n40E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n40B : Bp n40T n40R n40E := by decide +kernel
def n40z0 : List SliceD := [(0x5555,4,[1,2,3],false)]
def n40Z : List SliceD := n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : GoodSlices n40R n40T n40Z :=
  (show GoodSlices n40R n40T n40z0 from zCons (mkMap (m := 0x6420) n4B n4L (by decide +kernel)) (zNil))
def n40C := (BC (C 5 2097152 24 [0x10004680022c0010a0008200000]))
def n40X := cutIndex n40Z n40C
def n40t : Tabs := (n40C.flatten.map (mkCut true n40Z),[],[],[1,2,3,4,5,7],[0,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 5 6 10 n40X := mkDagCfgOf n40B n40tp (cutIndex_flat _ _) (by decide +kernel)
def n40w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n40d4 := F Wd 301 (Y n40w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 5 := by
  have f4 := S n40cfg (nx := B []) (nl := 0) (Z n40T 3) rfl rfl
  have q4 : L n40T 4 n40d4 := (f4 n40d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact lowSearch n40B q4 (by decide +kernel)
def n41T := 0xef0be000ef0be
def n41R : List Nat := [0,1,2,3,4]
def n41E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,4,20)]
theorem n41B : Bp n41T n41R n41E := by decide +kernel
def n41z0 : List SliceD := [(0x55555555,5,[2,1,3,4],false),(0x22222222,3,[3,2,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,5,[0,2,4,3],false),(0xffff,6,[3,1,0,2],true),(0x88888888,3,[3,2,4],false),(0x330033,3,[0,2,4],false),(0xff0000ff,5,[0,1,2,3],false)]
def n41z1 : List SliceD := [(0xff,4,[1,2,0],true)]
def n41Z : List SliceD := (n41z0 ++ n41z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : GoodSlices n41R n41T n41Z :=
  (zAppend (show GoodSlices n41R n41T n41z0 from zCons (mkMap (m := 0x86350) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x63401) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x86402) n10B n10L (by decide +kernel)) (zCons (mkMap (m := 0x68512) n15B n15L (by decide +kernel)) (zCons (mkMap (m := 0x2856) n27B n27L (by decide +kernel)) (zCons (mkMap (m := 0x63411) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x60402) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x88642) n40B n40L (by decide +kernel)) (zNil))))))))) (show GoodSlices n41R n41T n41z1 from zCons (mkMap (m := 0x436) n4B n4L (by decide +kernel)) (zNil)))
def n41C := (BC (C 9 67108864 19 [0x1c000004000000c00000800000000000050000018000002000000400000]))
def n41X := cutIndex n41Z n41C
def n41t : Tabs := (n41C.flatten.map (mkCut true n41Z),[],[],[1,2,3,4,5,7,12,13,14,15,17,18,19],[0,6,8,9,10,11,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 9 13 19 n41X := mkDagCfgOf n41B n41tp (cutIndex_flat _ _) (by decide +kernel)
def n41w : Code := (J (J (V 295) (V 317)) (J (J (V 152) (V 198)) (J (V 243) (V 276))))
def n41h : Code := (J (J (J (J (J (V 6) (V 7)) (J (V 8) (V 9))) (V 2)) (V 5)) (J (J (V 3) (V 0)) (J (V 1) (V 4))))
def n41d6 := F Wd 301 (Y n41w 317 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 7 := by
  have f6 := S n41cfg (nx := B []) (nl := 0) (Z n41T 5) rfl rfl
  have q6 : L n41T 6 n41d6 := (f6 n41d6 (Y n41h 9 16 [0x144a50aa950b2ccc05965df7dfeb2fbfbbeb]) (by decide +kernel))
  exact lowSearch n41B q6 (by decide +kernel)
def n42T := 0xaee0aee0aee0aee
def n42R : List Nat := [0,1,2,3]
def n42E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n42B : Bp n42T n42R n42E := by decide +kernel
def n42Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : GoodSlices n42R n42T n42Z :=
  zNil
def n42C := (BC [])
def n42X := cutIndex n42Z n42C
def n42t : Tabs := (n42C.flatten.map (mkCut true n42Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 0 8 8 n42X := mkDagCfgOf n42B n42tp (cutIndex_flat _ _) (by decide +kernel)
def n42w : Code := (J (J (V 243) (V 276)) (J (V 317) (J (V 152) (V 198))))
def n42d3 := F Wd 301 (Y n42w 317 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 4 := by
  have f3 := S n42cfg (nx := B []) (nl := 0) (Z n42T 2) rfl rfl
  have q3 : L n42T 3 n42d3 := (f3 n42d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n42B q3 (by decide +kernel)
def n43T := 0xef0ae000ef0ae
def n43R : List Nat := [0,1,2,3,4]
def n43E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9),(4,5,21)]
theorem n43B : Bp n43T n43R n43E := by decide +kernel
def n43z0 : List SliceD := [(0x55555555,5,[2,3,1,4],false),(0x22222222,3,[3,2,4],false),(0x33333333,5,[2,3,4,0],false),(0xcccccccc,5,[0,2,4,3],false),(0xff00ff,4,[0,1,4,2],false),(0xffff,5,[1,3,0,2],true),(0x88888888,3,[3,2,4],false),(0x3333,3,[0,3,2],true)]
def n43Z : List SliceD := n43z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok : GoodSlices n43R n43T n43Z :=
  (show GoodSlices n43R n43T n43z0 from zCons (mkMap (m := 0x84370) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0x63401) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x65209) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x68512) n15B n15L (by decide +kernel)) (zCons (mkMap (m := 0x60842) n42B n42L (by decide +kernel)) (zCons (mkMap (m := 0x4836) n15B n15L (by decide +kernel)) (zCons (mkMap (m := 0x63411) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x4603) n2B n2L (by decide +kernel)) (zNil)))))))))
def n43C := (BC (C 12 33554432 20 [0x480021340011a8000008000006000005400114000000100062e000006000002000000400000]))
def n43X := cutIndex n43Z n43C
def n43t : Tabs := (n43C.flatten.map (mkCut true n43Z),[],[[]],[1,2,3,5,7,12,13,14,15,17,18,19],[0,4,6,8,9,10,11,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp : TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg : Cf n43R n43T n43E n43t 12 12 20 n43X := mkDagCfgOf n43B n43tp (cutIndex_flat _ _) (by decide +kernel)
def n43w : Code := (J (J (V 198) (J (V 152) (V 243))) (J (J (J (V 286) (V 290)) (V 276)) (J (J (J (V 17) (V 302)) (V 295)) (J (V 301) (J (J (V 5) (V 317)) (V 3))))))
def n43d3 := F Wd 301 ((U 512 56 [0x914798c03]).take 4)
def n43x3 := (B n43d3)
def n43d4 := F Wd 301 (Y n43w 317 512 [0x6e470f708f71b89cd14e887f])
def n43x4 := (B n43d4)
def n43d5 := F Wd 301 (Y n43w 317 512 [0xd8dc3dcdc27bb8437b85f])
def n43x5 := (B n43d5)
def n43d6 := F Wd 301 (Y n43w 317 512 [0xddc2])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L : Lo n43R n43T 7 := by
  have f3 := S n43cfg (nx := B []) (nl := 0) (Z n43T 2) rfl rfl
  have q3 : L n43T 3 n43d3 := (f3 n43d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n43d3.length := by decide +kernel
  have f4 := S n43cfg (nx := n43x3) q3 e3 rfl
  have q4 : L n43T 4 n43d4 := (f4 n43d4 (U 16 128 [0xccc]) (by decide +kernel))
  have e4 : 5 = n43d4.length := by decide +kernel
  have f5 := S n43cfg (nx := n43x4) q4 e4 rfl
  have q5 : L n43T 5 n43d5 := (f5 n43d5 (U 32 102 [0x2e306000042013c6d00a0c0098d5a96a2388418d6a]) (by decide +kernel))
  have e5 : 4 = n43d5.length := by decide +kernel
  have f6 := S n43cfg (nx := n43x5) q5 e5 rfl
  have q6 : L n43T 6 n43d6 := (f6 n43d6 (U 16 128 [0x31913c99931de120201807212807200503155f010505500500]) (by decide +kernel))
  exact lowSearch n43B q6 (by decide +kernel)
def n44T := 0x2444a0002444a
def n44R : List Nat := [0,1,2,3,4]
def n44E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,3,19)]
theorem n44B : Bp n44T n44R n44E := by decide +kernel
def n44z0 : List SliceD := [(0xcccccccc,5,[2,3,0,4],false),(0xf0f0f0f,6,[0,1,4,3],false),(0xffff,5,[0,2,3,1],false),(0xc0c0c0c,4,[0,3,4],false),(0xcc00cc,4,[0,2,4],false)]
def n44Z : List SliceD := n44z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok : GoodSlices n44R n44T n44Z :=
  (show GoodSlices n44R n44T n44z0 from zCons (mkMap (m := 0x84216) n33B n33L (by decide +kernel)) (zCons (mkMap (m := 0x68052) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x6492) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x64012) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x60412) n4B n4L (by decide +kernel)) (zNil))))))
def n44C := (BC (C 5 33554432 20 [0x4000004000004000001800000000000]))
def n44X := cutIndex n44Z n44C
def n44t : Tabs := (n44C.flatten.map (mkCut true n44Z),[],[],[1,3,6,10,14,17],[0,2,4,5,7,8,9,11,12,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp : TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg : Cf n44R n44T n44E n44t 5 6 26 n44X := mkDagCfgOf n44B n44tp (cutIndex_flat _ _) (by decide +kernel)
def n44w : Code := (J (J (V 295) (V 317)) (J (J (V 152) (V 198)) (J (V 243) (V 276))))
def n44h : Code := (J (J (J (J (V 4) (V 5)) (V 2)) (V 1)) (J (V 3) (V 0)))
def n44d6 := F Wd 301 (Y n44w 317 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L : Lo n44R n44T 7 := by
  have f6 := S n44cfg (nx := B []) (nl := 0) (Z n44T 5) rfl rfl
  have q6 : L n44T 6 n44d6 := (f6 n44d6 (Y n44h 5 8 [0x2aaab5412afffffff55924aaff]) (by decide +kernel))
  exact lowSearch n44B q6 (by decide +kernel)
def n45T := 0x26e0000026e
def n45R : List Nat := [0,1,2,3,4]
def n45E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,2,10),(4,1,17)]
theorem n45B : Bp n45T n45R n45E := by decide +kernel
def n45z0 : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[2,0,1,4],false),(0xffff,7,[0,1,2,3],false),(0xaaaa,4,[2,3,1],true),(0xf000f0,4,[0,1,4],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n45Z : List SliceD := n45z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok : GoodSlices n45R n45T n45Z :=
  (show GoodSlices n45R n45T n45z0 from zCons (mkMap (m := 0x86531) n28B n28L (by decide +kernel)) (zCons (mkMap (m := 0x86142) n37B n37L (by decide +kernel)) (zCons (mkMap (m := 0x80375) n20B n20L (by decide +kernel)) (zCons (mkMap (m := 0x8642) n25B n25L (by decide +kernel)) (zCons (mkMap (m := 0x4271) n24B n24L (by decide +kernel)) (zCons (mkMap (m := 0x60142) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x6142) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x563) n0B n0L (by decide +kernel)) (zNil)))))))))
def n45C := (IC 16 (BC (C 16 33554432 20 [0xc000005000001a000ccd00065680023b400111800000d000626800213400101a00044d000208000002000000000000400000])) (BC (C 1 33554432 20 [0x1c00000])))
def n45X := cutIndex n45Z n45C
def n45t : Tabs := (n45C.flatten.map (mkCut true n45Z),[],[],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp : TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg : Cf n45R n45T n45E n45t 17 6 26 n45X := mkDagCfgOf n45B n45tp (cutIndex_flat _ _) (by decide +kernel)
def n45w : Code := (J (J (V 295) (V 317)) (J (J (V 152) (V 198)) (J (V 243) (V 276))))
def n45h : Code := (J (J (V 9) (J (V 1) (V 3))) (J (J (J (J (V 16) (V 17)) (J (V 6) (J (V 4) (V 5)))) (V 2)) (J (V 0) (J (J (J (V 7) (V 8)) (J (V 10) (V 11))) (J (J (V 12) (V 13)) (J (V 14) (V 15)))))))
def n45d7 := F Wd 301 (Y n45w 317 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45L : Lo n45R n45T 8 := by
  have f7 := S n45cfg (nx := B []) (nl := 0) (Z n45T 6) rfl rfl
  have q7 : L n45T 7 n45d7 := (f7 n45d7 (Y n45h 17 32 [0x1c50359f8f37ddc01ade7dddb5d185aceaa1db4a57299]) (by decide +kernel))
  exact lowSearch n45B q7 (by decide +kernel)
def n46T := 0x7b2000007b2
def n46R : List Nat := [0,1,2,3,4]
def n46E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,1,17)]
theorem n46B : Bp n46T n46R n46E := by decide +kernel
def n46z0 : List SliceD := [(0xcccccccc,6,[0,2,3,4],false),(0xffff,8,[0,1,2,3],false),(0xcccc,5,[0,2,3],false)]
def n46Z : List SliceD := n46z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46Z_ok : GoodSlices n46R n46T n46Z :=
  (show GoodSlices n46R n46T n46z0 from zCons (mkMap (m := 0x86412) n38B n38L (by decide +kernel)) (zCons (mkMap (m := 0x8642) n31B n31L (by decide +kernel)) (zCons (mkMap (m := 0x6412) n12B n12L (by decide +kernel)) (zNil))))
def n46C := (IC 16 (BC (C 16 16777216 21 [0x50004440000050006350006250006050004250004050002350002050006a500069800000500061500043500041000000])) (BC (C 5 8388608 22 [0x50006ba000d140019a80032500046])))
def n46X := cutIndex n46Z n46C
def n46t : Tabs := (n46C.flatten.map (mkCut true n46Z),[],[],[1,4,5,7,8,9,10],[0,2,3,6,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46tp : TabsP true n46R n46T n46t :=
  mkTabsP (cutsGood n46Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46cfg : Cf n46R n46T n46E n46t 21 7 25 n46X := mkDagCfgOf n46B n46tp (cutIndex_flat _ _) (by decide +kernel)
def n46w : Code := (J (J (V 295) (V 317)) (J (J (V 152) (V 198)) (J (V 243) (V 276))))
def n46h : Code := (J (J (J (J (J (V 8) (V 9)) (J (V 10) (V 11))) (J (J (V 12) (V 13)) (J (V 15) (V 16)))) (J (J (J (V 17) (V 18)) (J (V 19) (V 20))) (J (J (V 21) (J (V 1) (V 2))) (J (J (V 3) (V 5)) (J (V 6) (V 7)))))) (J (V 14) (J (V 0) (V 4))))
def n46d8 := F Wd 301 (Y n46w 317 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46L : Lo n46R n46T 9 := by
  have f8 := S n46cfg (nx := B []) (nl := 0) (Z n46T 7) rfl rfl
  have q8 : L n46T 8 n46d8 := (f8 n46d8 (Y n46h 21 32 [0x1eabfaafd3d729bd7dc989f1b3aafa10ec6c85a006fe]) (by decide +kernel))
  exact lowSearch n46B q8 (by decide +kernel)
def n47T := 0x24152000b515f000
def n47R : List Nat := [0,1,2,3,4,5]
def n47E : List (Nat × Nat × Nat) := [(0,16,17),(1,20,22),(2,8,12),(3,4,12),(4,0,16),(5,12,44)]
theorem n47B : Bp n47T n47R n47E := by decide +kernel
def n47z0 : List SliceD := [(0x5555555555555555,8,[1,3,2,5,4],false),(0x3333333333333333,6,[5,0,3,2,4],false),(0xf0f0f0f0f0f0f0f0,8,[5,0,4,1,3],false),(0xff00ff00ff00ff00,9,[1,5,0,4,2],false),(0xffff0000ffff0000,9,[5,1,2,3,0],false),(0xffffffff,6,[1,2,0,4,3],false),(0x9999999999999999,5,[4,2,3,0,5],false),(0x1111111111111111,4,[5,3,2,4],false)]
def n47z1 : List SliceD := [(0x4444444444444444,5,[4,3,5,2],false),(0xa5a5a5a5a5a5a5a5,7,[5,1,0,3,4],false),(0x5050505050505050,5,[3,4,5,1],false),(0xaa55aa55aa55aa55,7,[1,5,0,2,4],false),(0x5500550055005500,6,[2,1,4,5],false),(0x5555000055550000,4,[5,1,3,2],true),(0x55555555,5,[3,2,1,4],true),(0x5555555500000000,4,[2,1,3,4],false)]
def n47z2 : List SliceD := [(0xc3c3c3c3c3c3c3c3,7,[1,3,0,4,5],false),(0x3030303030303030,5,[4,0,5,3],true),(0x3300330033003300,4,[5,0,4,2],false),(0xcc00cc00cc00cc00,5,[2,0,4,5],false),(0x3333000033330000,5,[5,3,2,0],false),(0xcccc0000cccc0000,5,[0,3,5,2],false),(0xcccccccc,5,[2,0,4,3],false),(0x3333333300000000,5,[0,3,4,2],false)]
def n47z3 : List SliceD := [(0xf000f000f000f000,5,[0,1,4,5],true),(0xf0f00f0ff0f00f0f,8,[3,0,5,1,2],false),(0xf0f00000f0f00000,7,[3,0,5,1],false),(0xf0f0f0f0,4,[1,0,4,3],true),(0xf0f0f0f000000000,5,[3,4,0,1],false),(0xff0000ffff0000ff,9,[1,5,0,2,3],false),(0xff000000ff000000,8,[1,5,0,2],false),(0xff00ff00,5,[0,4,1,2],true)]
def n47z4 : List SliceD := [(0xff00ff0000000000,6,[0,2,4,1],false),(0xffff0000,5,[1,2,3,0],false),(0xffff000000000000,7,[2,3,1,0],false),(0x1010101010101010,3,[4,3,5],false),(0x4400440044004400,4,[4,5,2],false),(0x44444444,4,[4,3,2],false),(0x50505050,3,[3,4,1],false),(0x5500000055000000,3,[5,1,2],true)]
def n47z5 : List SliceD := [(0x55005500,4,[2,1,4],true),(0x5555000000000000,3,[3,1,2],true),(0x3030000030300000,4,[0,5,3],true),(0x3030303000000000,4,[3,4,0],false),(0x3300000033000000,3,[5,0,2],true),(0xcc000000cc000000,4,[0,5,2],false),(0xcc00cc00,4,[0,4,2],true),(0xcccc0000,4,[0,3,2],false)]
def n47z6 : List SliceD := [(0x3333000000000000,4,[0,2,3],false),(0xf0000000f0000000,4,[1,5,0],true),(0xf0f00000,3,[1,0,3],true),(0xf0f0000000000000,4,[0,3,1],false),(0xff000000,4,[0,1,2],true),(0xff00000000000000,5,[0,2,1],false)]
def n47Z : List SliceD := ((n47z0 ++ (n47z1 ++ n47z2)) ++ ((n47z3 ++ n47z4) ++ (n47z5 ++ n47z6)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47Z_ok : GoodSlices n47R n47T n47Z :=
  (zAppend (zAppend (show GoodSlices n47R n47T n47z0 from zCons (mkMap (m := 0x8b5730) n17B n17L (by decide +kernel)) (zCons (mkMap (m := 0x3b7904) n21B n21L (by decide +kernel)) (zCons (mkMap (m := 0x37b184) n29B n29L (by decide +kernel)) (zCons (mkMap (m := 0x491b36) n34B n34L (by decide +kernel)) (zCons (mkMap (m := 0x31974a) n35B n35L (by decide +kernel)) (zCons (mkMap (m := 0x9b536) n36B n36L (by decide +kernel)) (zCons (mkMap (m := 0xa26588) n39B n39L (by decide +kernel)) (zCons (mkMap (m := 0x395700) n3B n3L (by decide +kernel)) (zNil))))))))) (zAppend (show GoodSlices n47R n47T n47z1 from zCons (mkMap (m := 0x625810) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x3b9757) n41B n41L (by decide +kernel)) (zCons (mkMap (m := 0x642180) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x5b7937) n43B n43L (by decide +kernel)) (zCons (mkMap (m := 0x871350) n6B n6L (by decide +kernel)) (zCons (mkMap (m := 0x217940) n10B n10L (by decide +kernel)) (zCons (mkMap (m := 0x83570) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x196350) n9B n9L (by decide +kernel)) (zNil))))))))) (show GoodSlices n47R n47T n47z2 from zCons (mkMap (m := 0xa94336) n44B n44L (by decide +kernel)) (zCons (mkMap (m := 0x738104) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x371904) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x871314) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x315708) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x615813) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x79314) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x174903) n18B n18L (by decide +kernel)) (zNil))))))))))) (zAppend (zAppend (show GoodSlices n47R n47T n47z3 from zCons (mkMap (m := 0x971143) n26B n26L (by decide +kernel)) (zCons (mkMap (m := 0x6b2b85) n45B n45L (by decide +kernel)) (zCons (mkMap (m := 0x612185) n25B n25L (by decide +kernel)) (zCons (mkMap (m := 0x78124) n23B n23L (by decide +kernel)) (zCons (mkMap (m := 0x152187) n22B n22L (by decide +kernel)) (zCons (mkMap (m := 0x4bb936) n46B n46L (by decide +kernel)) (zCons (mkMap (m := 0x411936) n31B n31L (by decide +kernel)) (zCons (mkMap (m := 0x51872) n11B n11L (by decide +kernel)) (zNil))))))))) (show GoodSlices n47R n47T n47z4 from zCons (mkMap (m := 0x171482) n30B n30L (by decide +kernel)) (zCons (mkMap (m := 0x17538) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x115368) n14B n14L (by decide +kernel)) (zCons (mkMap (m := 0x624100) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x421610) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x25610) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x42160) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x211740) n2B n2L (by decide +kernel)) (zNil)))))))))) (zAppend (show GoodSlices n47R n47T n47z5 from zCons (mkMap (m := 0x61350) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x112740) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x516102) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x152107) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x211604) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x411613) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x51612) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x15613) n0B n0L (by decide +kernel)) (zNil))))))))) (show GoodSlices n47R n47T n47z6 from zCons (mkMap (m := 0x116503) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x411126) n24B n24L (by decide +kernel)) (zCons (mkMap (m := 0x16124) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x114163) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x11652) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x111462) n12B n12L (by decide +kernel)) (zNil))))))))))
def n47C := (IC 112 (IC 48 (IC 16 (BC (C 16 268435456 18 [0x8000000280000004000004c000001400000c8000004400000b000000380000034000009c000008c000006c000003c0000048000001c00000])) (IC 16 (BC (C 16 268435456 18 [0x740000064000000c000000d0006b8800000d40000008000000d000420d0004130000005c00000c4000006000000750008b5000000])) (BC (C 16 268435456 18 [0x1000809800000a4000006a065663100044890006959000475d000435a08e4712084854d0004754000001100085900000009000652000000])))) (IC 32 (IC 16 (BC (C 16 268435456 18 [0x89000600a047656d00047cc00000250008b7a0416b89000627a06b410a0654768000007a041407a04041ad00046020a28a02080886a06665])) (BC (C 16 268435456 18 [0xa8000008a08069a1000207e041237e02341a0000000e0416b7e068237a060417a041600e06b4125000895e060437a0416869000657a06841]))) (IC 16 (BC (C 16 268435456 18 [0x860846151000687d00041bc00000b4000007d000680e041800e08041010004094000005800000b9000237d000236500087150006b7a08c41])) (BC (C 16 268435456 18 [0xe0a28b160a06b190006275000420e080420e042801100086760ae420e0b042b8000007c000008400000ac000000e0b04124000008500061]))))) (IC 64 (IC 32 (IC 16 (BC (C 16 134217728 18 [0x1c0d717e81a1ac480023fa0406bf40d680a4001985056a38a0af47f40d685c40011aa800107a0426bec116d7840010c7045b58d0008b])) (BC (C 16 268435456 18 [0x20a680550002295000233208d4421000230e0a06b7a08e422d0008b7a08c4281000430e0a26b1208584bd000201000000750006b7000000]))) (IC 16 (BC (C 16 134217728 18 [0x82000d60822203b05645b9000680415d01e8219081056c021000415c0c116b822d1dc8003139000615c116d6b81a22fd035217a08542])) (BC (C 16 268435456 18 [0x31000400e0b06b7a0826b890006b7a08e400100082110008401000830208883a100044390006b7a060427a042607e08823160a36b760a08b])))) (IC 32 (IC 16 (BC (C 16 134217728 18 [0xf411c8c381ad185023917a060680408115e81a181d04335fa06846f408cd00400228705935fa08268140448fe8119afd035a30100088])) (BC (C 16 268435456 18 [0xd0000005d00060010006a0e0b2460900022160b26b850006821000460e0806b7608b600e06b807a08960020b2400e0466b5e04360510006b]))) (IC 16 (BC (C 16 268435456 18 [0xe0b2207d0006b40000000d0008375000600e080230e023805d000640e020800d00080760a9602c00000c0000000e0a98051000620d00046])) (BC (C 7 268435456 18 [0xd000844d000600d000230e0b223890004645000680d00020]))))))
def n47X := cutIndex n47Z n47C
def n47t : Tabs := (n47C.flatten.map (mkCut true n47Z),[],[[]],[12,13,14,15,16,18,20,24,26,28,29,31,45,48,50,52,58,61],[0,1,2,3,4,5,6,7,8,9,10,11,17,19,21,22,23,25,27,30,32,33,34,35,36,37,38,39,40,41,42,43,44,46,47,49,51,53,54,55,56,57,59,60,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47tp : TabsP true n47R n47T n47t :=
  mkTabsP (cutsGood n47Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47cfg : Cf n47R n47T n47E n47t 231 18 46 n47X := mkDagCfgOf n47B n47tp (cutIndex_flat _ _) (by decide +kernel)
def n47w : Code := (J (J (J (J (J (V 184) (V 236)) (V 302)) (J (V 303) (J (J (V 197) (J (J (J (V 214) (V 217)) (V 76)) (J (V 180) (J (V 237) (V 87))))) (J (J (V 97) (J (V 84) (V 127))) (J (J (V 174) (J (V 116) (V 153))) (V 218)))))) (J (J (V 152) (J (V 304) (J (J (J (J (V 242) (V 70)) (V 275)) (J (J (V 139) (V 165)) (J (V 170) (V 185)))) (J (J (J (J (V 52) (V 53)) (J (V 61) (V 171))) (J (J (V 203) (V 204)) (J (V 211) (V 213)))) (V 224))))) (V 243))) (J (J (V 276) (V 299)) (J (J (J (V 105) (V 301)) (J (V 295) (V 317))) (J (J (J (J (J (V 71) (J (J (V 221) (V 230)) (V 57))) (V 106)) (V 140)) (J (J (J (V 94) (J (V 133) (V 234))) (V 176)) (J (J (J (V 235) (V 305)) (J (J (V 300) (V 55)) (V 137))) (J (J (V 207) (V 215)) (J (J (V 63) (V 64)) (J (V 69) (V 136))))))) (V 198)))))
def n47h : Code := (J (J (J (J (J (V 9) (V 61)) (J (J (V 40) (V 20)) (J (V 85) (J (J (V 100) (V 79)) (J (V 125) (J (J (J (J (V 227) (V 230)) (V 47)) (V 19)) (V 55))))))) (J (J (V 11) (V 13)) (V 7))) (J (J (V 3) (J (J (V 16) (J (V 86) (J (J (J (J (V 58) (V 70)) (J (V 72) (V 73))) (J (J (V 117) (V 121)) (J (V 126) (V 187)))) (J (J (J (V 203) (V 226)) (V 39)) (J (V 43) (V 87)))))) (J (V 8) (V 45)))) (J (V 231) (J (J (J (V 74) (J (V 15) (J (J (V 92) (J (J (J (V 219) (V 17)) (V 103)) (V 22))) (J (V 28) (V 141))))) (V 81)) (J (J (J (V 134) (J (J (V 156) (V 210)) (J (J (V 90) (V 98)) (J (V 127) (V 139))))) (J (J (J (J (J (V 109) (V 119)) (J (V 137) (V 143))) (J (J (V 164) (V 171)) (J (V 172) (V 173)))) (J (J (J (V 178) (V 180)) (J (V 191) (V 194))) (J (J (V 195) (V 208)) (J (V 228) (J (V 18) (V 30)))))) (J (J (J (J (J (V 44) (V 50)) (J (V 52) (V 56))) (J (J (V 64) (V 69)) (J (V 75) (V 93)))) (J (J (J (V 113) (V 115)) (J (V 122) (V 129))) (J (J (V 154) (V 157)) (J (V 161) (V 177))))) (J (J (J (J (V 184) (V 186)) (J (V 190) (V 193))) (J (J (V 197) (V 201)) (J (V 202) (V 209)))) (J (J (J (V 218) (V 221)) (J (V 222) (V 223))) (J (J (V 225) (J (V 48) (V 49))) (J (J (V 68) (V 76)) (J (V 95) (V 96))))))))) (V 10)))))) (J (J (J (V 46) (J (J (V 1) (J (J (J (J (J (J (J (J (V 104) (V 106)) (J (V 108) (V 116))) (J (J (V 123) (V 132)) (J (V 142) (V 145)))) (J (J (J (V 146) (V 147)) (J (V 148) (V 150))) (J (J (V 151) (V 152)) (J (V 153) (V 155))))) (J (J (J (J (V 158) (V 159)) (J (V 160) (V 163))) (J (J (V 167) (V 168)) (J (V 169) (V 183)))) (J (J (J (V 192) (V 198)) (J (V 200) (V 205))) (J (J (V 212) (V 213)) (J (V 216) (V 217)))))) (V 54)) (J (V 99) (V 77))) (J (J (V 128) (J (V 42) (V 97))) (J (J (V 63) (V 214)) (J (J (V 23) (V 35)) (J (V 60) (V 82))))))) (V 6))) (V 0)) (J (J (J (J (V 41) (J (J (J (J (J (V 102) (V 112)) (J (V 133) (V 149))) (J (J (V 179) (V 181)) (V 120))) (V 36)) (J (J (J (V 138) (J (V 27) (V 80))) (J (J (V 91) (V 114)) (J (V 175) (V 185)))) (J (J (J (V 199) (J (V 29) (V 89))) (J (J (V 105) (V 130)) (J (V 131) (V 135)))) (J (J (J (V 165) (V 176)) (J (V 182) (V 188))) (J (J (V 189) (V 207)) (J (V 224) (V 229)))))))) (V 37)) (J (V 12) (J (V 32) (J (V 34) (J (V 21) (J (J (V 33) (V 94)) (V 65))))))) (J (J (J (V 2) (J (V 14) (J (J (V 51) (J (J (V 62) (V 84)) (V 25))) (V 26)))) (J (J (J (J (J (V 31) (V 118)) (J (V 196) (J (V 110) (V 211)))) (J (V 57) (J (J (J (V 66) (V 67)) (J (V 78) (V 136))) (J (J (V 144) (V 170)) (J (V 206) (V 220)))))) (J (V 59) (V 83))) (J (J (V 101) (J (J (J (J (J (V 38) (V 53)) (J (V 71) (V 88))) (J (J (V 107) (V 111)) (J (V 124) (V 140)))) (J (J (J (V 162) (V 166)) (J (V 204) (V 215))) (V 174))) (V 24))) (V 5)))) (V 4)))))
def n47d3 := F Wd 301 ((U 256 64 [0x8c6a4739]).take 4)
def n47x3 := (B n47d3)
def n47d4 := F Wd 301 (Y n47w 317 512 [0x557e4e809e38c1e77d2afcdb8e3532d8da8b437f3c4d796de0993c78bfb732ee294e9a38c1e296de35879d056861d4e836e3196e7ea6ff271c6a0a78d61c03b,0x1afcd82b94c0795a289af4a9af9e935006de269d904bc4d3b20bc8d5cf0e5b1cfcf2b43393d5d0fb1ae4efa])
def n47x4 := (B n47d4)
def n47d5_0 := F Wd 301 (Y n47w 317 512 [0x19e3c1c6471c53f399771494f591710c1e2929e3514fce3cdc53f38eb7879d209c75bccb7df5c61d4eef6d0c67b9d209c632dccfa9b9f9ea3004e383e53e1c03b,0xdf9c6722e82b7c718bc68e35c079d3e954fc9c71a9d3051f8e317bde6b013ee9d4f573c1ae0eb73335eaa4c552bed9253e97da53e91dcf14f96de29f237ee29f,0x547175e872ef684c04f1c73a5cbbf4df5cf12fd7ad21f6c55faea3f9d2afb6a74a77ee3393de784329ee74fa553f271d64eef4977c4ba0aa029d3015be78e38,0x4cd6552ec825309d2f14e81df7066b2a976417914e81cf714fa553f3d29800dfb839ba])
def n47d5_1 := F Wd 301 (Y n47w 317 512 [0x14a0aeade795a28335e9466be7a53e954fc3129f4aa7e2fb694c3b4866a0aa46eaa72eaa5cfb0210362a82ba8833a550368a78a7d2a9f9e94c01b78bab97ee3,0x34fa3bfc5303b8279d3a0dd453a05d45ce2dfd78deb6dad769815cf137b6953b])
def n47d5 := (n47d5_0 ++ n47d5_1)
def n47x5 := (I 64 (B n47d5_0) (B n47d5_1))
def n47d6_0 := F Wd 301 (Y n47w 317 512 [0xf94e94ef8e38a710eb30f3a70129df38e29de317ade74e010e29de33836dce9014e94e24ba53897838a7e7553b706723a9ddf5c6b81d4e9de318ee7beb90c01b,0x40497794e9be38e2ef19c8bbc862f1710d701e6bc02077de74e821df1c714f8ce453e4317bde7757219ef3ab0103c2f793ee9d4e9f553e029e2921fd54e30929,0x2abaef5d5beb9e1252029d29c5fba1c6471c53aeeaa7e719c5c9ddf5c8653dce9de929df129d0552029c714fce33914e80c5eb2757bd255ef850bc028f17412e,0x6efae494c3e74a7412e94e86e21de628ef526d477ef238c5e7480a71c53f38ce16f73a74b129ddd253aba])
def n47d6_1 := F Wd 301 (Y n47w 317 512 [0x601bca3859e871804bbeba1de62a9f04f1c73a70b3d0ef6c4bbeba5343faa9f32719c99df1c65fdce9d0bba53a0d4da5386eaa765d54e967a53a0621ded84317,0x1a6137a7d7812921fd54ff6954d0f37a4c028ef6c55df5d477e74abbdb453c53e02d4538bf78a74129f29d2f14e81f3714e81ef714e81e3714e82f229db872dc1,0x314e72ed54e6e6d54e6e954e2ebd29cbbda5deb6da1c06c42df7aae02b7b6574bbd5fb4df5cf12ef6d25df5eb4514e1baa9d97553e954cde987cf4a740c4a60a,0xd386e94ecba53a077045d055ce9dfd7])
def n47d6_2 := F Wd 301 (Y n47w 317 512 [0x693bf80a79d3a02c8a740ef14e857514e70ed295539b7b4a7347694e82a9de8ee94e66efe29de929df0c8a743b43])
def n47d6 := (n47d6_0 ++ (n47d6_1 ++ n47d6_2))
def n47x6 := (I 64 (B n47d6_0) (I 64 (B n47d6_1) (B n47d6_2)))
def n47d7_0 := F Wd 301 (Y n47w 317 512 [0xc55e2073de757bc81d3a9d3bd54ef010f0f3ab380514ef1d6f3a7790c6db9d380494ef29d29c5b838a778ce453bc862f1d4eacef218ee74ef18c373a7790c33b,0x11c53bc67229de43178a710d72b2757a09578050bde51e2ef21c55ef2391578bd90bde5580f35ef2077de756740a16779478a7790e2acf91cbde74e80e29c435c,0xddd45b9deaa718aa701477b62aefae494ef29d29c5b894ef8e38a778ce453bc862eb93a7790ca3b9d3bc89fb9d5ef226ee75677a4ab3be1453a094e01253bca7,0x1a77a936aa77ef0929f29d29de4974a7796e253be38e29de43346c5e74ef24a7794e32dee74ef2196773a7790cabb9d3a0aa73a77e94e])
def n47d7_1 := F Wd 301 (Y n47w 317 512 [0x7cc4a77810efde253be74a7796929dfb91c73a75dfd29de6253bf7894fce94efdc1c53bc668d9c9d3bc660dce9de432fee74e87a53aef37a73537eaa77984317,0x1a718043bdb12efae94ef53eca29de48ddc53a1e94ea1fd54ef3154f80a78a7796a29de4978a74129d0fdc8a7791f3714ef23dee29de478dc53bc9790706bd0e,0x251e74e85de29c374a765d29de929caa743e253a5894eeebe29d03229d04a74154ef5e08a77a8f714c037954cde9c43aa9c2c5538eeaa7575e94efed2538efea,0x1ab3be19156743b515670dd2acecb822af7ab7653ab3e022d4d67180])
def n47d7_2 := F Wd 301 (Y n47w 317 512 [0x1ab39bfbf9d59ce1da5595559cdbda559cd1da559ccddfc559de8c2])
def n47d7 := (n47d7_0 ++ (n47d7_1 ++ n47d7_2))
def n47x7 := (I 64 (B n47d7_0) (I 64 (B n47d7_1) (B n47d7_2)))
def n47d8_0 := F Wd 301 (Y n47w 317 512 [0x4e4559c5ecac9d5ef4abde6103ceacef2bde7567412ace312acf80a29de438ab38bd915671561ef3ab3bc87db9d59de55bce9de438ea7567790c373ab3bc843b,0x9453bc67275677918373a7790c5e756743e2ace312ace017b275677915b73a7790d7275677914b73ab3bc8a1b9d59d0459c1af459de62559c028a7790e2acef2,0xceacef2426e7567791fb7359c1af459de62559de028ab3bc8b51e74e87c53834aa75dfd29de6253bc094efde1453bca78a7796e453be38e74ef219a373ab3bcc,0x1ab3a589567774956732b7f156740c8ab3bfb51567412ace82aacef5e95671808ab3bd6fb8ab3bd67b8ab3bd65b8ab3bd59b8ab3bd4db8ab3bd47b29d59de45a])
def n47d8_1 := F Wd 301 (Y n47w 317 512 [0x6acc3f6aab30ade4ab386e956765d2acef495672aace87cf2])
def n47d8 := (n47d8_0 ++ n47d8_1)
def n47x8 := (I 64 (B n47d8_0) (B n47d8_1))
def n47d9 := F Wd 301 (Y n47w 317 512 [0x1ab3834956743e2acef322acef014eacef28f3a7790e7567791c9d59de5ec9d59de5593ab3bc8f7])
def n47x9 := (B n47d9)
def n47d10 := F Wd 301 (Y n47w 317 512 [0x6acef2])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47L : Lo n47R n47T 11 := by
  have f3 := S n47cfg (nx := B []) (nl := 0) (Z n47T 2) rfl rfl
  have q3 : L n47T 3 n47d3 := (f3 n47d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n47d3.length := by decide +kernel
  have f4 := S n47cfg (nx := n47x3) q3 e3 rfl
  have q4 : L n47T 4 n47d4 := (f4 n47d4 (U 256 64 [0x8cb9e7e7e7e7b9]) (by decide +kernel))
  have e4 : 28 = n47d4.length := by decide +kernel
  have f5 := S n47cfg (nx := n47x4) q4 e4 rfl
  have q5 : L n47T 5 n47d5 := (A (f5 n47d5_0 (U 256 64 [0x483df60029290004000000a100a26e0000e9f5e8f4000008012e2e012e03030103032e8cf9fbf1eef0f1eceff05eedf0b9efedeeb908e7ecf2f38c05eae9e8e7,0xfdfd28fcfc00000000050500000000f6b9f0fafa4300000400f804282e044d2e0400000400f7044d2e044df7f6f8b9ee3d003d3d0000f63ded003d48]) (by decide +kernel)) (f5 n47d5_1 (U 512 56 [0xb0180bae05017d401fef87bbfa00f57fbd1fcea]) (by decide +kernel)))
  have e5 : 93 = n47d5.length := by decide +kernel
  have f6 := S n47cfg (nx := n47x5) q5 e5 rfl
  have q6 : L n47T 6 n47d6 := (A (f6 n47d6_0 (Y n47h 231 512 [0x185b38420441dcc4415f39810af023daf57f6befbfcabb592befb4eade88b371bb598297a9debc21087c210d7b7e19c99c82083399c82342939769a208f388208,0x5e6cfc678b3ed9eccfa67a33e59dedfb7bb3e1afb57beefbfffdbc195d5efb7933d59f8dd8dabeefbf7ab2b90f662a038701c879b7632a7084213b613810ee6,0x3eabe10f1d9cdf803405bea67f3aeafff2d5fe55bfe492d12679e29d4b44ea4925fec4492d124ea49249248befbe225fec4488890891111f7888492489cecfd6,0x23a0ad0660efd04662f6dfb5ab7e99d68f1d209e95bdb5a248911244925fec449112442490e1f1ffb7e02de3e3adb739b75e10843e10060fe1af6da38f9c8e1f,0x1207f53a9b0a684341da16d436a87f61096b084216e84eeb0868420ad430c3823585d7435e10d7a18761af75d7435f5f5f5ffffe0edeabe10b43ffff6bc70f8ef,0x1b6db6ea47f53f52b096fadb6915b488cf19e2f1f1c1b3ca1fdf86351cc185b7fc19ace74476660dfbdfe3ace759bc399bc3adfb09685b7edb0d6b614def26b5a,0x481111776888910f61b48198acb88888ced19899e1cc36cc4461cc40ccdb3987b76379b3b9848122d2afdb681b0d62adbf6da07f53a9a3f7dfdb717edb0c6b8,0x7ffe7f68c17a4ec5a9fcdae72edc72e696b7ee22905e55d49dbbd1c11856f6dfa2b762f6bd57ab6e6dfb68f5b68f5dbd731168ab75146ef91c41a429f388b3f6,0x3712992359234f7de5f7a0ad0064e1db1c6571e179634adbf7136ea24ddfa9f4182f57abaeba9f467ebace6e807d4089f447539cfd8bfcc17bf39fffff]) (by decide +kernel)) (A (f6 n47d6_1 (Y n47h 231 512 [0x39ce7c77f8e18ab7f8eb7fe106bffccf176f8b3451bfeeab7ffcb535e9efb83b77cc61a1ae1c35e108403ce61af9cda38f9cfdbf57d29ee1ee07833405ad05be,0x18db668f66f7ee3e6eea19b6e6e609aa12c9aadb6c2da9aa1085b6d1e32d07ab522eab6ea208baad33dd539ecbdd57510d1519684350f3731960ddcd7dbd9b39f,0x6e5eab9c8e73dfbffe473defdcbd5739fce4cf226ebfe42d6f8fc81adb739ce7bf7eaf57bdef7efdb6db9cf7cc2f9b1a6cdefdf23e73775df39ce6170f39ef9,0x19970e100e65e10842b3d6784e7084ee9c03cef2be77afb18a7bf7eb3df3116ce4ace489337c95be8d91b5fb6c91bee648d29efdc6f7bf61bd6dcf7ef473df267,0x1ae869933b9a60ceb697b274f1d69434e7fba137fa79cff7f86d5e86d7ddf6dabccd95c46fb853465a62d376ec6fc69734559ab2d68a335658d1366acada24cd5,0x16a76d3a68b308525aaf9ee0a662d9b306cd7534e5a1ed37681b4d5a3ed2a657beffdd2d3868734d9a04d3469979978f34a5a739cd5cfdefffc4e73fdcd9a16d9,0x6db7556e3b5a2311f9e208c46dde6ef19f11e239d77b11e232311cf11d77bce9eb441a74c411176f3aeaba9b8fcebaaeac46a14f9de734d7d2278c45fb6bb1ad,0xc6dafd406bdfbdb6c69bab6f7bf6db6e489f3117edbb2f6b5fa9fa40ea6fdb6165cdf5a22fd23ce22fdb5dad6b5f489eb7ced88bf6d30a6cb5bedad7d23cef,0x481fd4c2ea6fdb662de44209aa15355b616d983427f426b677ecefdb48baa7676b567755fa45fb6da437196aa5aad6a96a8c33555dab6c71afd416]) (by decide +kernel)) (f6 n47d6_2 (Y n47h 231 512 [0x39ebab9cdb6fdce6d0dad9ce73842731c78427385dd759cccce40fea6dfa361ada9b6db6cddbf5223ffa9b7e8d8636a6db6db366f98888cc663466236ccd8739,0xe613baeba10842109c270bae84e739ce109c2eba139ce6af084cbce739ce10842109c270b09c21384263c15e1057ce470c70edb871c7ace3cc7a3d1e038fd0f9,0xabd09a86ddfbe7591cf7cd01adc8fe6db7bf7c8e7be676f59cf7c837adb6739cc4673ce6dce6e48841dc2c1dc2174203c15e19]) (by decide +kernel))))
  have e6 : 142 = n47d6.length := by decide +kernel
  have f7 := S n47cfg (nx := n47x6) q6 e6 rfl
  have q7 : L n47T 7 n47d7 := (A (f7 n47d7_0 (Y n47h 231 512 [0x1f9cfe73fffff0c30c39ce7357ff57f9cfeef9fdd39fcfe73fc4fe73ff9cff4fce17cbae1d90be60623afaf0bc2e18787023e7c777ef0bc2ff91ece74e321711,0x30b8bbac758db57576fd3fb6db6dff94ae57a7f6db28a5dad3b8574f717d3ccdc888bcbdd0df7ff90e391673f11249bdb7cadf2b39ce739f87e1fcfe739fcc3,0x5d6d9ce4a6f23a5327b8fefdfacf7cba9b3d67be5d8d99e739ce739cb6d9592a82d96ed76eddbb6d536edbc8dd6d91fba99bf0c376edb6d5bd39cdb2a8c617,0xaa7835d70ec77b660623ff6e1423e44777ee3ac0dfeaf679a56156bb76edd8f18f1bb7739861bb6f236db6f3fbcbb9b23ce4a2845db6dfa7f6eb53651455aee6,0x24022a084a13baeba105a610ba109c2709dd75d09ce739ce1079b4ee85cb4dd09ce73793420f169ce73bae84ee85d742ded6e6ba10ba1742775d75d0d9ee80ec,0x26bc8b9af2be466bdfb20845d177d3646f66c8d5ed28a11c7145fbf7d976db7c37e7239d9e6945156fecd7bf6f96b6b7eddcb4b22225da4b79b7c2236fc4b22,0x3ff7b00a53fd8f07ff83c00b8002e00025f8c024dc70e1c38001c46efb623737b82488900071b951415c34d5c124d002d1c3a9122e8be468bbd19eec8ba2ef56,0x673c6f9bb761fbbffff2950fffbf59dfffffd1ffcffc9ef6edbef55fce7fcbef888888be2f982f5424a957aafbfc8bc952c2d64bdefbeb801103d52f7bc81e40,0x470ffaafff7fb5c7ffff917dc5a45e3a915b69e539ce739f87e1fcfe739fcc3f9cfe73ff9ffcfc30c30e739ccb3ff967f9cff3e7f939fcfe73fc4fe7fff9ff3,0x3fffffffe3e3adb6d2fbefb600df7fff97f9b91117f911bdb6da38e387c7fed80343fe03bdfedffffff016fff7f32afffbc71c7fbf8eb6ffdaaffff97ff3957,0x1a4d0424844d17cb68968e0959f7892813139838d08910e12398492d12d1b9244bed8dc9249249c2449f111a222225908242c12a0841c3e3f71fec7dbff016b8,0x6e357efda0da5294d56a941f7e972949a309c125a25a27c905c26d249a4d17cb6ab54a0fa54b9971abf4ad2dcb7e2688888a84a52160d25a25a248905249b709,0x183b7fc11aaa0c381b5c2b0476660ebff8ea18768ecccbae3b5c77faafffff82b5c7ff952bfe43e5ed7dc5b58fffa5f221c3e389f2470e343e3e3ed78306e0dcc,0x9429ac198e332e7d97e95cb72df8be22222a42592e104dfef8dcdc88deb0c5b9948dc842178f8e0d58a72aafbf086b066bb06e0dd60adf7f2e5cb0960f2d1cc1,0xf37bfc755aedcca5f34444444d17d42b4a529aad52829f0a62b40d843154a6afd2b4b618d6934504c098896896890112fc605249b7524d2f8be63bbd7e38ac7d,0x944f0e3c39041067228c9e2078e76904f104f562ef5562f9cf5d0e60f8f8f95f7183579585d599d58fbf0b6b83706c258ceccb9997efda5288eccc1e6f1450e,0x39c8919762222ec7c7c444cf0e616ccf080bb119cc447e1ff76358c47fc617133899c46ef87dc3086b091323e78b2720481209e209e62ec5dd93c672789e209e,0xc35a739cf306783983676111c19e0e60e60cf5b0481111763d1e8ce1076222231262044887b0bd1881fad207fc8179b0c06040c3da1cd10620489fc34964ef26,0x118937171117622341b681111158acb8888bfbc22b1e8f68e8c57116a31111111b562222233ccc115a44704663319e660ce739ce6231169e0e2d38339ce710611,0x6d2f9a268925a688bead356e66354be68888889a2fa85694a5355aa5fa5485706e65c6afd2b4b72d2682124225a25a248905249b709b40888bb1e8f78bf17111,0x16ee24ec979335b795d3fee75ba4771ff71917b8e917b8efdb55feb58368f0f6d71bb8ed1eef6fdb7f76e4749a08490888888924056949a4dfa54a8dca4dfa56d,0xc20475d5d00c71e1c8806199e17be178cff0bdfff146ffff8ab787f0bd6ffc71bfdaf9930ffa5e17ff98b6053ff2deac7feafffe9fffffdbfa3fff4fffe114d,0x157fde47dfbf57bdfbd5ef7ebd56db73736db414db96e6901901b17b16662f4320322dace199c3ea71d69f4191d061f4d1574031c787221366ace411afae41067,0xdb6876daaab558636f5a3b5edfbf6d1e2299d68748bf488cb0c748bf717adb5d2d6db1a6ad56188b6b4c45bf7eda3ceed89adf3d630d146ce6b568cdd515bba7,0x6cadefd7aadb6db9ad5a3db7eda3d699d68f1d2097bc9789ea4bd7e91497afd7aadb630df6dcd6ab6c36dacb64536db7eda9edfddadd557e90a89ea6debf7c29,0x73156cbd59b9b6e72aba8d377a0b662ed479a3ccc8397229cbdfa45397bf5c29b6db6f55ac22d698e5ed1e1eb7efdb569b6c29a413c4f581b4adedbf62ccc5ed,0xd6ad9d98796ad21db6369db39dbf7eecf682ded9d20b18768efd22d1dfaf55b6db5ab6d199c45ab4916d898b1da58dddbf7ee5a0b7b5bbdfbe7acf7cc6dbacf7,0x7ffe73fffffa311c7f77fdffff36ffda3ff9f918463645d73bc33e64c70819ce73c38c1c1f245abb3b23b8f7720833ff91479d38c2046739d9dfb3b3bf5eab6d,0xf4fa47afbc7e84895e22caf5fa4595ebf61bd6db735ac1b4787b6aad2bd68f77b7efdb72db476d9dcd8fb479b39ad5a2375436ee9d5f3fb9bb76dfb7e1fbbff,0x3391b274bdc56a4b8af25c9192315e4bc8993a715e15e5757eba5778b4a5a40c97ea10eaf84bdd090b0e3c3a5e1eded7d7f6f75d1018645d0be071e1d2f0843a,0x3216be13ab88ff481af84f0bfddfbf59ef9cc95bbe739ce7399fb2bca72af994f94f2464f299fb2bdb8]) (by decide +kernel)) (A (f7 n47d7_1 (Y n47h 231 512 [0x14e9e4adfff84bdf123696b61046637a73c6f7e24ad29b299ce77c5a0359234e739635ff4f7c4b5bee13df12c6b357b88233637f3279134a193cad83b55ebed7e,0xcee85d743f4dd01c222238550632e6808c0708e707221a5c7391f8471c47b88ece6cc6e580df030bf9ca70d41abf01a9e2d2a60d41a95d5e1ad2860d41abf1f8,0x8ab88fa7f11f16fe1718404708863d0fbe9114e3e30d7baeba1084210d786bc2eba01861861c201c2eba1afafafaeaf082b861861dd7435ee85d740e9ba175d0,0x729fae95d3f7eeae9d5d3abe655d3a7ca74f94f95733b2dfd96e3f0bfb2dfeb1fffffffe73eea6fff6fc3f20a6dfff57ff4ffff9c8e11111c22297e844470d63,0x6b188ff8f8b7e29711ce46178404767218dd9f1fbb239cf76d5d776d4daa1cdd752f66d5dfbb6aeb3d65b577cf76d598f36660d9cf59eb3df3df2eb6cc5193a7,0xe7ffdbf8ab061bb779cfcf2dcf3eaf39e72387c77f8fff8fc15877fbdd63ff7fb7ffa7fffff97b7aaff77b4cdbe10f1d687ffffeaffe9fffdaf1c223855088e1,0x8f01c780f0e87840780e3c3a0fa0ed80f0f47ba16b3f5afd19e10e83eade83e839f43ddd4197ba1e19c87d75d75d672eddbb7630bc2e2dd63ac6edbffad4db79,0x23dd0c877bad7e92fd11d07d673d7453d2bbc9ba3a723c07bb30ce61d43a843391e038f70f01e100c71e1c71ee1c780f01e03c0780e38e3c0785d01c7ba038f0,0x87dfb861c201ebf7cf7bb32e686617643bb375d9d7ea1dee842108757403ea1766174339ef9ef986640d90f21dc3d9cddd5d98741dee891f535624734680f0f9,0x3386bac2eba040640667acf0b376850c80e100e03c3d1ee85ace46b90187085b59c3a1319c30c379b4e1380f7070b6b103c032268c670c8e9eadd10d150ef0d7,0x6e8061861c2eba10d786b8743a1fd84ddac19b5eebadd75d600d0b0ba8775d7ba175d084210badd09dd75badd07bbae85d7d7d7d79ab421226a1861c59add6e,0xdb7fed57fffcbf9cbb1bfcacfe53c35e1afaf742eba03d74030c30c3840380775d7435ee85d742e842e842e842e842eba01dd0d7d7d7d73e3840f8ee85d396,0x7391ef99e739ce739efdfffacf7cfe7399e37e723e473df3defe7eb7f9cdcdfd39ce72e7be73ff9ce739ce4cf4bdd7fd2f5a67fa5efffff9db7ff8e38ff7fa5e,0x6dca1d9d9dfbf67c5b6db73673b9b67dfbf57bdfb6cf9ad1a3def7bdfb6e5b7f4db736e6e7bf7eb3df267ce733d69e68f91cf7cf7cfe4cf5b9e7373767ce7375,0x1ad54f9bde16fd7785b87fd787fdfe16f3bd59def7efdceaf5951bddef746f59db7df9f359f13e274d73d67acf7cf7cfe646d679b39e6739d9dfb3bd59def7efd,0x11c7b8755e80f055e1eeba1098f380f01c7875afd2af747c7082babf41f4673a4785f101c8e5efe5efa45e5ebf6da035a347bcbd7bdfbf6dcb6ca6db3f6f76b5,0xabf6aa8b52dbb5477a3bd1f69ce90caf36dba535f6f0ee68c33e99f2cf66ba32bdf77dffc0e91c755e85d01c7ba10d7812380e3c03d70cce192384284c67b87,0xcf339f35cffe3e4ad9ce73fe9e94d4869835c673739a36e8ed076ef35697b539b3536a1dcd85ab5778f78e1ed476de3de34e9e68ddab78fb576aed54d6a6376a,0x2238f91ee3d08de86d7d22239447a1eb2391c65c65de4d52619719757fc541bf14f6883539865c65ff1f8a6b7e298d9ce1046137a7326f7e24ad673ccce9b9b3,0x463be710479d456ff9335f3de7a8c631bbf3c514519d178cfe8bdf6f8e38ff7f45eb6ffd33fa2f7abffffffd1ffdfcfbeaf9fccfcae8444554203855c444443,0x10edb868dd476beb8ea337fc9da861d1cc1c2b3c8ff388a457eb7dfacb5f39cec411566f3a26dff546be7bcf59b379d48c5eb316fbf8bd6e2f5b1b5bb2fb2f463,0xe6d6d746b6903fa91b086d4db6dfb68f7eda9ed9bb42dba9bf6db335b6da5ada3b7bc1abddad6bf5fc70743aabefd6da8ec1cc11ff1a394765ccb326fbf96e5,0xd0c376dd6a6dbc6edf170dd6e77169b79cdfca76e36cdd1902222ee62238f47b89023471b083b111c1111b3b4c47216e0d01b49616c8c8e481fa7eddc8eb5646,0x4ace6e737360f391fcdb73739cf7ef91f239ef9ef9fcb799dca7cdeb3df35ab39ccd2b39b9cdc9ad8d9eb39ef9ad56dcdce72eddbb76238e2efbf7779cce73b3,0x1efdddce6daa6ddcdb9b79b3a186edb57576db6db6db295caade37673a5364791abe723cd6e8fbf7c8f91cf7cf7cfe6bcd9d667723d9b386eb39cf7cccdb39ccd,0x10d52a0ddce6edb9873541b739cddce6dcdb0c36db0c376dce6db6aedb6db6db739ce6d86a9506ee73774a67c3646aedce6db746dbb761aa541bb9cdd88e38bb,0x1bae86bebebeba78413f861fdd0b9f4dd0efdf23e73839cf7cf7fce617ce9bccee6bad9b396eb39cf7cfe9ce6e6ecd85f390f391cf7ce73985c3ce73376ee6ec3,0x145fd170ea2f7e91517b6fdb7f169148a8bd777ee5b6d2dbeb5fbb7f76b6b0d7baeba104f085d086bc35e1f7403f0ffe10fbae86bdd0bae8278421743ee84fe10,0x48ca8b745bd9a2dece7e9d3d0c82038d539c6aa6b167f2cfe59ece767cd7f7726b2359cfe73b3bf6767676767f6fdb728767677ea7b6da637d6ace76feed8d48,0x1c1b3cb3b3a1fdfb435cc184b0eccb999602df7f28794730474e63a9cdff286b39dcb9736cb38d444e3507e4787f8f9fc6afc3cda767656b1aa7671aafdfb81d,0x7a94b15d0f31faea73ea3ad319ce731f1f1f9fceef1fb867f3f9cf3ffd3f8fcfe7f3f9fffa7f9cfc430c6739cd3ffa72a7f3f9fce738e3788eccc1f1f1f9f8e,0x1b6dcb6dfc5b4f6fb39dbfbb8b6774c71e775ccbc38e1dd39ce770f31c77bba63cc798f39cc798f6a69dd74c71ee9dd39ce739ce775d707d0ecbc3f5d4fa9f467,0xe63cc76798ece7f1169d9da1ae639d9e63b3fb3fb96ced0cce670f31ce798ea0c59fcb3fab9d37f77c5c5b39d9cc3ff9cececececfedfb943b3b3bf6d9d9d9fd,0x1aed17b3fbff8b1262291696a8bb75b45efdfb96ced54410a91776ed17a8b167f2cfeaffa6feca2ad6dbb3cc6679e630fd65cceb2fe1fe3e7f98ff17074cf75,0xc21386bdd7435eeb75d5d0d0b0badd0b3bacece87f61656b75b3b6175d0d79cf5ea4d084a9aeb73e9bad9cebb45c8211755e47aafc7bbf45ff172aa45d765d17,0xf7cf7c837b32d69e6799ce60b7c88eccc1f1f1fd7f1d70d1ba8ecb9955fefe51b943a1d55f7eccd72d9da39823b5f5c754dbfe56d970acb430ec35eebae84210,0xad644b22c88cf4298cf5b6dfa95b66edf5b6db4cf1115b6d1e9779f5de730fae839f7ef39f5d4e7dfbce739cf33d673a9e7be67de799e6e2d3cccf339e7acf59,0x6db4be68888889a2f8ad2b55aa0fa54a4d0424844b44b449120a4934a8dccb8d5fa56db72935e5d82261e5d879722339e5c8a84c672a54a9e5d8797da4118232,0x1fd4da3db8bf46c2db536db6db6d0d716db6d58888ad7462b1a2b11b6ced462222201b681fd4952aea6d2fb695b33156da56db41119e2bf533d695a56db6cadf5,0xea447efbf]) (by decide +kernel)) (f7 n47d7_2 (Y n47h 231 512 [0x8e547a0f471edadd0e38e3d1e8e3ad6b5951ca8f39a35924ac71c89746b59525b5351b6db669a69adae81fd4da3d2afd1b0c6d4db6db6da06da58ab6ea6fdb6d,0x122590895bd8e33073ec1c1c11221c1c159111117c5f12c96438f4b39f88925644b2258f4adb9be11112211a54760762da39071c7ce7a1c91c118e43ac7a3deba,0x732e3572937e952b4ad56a9349bf4adb6d044ec871e9673f1124bb2a444221e9522b837c2224442425f7c44b21084bfbe5911117c5f12c9644212fef96b5ad6b,0x97cd11341092112d12d11111345f112480a8d]) (by decide +kernel))))
  have e7 : 135 = n47d7.length := by decide +kernel
  have f8 := S n47cfg (nx := n47x7) q7 e7 rfl
  have q8 : L n47T 8 n47d8 := (A (f8 n47d8_0 (Y n47h 231 512 [0x92c1096896bc1e4f6bc1e49202529694a56ab549a4d07dfa560968caa8aa53555526fdfb6dbb725294aba5294a6a94a6a958269564d283e941f4b4a5cb4ac5a5,0x2b5ad7ec7b1f47f47ebf5ad7eb63d7ebf5afd6bfffff63d8f74351b6dfb6db7ebf5fffffffff93d6b63c8ba3f5acaf5ad7eb5afd6b3ed7eb5f801ed14d109a18,0xcdb9ce6db61aa541bb9cddbb5b23c8dd4cdbb19b6e6db6dd1b781b731e0f26ee6dcc7a6dcea2d5066db6e6f09db6db9b6dccb8db6db18db6d8618616b5ad6b,0x1f88457c4259084b210ad6d6a62110b6e02110964261066eddcdd861aa541bb9cddb730e6a836e739bb9b736e6ee66c30db6c30ddb739b6dbad9b6db6db6ea29,0x2457c4259084b210a8212c84c12160908bef8896421097f7cb25a488845f17c4b2592c84212fef96b5ad6b5913c5964224f0638cc1cfb0707044887070484238,0x160002a307df2d60581742c02b5b601012d69cb0008bef8896421097f7cb22222f8be2592c88425afef8e00b02c002201089660e7c3838224439839824211c7c4,0x107e783f01e0f003c1ed8294fcfffcf003cbef8896b5ac97f7cb254913045f17c4b25908936d8b7f0ac562244200151fc5f2c96b25ac9640202c88564d890096b,0x5b9bc37edb7f9ee866e7edfbde4fe3adedce76dedccaa0a616ee85bb61652ddf83c1e0f0783c0c7d1edb7ed95edfafffffd807801ed83c00f6c1e007f83c1feb,0x19bb0fd5787f3f76dcfe6abdb9fcddfa76fdbf6fc30fdb0fddb7f36fde3ffdbf6fe7ef769b7fe1aa541bb9cddbc7fbc7b739bd9bdba36f3db98f7e4ddfb731ef,0x1f003fd8f07fb4534512b592b592d12d2e9694ab6ab54ab26934b4b4ad56a9349b4a562b15b2a94d55d26d2d5db6dbe0f07b5e007924ac1407a7501f7fecddbb,0xe03fc1f9e5f7c44a9616c12fefae08888be2f88040580ae3e2f804f5604600100002201008982f5424a957aafbddfaffc8bc05eabc898003c81ff7b00f078294,0x2c30b5ad6b5ad6b5fb1ec7d1fd1fafd6b5fad8f5afd747eb5fad7fe05f83d7ec7b1ef76a36dbf6db6fd7ebfffff003f3d7f8bf5fad7ebf5acfb5fbdac1fe0fcf,0x12000bc002b807fc0f0783fe8454f7d317aa449f2d71f71f78ef37f7c37900bc1fefb6ff215040221008af80571f00960016f7814a15081e02a7e16d3e02cf618,0x24a114d5294d5280a94054b4a5215c1b9971abf4ad2dcb6972e5a52682124225a25a248905249a9d43726e134bef88953451bde237fbeb8211110805f15c7c40,0x10501026a4058993ab090069d593a8ac7fb6031fcd4c81b31424eaa287e310dca2af8cdc007a3518629838df0be68888889a2fa854a4a50a6ab54a0fa54afd6,0x1b8158bb1111cc1cc1c1c111111ca660b6550aa29451746c0234531794a0e0e0d1839834088e0e088e0d1984a0a21280100502e1fac4a4ea6293a8aa153aa8f56,0x45d8888bb1f1f6d52230664b88890908890890fc297158bb1115ac468a0917faa46f81762f5e11ff1348f88fd0224f2a3c48243982346660aca5bb1a047044a1,0x917088dc2ef073060cc2238399830969e60e0e73e0bb9cddc1d8460ac43739c1188c38ccc1779823d9834c61c14e382de660bc1b2e1c17bcb8638d9833c6cc,0xd14a28ba2d6021128437171e2ff0bb1588910d14185b5034a151f17dc5ca8592fe292201008a8a28178b150242ef330479c4704662ef1bcccc19ce736e623086,0x694054a9694b9971ab949bf4ad2dcb6db7e26896424921111150944ea10a90b0697df115142c7bc4bfbe2c654112a48be2f9524b21ef2a4a8a528a285c5cafbe,0x34210942cc1cf8707044884844b307304e3e2f8846e42210884420108a8442db90844c108242c1225a25a268be224902daad529349a0fa54ad56abf597426d09,0x347983998383822222bcccc1c1c15e0e60d95844705397983998398238383fc7f7c6e5f17c5fc646ff17c46e42210a82131fc7f7c700fe307f18180112a4044,0x47306942a3e2115f10a821096421504420110a94212c942c121609087304579982b5ad62b488e08ffbc3462b158e2f333056b5ae8d6b5ad6b588c29962223096,0x6da4a52d14a529aa529aa5ace269564d2829f4a53ee94bef88a8210846ff7c6e5411108be2f88dc8dca94250982befa8a314628022a1089660e7c38382244394,0x17631da3b7a7a9fe1cd511c49ade9bd31a6adb6db45345134504d67504b44b5e0f07b5e007924d67028a5a52b55ab59c4d2697efda2d17ea2a94d57749bf7ed,0x19f1463775d8c7620df7e7c5b3e27c3d5636d5eaaa882150c6914bb18e26dff0f689356db6e32cd94515496c8ab103d79c7a30c465a430c714618c7acb387863,0xd2a3732e3572937e95b6d2508a6a94a6a96c4c6f4269539742694054a02a5a52e52bb18c8206355e47aaf77e31c1188a445da8c6dd6c63af66fbf166b1165548,0x7e8b45fa8aa5355dd26fdfb699696968a5a5294d56a9602926934b4fa5053ed2d2bdd2969f74a5f3444d0424844b44b444444d17c449202b4ad56a9349a0fa54,0x1b83732e3572937efdb4cb4b4b41a5ca5294d56a949a4d07dfa5a5a54ea52dca568a68a268a0925bd04b44b5e0f07b5e00792492dc194b4a56ab5496e4d269414,0x15d6aae937efd5d2d295aad559349a507dfa55d2d2d294d56a949a4dfbf53974b4a51c6849a309c125a25af1f1f6bc1e4920ca0b55aafe61d426d09a507dfa5c1,0xca5a1ec974ba5f24cc3cae3c97c57d6fadc795c79b1eb757789233c501a46cdabb72868732bca6532994a74e9da29a2895ac95ac96896bc1e0f6bc1e49205d5d,0xa5d2f276d6ed8db1eb7784e9de242d3c69d2f3c69f5bb634ed8f5ba7574e9d3bc279e39e34f2a69e34f2564ba5e40dadedbcd8f5bc919e13a74ef09e44cea6,0x163ef986186186089821129631c660e7d838382244383824211c7c422be211b9084b2108e92150842592858416c7add2ed8f5beb74e974ef0f09db1a7d6ef1056,0xb9e97b3c27784eaf2e675b4c9a20d5364eae9e58cae2de4eae9c5bcaef6f69d3ba195eb0c9d5d3fe957e74eae5f7c446e42108dfef8dc8888be2f88dc8dc8842,0xfffff90f97b5f71e4923adac7ffd2fd2fed3fe9ffe97c89edcf25dedcf39e4e974ef0f09ded3b9e7883325d2f31673cf6f6e79e13a77898325d2f2d673d2de7b,0x3d08c81ba0fa55871d6608eeb047bac1a330e0a71c155d60b7d60ecf9823d9d0e1f1dfe3eabffc7ee3ef8f7fb0eff7b7af7fbe1bffd3fffffffcc5ae3ffca95f,0x37277b5f5d3bd3563e33e390b4cd830e22db3dc3dcfcf708eebac11e711c11d711c3d7421eb86a8311557088dc23b073065ac223839821e0e0e759cfd75afd0e,0x94565b6f3773ebebeaf5d7738f0f4e5ae247afafabd773861ce1ae0f5c3ace19230e6ecf6f776af6bddafabd7505a68d71239635c1bc1aeacb0774d9ae1ee71e,0x144765cdf7ee5edcbdb97b3f69f35cbdb9d0f51eeb2a23ee3d47bba23b3a6f4f53fcf5a8c7126af7972f767bcfced14dcb9eb3d67be7be7f32266dd8cdb798935,0x33d6ce67f4fe93a73cf97bc78ce7acf59ef9ee9de13a7cc919e32ed6cc4d8e93a729d3e7ba23ebba2355fd7aafefe88c8bd56ef7bf7eccdbabd5cbd447def7,0x348fbf7a46f0f09d3d099e26add67a5e3cd23ef9ef48f32f6785e34f9784ef195e35e3cd15978f39d0f647baccd23ee3d91eef48f2f1246788fb4799bcb7446,0x73366bb07383764777cf7cccc1872399ccc8799d9eecce6732f7766739facce0e7be7be473256c8795583d9c38cf7a47d77a4748d3f5d3c27efdde20edd75436,0xbb2ef5099e3de3de2bb99b6e2cd67ad5e6cf26a7352da1cd4a28a11dd77c111111ee23b07a55d087dfbaa0c4556608eef991eef9995b0e6538e6556665bcc,0x8e3adfa7a9dbfc207a8f1194718e31ea3cec71d6dbf4e9ecdd95523eaa38ddd7638ebc7df78bf55faad59aaadf55bf557bfab2d71aa8df55caa88215177a629,0x72e6598b7dfcb972d5d83cb72bde65af3665ca39823b5f5c750dbfe4ed55061c5dae577b653db32e158ec719040e355e47aa78f77e38de210c452294d471b75b,0x39cf59eb3df3df35ab32966d11e5bcb736e32cdb747911d9983e3e3fafe3b072e3781d0eaafbf4a6b9830061d9995ec7b332be5bf2a7fca3d9670d760dc1ba8e,0x1eba0ddf7eeef323dd379ce9bc8f776f2efbb794edb79a6b373eba0e7dfbce6dcdb6db987d67a0f2efbe7bb799933796dbcb797b9e67679b79ccb6dcf35f69b73,0x1c10f5c354188aac1558de60ce5aec11c1b84760e60bc088e0cb1aec1c1c17bbb073043c11e7ccc11dafae39e045e305ced9526cc154186ab0e33bbbebbbb0c3,0xce73cd537bb4ff13ab35559edee61ad2b4874de9ce9bd4562ce59e54dcf7a67b3ce36d3f69f34ebed38db08eccc1c1c1c4e23ae23b30476608f6608f60e0e2a,0x24390e438e38e38e38e4390e43910871c8438e4390e38071e79aab3cf35061ad2b487f89cf353c1a61cebac1e6a9ce79aa6e869fe275b6ad3425a61ceaec1e6a,0x2aa86281d50f699cd34c02324962c2ca963c1ec315e2cb25d29528e460ad2d40f4a5430390e390722e87226071c71e68dd0e38e38e3a70e38e41c721c8721c87,0x7e95cb72da4ca4a4bf17c46e42210888889484b21292909ec842b841a18a18548232b6062ac50c50c113049c3d1c854ceebaa011d06f430c113158b37633952a,0x3f108dc8442110884021110884f642111084c10b0826ff7c6e5f17c46e46ec777afc7158ac563e9581afd7eb016372129084afa62a44ac12ce18e332e7d972e5,0x6b04d2ac9a507d283e9694b96958b4a6ff7c6e5f17c46e46ff17c46e4221093884c7df30c30c30c11304c108429cb1c660e7d838382244244c12090b0704e3e2,0xac9a507d283e9694b96953da5e871fa2681c76084f44b5e38e4febc1e49202528f4a5357aa526937efd1e8f55754aeabba4dfbf696b16907a558f4a5754a5754,0x4a83e0f40e9c3e0e253424d14134b7125a25af1f1f6bc00f249a5b806d294d56a949a4d07dfa51a353954a6aa7a4dfbf696a7b4834b40d294d5294d52d2dc9a5,0x238e4c75d2a58376152c0ea22b0b2a471c71e82c74ec53d0e74f4748e387371f6911c7510ea8760720f40e01c839d2450e511d23aadc963ac956e390854258eb,0x3f108af8846e4212c8424e4420110a9e425fd0885f82553638ccfcfb3f3f3fc8bffffc859f9e4221c7223a471d56e46fd757c6421c7211d25d11d3f11b90ea2,0x2007b6007ac00f6c14a7d3c1e0fa7b7f47b6dfb657b7edfb7fe0ffffff5fe783f3cbef888dc84211bfdf1b927222117c5f11b91b979098ffbd8f63fc8bc84238,0xfe783c1f4f0783e9ec7b7edb7edb7edfafc1ffe0ff0783fc0bf2a82953b77450edd8052514efc1e0f0783c1e06c1e00783c1ed83c00ffa7fd3c9f4001e4003ca,0xac942210e09660e7c38382244341c12160e090985546c2ddbb5bb61746b77e0f0783c1e0f0360f003c1e0f6c1e007ffff93e8003c800794007b6007ac00f6c14,0x11cc1cc1c1c11111cc15e0908242f8af88a8210846ff7c6e5411108be2f88dc8dca942508afbea314628c008a8a528547c422be21504212c842a0884022152842,0xdb96d2bdd32db5a99694730468ccc159c2dd8d023822702a9158bb1a33305742e85ad6b6d62345141c1c120d19825660d1982bcc1a070403834cc15e50482224,0xdb3b5a5f3444d0424844b44b444444d17c44920a15a5294d56a949a4dfa5494286b1546a9538caa354b0c637a134a9cba134a0a1529485706e65c6ae526fd2b4,0x5a25a2222268be01124eadc14508a6ab54b026d5bd09b42696854a0a15a152d14a529aad529349a0a7d2d2a75296d818ad03694c5529aba9a4dfa5696d91ada5,0xdb6d558ab6db4b6db6db453df4f3168a556ad3d49bf7ed14ab4f5b7eda5a7ddb68b452a9569eaeefdcb6db45518ab6d3d7edb4b6da5b69697cd1134504eadc89,0x3f718b4652a95716f8b7abc5bd5afd3a7ac5a2d59bf7f57eefecafdd77577efda52dcb72ad7eb5d5d5d6aae937efd5d5d5d5d5d5d5fdbf6dcac52a9557577ea7,0x80844a98dc5c78bfc2ec5623845834006cacb1a070ad8c582550530bce3a179c6c2ca5963fa3d8f2bee0fbf5fe719f6f165d5d8dafed757fbb9c6babce3be0a0,0x37efda52dcb7297df115142c3e097f7c58c8444422f8be5492c83e15240597175fdf5005816058096402150402a171722be28a8f83e096b595141085425ad654,0x1ff22f2167e790b3ff3fc7304476660aca58ef1f1f2bee3d7e3b072e2f2b0bab33aaeaeb1f7eccd73072e581b0eccb9995f6df7f2b19706e0dabb19d997332e5c,0x41f4f6ffd7fe5f7c446e421097f7c6e40222117c5f100804211c7c422be211b9084b210804420150885e021300ff81e0f07f91790a9e0fa110bf04b33f3efcfc,0xb0c08ad6b58ad6b5f8f8fd1fd1fafd64f6057e415f94b5fd1ad7eb5afd6bcfa783d3f8fafd6bf5d1fafd7ebfff4feb5f8f8fd61a8db6fdb6dbf5fafffffdbfcf,0x5ec8b1d6395d2c7a3e963ad6b1d6b58e05807b432c8458e391645afaea8d6b5ad6b5ad6421071c71eb2d46df43b7d363ac758ed8ed8ed8f83ac7a0edac75ac71,0x1e871fa22c71d645f5d2c8cbc38ec128faea8d6b5ac83d163ac7]) (by decide +kernel)) (f8 n47d8_1 (Y n47h 231 512 [0x3555adb7efeafddfdd1feebbabbb4fd3efed2e53eee5b6d5ad8fa3ff5aeaeaeaeaeaeafed5fdcac5a3a555d5dfa0b575757f6db72db4fbb6b4d476db6db6db6d,0x154aecf30ba35963f59754acbfb1f474747f707dfafecf1f64628b42a497f7fb2a9547fbb67acf2ead767aad7f0a65d5d99aaeaed9e5d5d9eabfabfb969576958,0x1fdd38a69e5d5bba7aaff283cfbb0b6a2d1676a552ad3cdd6e9ebf7ee5a55da55545a28b5c6fdfd5fbbfb2bf769e775dd3d769fbe7dda52d2db4ac2a68d85d9e,0x6fd575758fa5636a4b4abb4a42b836bac719973ecb972fd2b4b97292db695414a9dd3d4514f2ab8a4a2a9efa3d5795f707dfbbfa78fb22aa2d1412feff65528a,0x557dfb235cb4abb4a41a24b5e65a732e665cb97f283ed29696da52fbe223721084bfbe3722222f8be2591b908471f1295f129b9095642574b1128089485564ab,0x8d3179416044d2411120e60e60e0e0908269111c1cc1630473044766609b9450ef1f1f2bee3cdfc71072e092ad3994acca3b32af32ed3f941f946e52a9558ac5,0x708db78d9c62f178daf316bcc34e03018bc1cc1134e6609b9c1bbe920e0e0904d398256609a73057982222226913489a44d3834080704730583861f4b06ec2ac,0x246182116b5ac8b5ad642500b5908b594b5ae8d6b5ad6b5ad64600401a406902c0ba016b000d2b2100b21160581605808422c0001a404c]) (by decide +kernel)))
  have e8 : 71 = n47d8.length := by decide +kernel
  have f9 := S n47cfg (nx := n47x8) q8 e8 rfl
  have q9 : L n47T 9 n47d9 := (f9 n47d9 (Y n47h 231 512 [0x20db81dec061b54c3b9a52dca68db76b5b7b7001b76b016f1658248c04e5a701d6cb948138d7b38252bf970272d381f2ebdbbbd81b7db81ec0e865c6980f6b,0x2b75e2489a8db936f43ad889c9cb7bc7531238d8f64615346c2fe5d52bf9761746b2c605481805182e00b06ddd8cb02de0c094ac0b9483e5d605fcb827bd3de,0x122a4e0e39d52b5baf2773b09cb7cb139d742f9e85ad6b7632e85be1a826611eedcf9ce718ef178f66c54e3d5a8c7db2f39df2c4e7a36726cf47391d7969c44e,0x800d82ef6dc099b7ba46da84ea2750ff6a17195b3d36728b8e87a5b4ea27367a6919606de9b703f5a8f6f74d9d0266c94504273d0b75e22ce1658c9cf450fa6,0x5fadb4edf6e9caa0a54ecf4d141e9548149451e905005402817007603d2f56a294405a8550aa1e96e8d9e9a3b58140401a8aa8a1b05cb8ca2e329b76dbb6c17,0x182b4a41794a794a5e529ded3bda7da7694fb74ef69c174e0ba78c3274eda5393c11b6994a74e3da7674f29da611a74eda5393c23da5eded3c5993ba1b6992b27,0x174b4399fcdcfcfce974ba5d2ef708d2ef708e11eb7b5bcf708d3a5d3edd3a5d3edf6e9ded3c23dbbd992e978334a52e9794c237b7b847b74e9f6e0ba74ba7,0x17b4c6f76e7e786b2637b7b4c6ee678788634218177be705ded31bdbdbda637b82b02ef6f00bbd82e0bbdc418177b85b73f3c1d931cb39ed31c299e1e206d096,0x1c1d86f80be0eac558c63dbd939ce36726ce71ce4b5e374e2271bdaf122ed116db936e3aa08c48ab30ea62499987fb11393b1ed31f3bda634c6f1cfcf0f6787b,0x18fb3dd08707042739b9bdaf10dce0def8c9ce9c9d1462739c1c738ea3737b5e273b0c44d88c1c3067306ec0236075311264e7bc4ec7b2421b9c17e7ce738e7,0x40fc6a13a89d4475a9292938e9b39529a5d374a7513ae9ba69b777b036fb7a449a8a3ea8634a4a949529ba6e9ba6e9db801b780353ea90b481a8fd6a3dfd5296,0x7202d4c91b3147fb51ef256d8f742a82b8bdd374d145d3748b38a2ae905005480a05c6dc1b705d3b77c3514a23cd4949542a534ba6e9a5d374d1dec0dbd36fb7,0x12a8573d18a31478302808f3539df2c4e72b67a6ce573d1e8cfc6f36374ea39c9cfc66efc74793036f4db823ad44e4ea44d899cf8486b73e739583b0df20cd80,0x5eded6c36a988835e905ef4b77a68ef4b6ed6b6c176cfb6e04c7a5b81336f6b05dedb2505109cf450fc643728abe32500200a05c00dc0fc6f96227513b9d8e7,0x13ee8e8ff67dad7b39d4cb4e613972a662f4af67a3d9d77a68f672d3969cbd9cb7432f6e7dedd728693b3ed96c2e46cc2e8d747b396b5ece5bc5967dae42d206,0x4e1854b06ec2a5834b0a975b11cecc4b5988eb1228c4ce7c243db9f39ce30761be6df0d3904623de4b1b1ec8ab18c60cea3617b3811af6730ba3596361695a58,0x49ce6934f3909ce6934c7c10dce0def8f6e44e34a7739a4d270697d2693734edf9f6e4e734a71936734f3923e0d29c44e34c7c113938d2fa6231cec118]) (by decide +kernel))
  have e9 : 10 = n47d9.length := by decide +kernel
  have f10 := S n47cfg (nx := n47x9) q9 e9 rfl
  have q10 : L n47T 10 n47d10 := (f10 n47d10 (U 256 64 [0x1a1a1a1a1c1c1a1a1c1c1e1e1a1c181a1af0181a1a36181c181ce81a1aee821a1a821c1c1c1ce71818edec1a1a1feb821a821a821c1c1c1cea18181fe91fef1f]) (by decide +kernel))
  exact lowSearch n47B q10 (by decide +kernel)
def U0 := 0x182a10007a2af000
theorem B0 : baseOK U0 n47R [(0,16,17),(1,21,23),(2,8,12),(3,4,12),(4,1,17),(5,13,45)] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0 : LowN true n47R U0 11 :=
  lowerOfSlice (show SliceProp true n47R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],false) from mkMap (m := 0xca8643) n47B n47L (by decide +kernel))

def raw : Nat := 16705522273541754879
def wit : Circuit := ⟨[⟨.and,[5,3]⟩,⟨.and,[3,2]⟩,⟨.and,[4,0]⟩,⟨.and,[6,0]⟩,⟨.or,[8,7]⟩,⟨.not,[1]⟩,⟨.and,[2,1]⟩,⟨.and,[11,9]⟩,⟨.or,[13,12]⟩,⟨.or,[8,6]⟩,⟨.and,[15,14]⟩,⟨.not,[10]⟩,⟨.or,[17,16]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := U0) (V := 13) (p0 := 0) (p1 := 17) (p2 := 57) (p3 := 59)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_128077__k13

theorem PEqualNP.Outside.V_meta_128077__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16705522273541754879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16705522273541754879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128077__k13.upper, PEqualNP.Outside.V_meta_128077__k13.lower⟩
