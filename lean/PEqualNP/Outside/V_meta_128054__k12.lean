import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128054__k12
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

def Wd : Index Nat := (.branch 62 (.branch 31 (.branch 15 (.branch 7 (.leaf [0xcccc0000cccc,0xfff00000fff0,0xffff00000000,0xa000a000a000a,0xc000c000c000c,0xccccc000ccccc,0xf0000000f0000]) (.leaf [0x30003000300030,0x44004400440044,0xaa00aa00aa00aa,0xc800c800c800c8,0xcc000000cc0000,0xcc00cc00cc00cc,0xf000f000f000f0,0xf400f400f400f4])) (.branch 8 (.leaf [0xfa00fa00fa00fa,0xfc00fc00fc00fc,0xff000000ff0000,0xa0a0a0a0a0a0a0a,0xc0c000c0c0c000c,0xc0c0c0c0c0c0c0c,0xf000f000f000f00,0xf0f00000f0f0000]) (.leaf [0xf0f0f000f0f0f00,0x2222222222222222,0x2a2a2a2a2a2a2a2a,0x3000300030003000,0x3030303030303030,0x3030f0f03030f0f0,0x3232323232323232,0x3300330033003300]))) (.branch 15 (.branch 7 (.leaf [0x3330fff03330fff0,0x3333000033330000,0x3333ffff00000000,0x3333ffff33330000,0x3f303f303f303f30,0x3f3f00003f3f0000,0x4444000444440004]) (.leaf [0x4444444444444444,0x4c4c4c4c4c4c4c4c,0x5050505050505050,0x5500550055005500,0x5555000055550000,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xa0f0a0f0a0f0a0f0])) (.branch 8 (.leaf [0xa2a2a2a2a2a2a2a2,0xa8a8a8a8a8a8a8a8,0xaa00aa00aa00aa00,0xaa88aa88aa88aa88,0xaaaaaaaaaaaaaaaa,0xaafaaafaaafaaafa,0xb0b0b0b0b0b0b0b0,0xbbbbaaaabbbbaaaa]) (.leaf [0xc0c0c0c0c0c0c0c0,0xc0c0c0ccc0c0c0cc,0xc0c0ccccc0c0cccc,0xc0c8c0c8c0c8c0c8,0xc4c4c4c4c4c4c4c4,0xc8c8c8c8c8c8c8c8,0xcc00cc00cc00cc00,0xcc44cc44cc44cc44])))) (.branch 31 (.branch 15 (.branch 7 (.leaf [0xccc0ccc0ccc0ccc0,0xccc4ccc4ccc4ccc4,0xccc8ccc8ccc8ccc8,0xcccc0000cccc0000,0xcccc000ccccc000c,0xccccc0c0ccccc0c0,0xcccccc00cccccc00]) (.leaf [0xcccccccccccccccc,0xccccffffcccc0000,0xdcdcdcdcdcdcdcdc,0xe0e0e0e0e0e0e0e0,0xeaeaeaeaeaeaeaea,0xecececececececec,0xeeeeeeeeeeeeeeee,0xf000f000f000f000])) (.branch 8 (.leaf [0xf0f00000f0f00000,0xf0f0f0f0f0f0f0f0,0xf0f0fcfcf0f0fcfc,0xf0faf0faf0faf0fa,0xf0fcf0fcf0fcf0fc,0xf2f2f2f2f2f2f2f2,0xf4f4f4f4f4f4f4f4,0xf500f500f500f500]) (.leaf [0xf5f0f5f0f5f0f5f0,0xf8f8f8f8f8f8f8f8,0xfaaafaaafaaafaaa,0xfafafafafafafafa,0xfcf4fcf4fcf4fcf4,0xfcfc0000fcfc0000,0xfcfcf0f0fcfcf0f0,0xfcfcfcfcfcfcfcfc]))) (.branch 16 (.branch 8 (.leaf [0xff000000ff000000,0xff00ff00ff00ff00,0xff0aff0aff0aff0a,0xff0f0000ff0f0000,0xff0fff00ff0fff00,0xff330000ff330000,0xff33ff00ff33ff00,0xff44ff44ff44ff44]) (.leaf [0xffaaffaaffaaffaa,0xffc8ffc8ffc8ffc8,0xffcc0000ffcc0000,0xffccaa88ffccaa88,0xffccff00ffccff00,0xffccffccffccffcc,0xfff00000fff00000,0xfff03330fff03330])) (.branch 8 (.leaf [0xfff0fff0fff0fff0,0xfff4fff4fff4fff4,0xfff88888fff88888,0xfff8fff8fff8fff8,0xfffa000afffa000a,0xfffafffafffa0000,0xfffafffafffafffa,0xffff0000ffff0000]) (.leaf [0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xffffff00ffffff00,0xfffffff0fffffff0,0xffffffff00000000,0xffffffffcccc0000,0xffffffffffff0000])))))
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
def n0d2 := F Wd 125 ((U 128 73 [0x13a2b2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 3 := by
  have f2 := S n0cfg (nx := B []) (nl := 0) (Z n0T 1) rfl rfl
  have q2 : L n0T 2 n0d2 := (f2 n0d2 (U 2 512 []) (by decide +kernel))
  exact lowSearch n0B q2 (by decide +kernel)
def n1T := 0x6e6e6e6e6e6e6e6e
def n1R : List Nat := [0,1,2]
def n1E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n1B : Bp n1T n1R n1E := by decide +kernel
def n1Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : GoodSlices n1R n1T n1Z :=
  zNil
def n1C := (BC [])
def n1X := cutIndex n1Z n1C
def n1t : Tabs := (n1C.flatten.map (mkCut true n1Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 0 5 3 n1X := mkDagCfgOf n1B n1tp (cutIndex_flat _ _) (by decide +kernel)
def n1w : Code := (J (J (J (V 125) (V 141)) (V 50)) (J (V 69) (J (J (V 18) (V 44)) (J (V 46) (V 78)))))
def n1d1 := F Wd 125 ((U 128 73 [0x22ae]).take 2)
def n1x1 := (B n1d1)
def n1d2 := F Wd 125 (Y n1w 141 128 [0xb5863])
def n1x2 := (B n1d2)
def n1d3 := F Wd 125 ((U 128 73 [0x13a2b2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 4 := by
  have f1 := S n1cfg (nx := B []) (nl := 0) (Z n1T 0) rfl rfl
  have q1 : L n1T 1 n1d1 := (f1 n1d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n1d1.length := by decide +kernel
  have f2 := S n1cfg (nx := n1x1) q1 e1 rfl
  have q2 : L n1T 2 n1d2 := (f2 n1d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 2 = n1d2.length := by decide +kernel
  have f3 := S n1cfg (nx := n1x2) q2 e2 rfl
  have q3 : L n1T 3 n1d3 := (f3 n1d3 (U 4 256 [0xb1]) (by decide +kernel))
  exact lowSearch n1B q3 (by decide +kernel)
def n2T := 0x2c2c2c2c2c2c2c2c
def n2R : List Nat := [0,1,2]
def n2E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n2B : Bp n2T n2R n2E := by decide +kernel
def n2Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : GoodSlices n2R n2T n2Z :=
  zNil
def n2C := (BC [])
def n2X := cutIndex n2Z n2C
def n2t : Tabs := (n2C.flatten.map (mkCut true n2Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 0 3 5 n2X := mkDagCfgOf n2B n2tp (cutIndex_flat _ _) (by decide +kernel)
def n2w : Code := (J (J (J (J (V 71) (V 72)) (J (V 75) (V 141))) (V 69)) (J (V 78) (J (V 125) (J (J (V 24) (V 40)) (J (V 44) (V 50))))))
def n2d1 := F Wd 125 (Y n2w 141 128 [0xa0e2])
def n2x1 := (B n2d1)
def n2d2 := F Wd 125 (Y n2w 141 128 [0x1526cf6d76c7])
def n2x2 := (B n2d2)
def n2d3 := F Wd 125 ((U 128 73 [0x13a2b2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 4 := by
  have f1 := S n2cfg (nx := B []) (nl := 0) (Z n2T 0) rfl rfl
  have q1 : L n2T 1 n2d1 := (f1 n2d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n2d1.length := by decide +kernel
  have f2 := S n2cfg (nx := n2x1) q1 e1 rfl
  have q2 : L n2T 2 n2d2 := (f2 n2d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 4 = n2d2.length := by decide +kernel
  have f3 := S n2cfg (nx := n2x2) q2 e2 rfl
  have q3 : L n2T 3 n2d3 := (f3 n2d3 (U 4 256 [0x63]) (by decide +kernel))
  exact lowSearch n2B q3 (by decide +kernel)
def n3T := 0xacacacacacacacac
def n3R : List Nat := [0,1,2]
def n3E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n3B : Bp n3T n3R n3E := by decide +kernel
def n3Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : GoodSlices n3R n3T n3Z :=
  zNil
def n3C := (BC [])
def n3X := cutIndex n3Z n3C
def n3t : Tabs := (n3C.flatten.map (mkCut true n3Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 0 4 4 n3X := mkDagCfgOf n3B n3tp (cutIndex_flat _ _) (by decide +kernel)
def n3d2 := F Wd 125 ((U 128 73 [0x13a2b2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 3 := by
  have f2 := S n3cfg (nx := B []) (nl := 0) (Z n3T 1) rfl rfl
  have q2 : L n3T 2 n3d2 := (f2 n3d2 (U 2 512 []) (by decide +kernel))
  exact lowSearch n3B q2 (by decide +kernel)
def n4T := 0x1bf01bf01bf01bf0
def n4R : List Nat := [0,1,2,3]
def n4E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
theorem n4B : Bp n4T n4R n4E := by decide +kernel
def n4z0 : List SliceD := [(0x5555,3,[2,3,1],false),(0x3333,4,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xff00,3,[2,1,0],true)]
def n4Z : List SliceD := n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : GoodSlices n4R n4T n4Z :=
  (show GoodSlices n4R n4T n4z0 from zCons (mkMap (m := 0x4260) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x4206) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x6412) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x1246) n3B n3L (by decide +kernel)) (zNil)))))
def n4C := (BC (C 10 16777216 21 [0x500046900043606246a06543500042900021800000400000c00000000000]))
def n4X := cutIndex n4Z n4C
def n4t : Tabs := (n4C.flatten.map (mkCut true n4Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 10 8 8 n4X := mkDagCfgOf n4B n4tp (cutIndex_flat _ _) (by decide +kernel)
def n4w : Code := (J (J (V 94) (J (V 125) (V 50))) (J (J (J (J (V 141) (V 41)) (J (V 45) (V 85))) (V 78)) (J (J (J (V 126) (J (V 21) (V 40))) (J (J (V 48) (V 76)) (J (V 88) (V 127)))) (V 69))))
def n4h : Code := (J (J (V 10) (V 0)) (J (J (J (J (V 4) (V 5)) (V 3)) (J (J (V 6) (V 7)) (J (V 8) (V 9)))) (J (V 1) (V 2))))
def n4d3 := F Wd 125 (Y n4w 141 128 [0x4cfc8f928cf19d31])
def n4x3 := (B n4d3)
def n4d4 := F Wd 125 (Y n4w 141 128 [0x8ddecb5fc8bcb45e32fd145fb345f93])
def n4x4 := (B n4d4)
def n4d5 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 6 := by
  have f3 := S n4cfg (nx := B []) (nl := 0) (Z n4T 2) rfl rfl
  have q3 : L n4T 3 n4d3 := (f3 n4d3 (U 8 170 [0xdf7]) (by decide +kernel))
  have e3 : 4 = n4d3.length := by decide +kernel
  have f4 := S n4cfg (nx := n4x3) q3 e3 rfl
  have q4 : L n4T 4 n4d4 := (f4 n4d4 (U 16 128 [0x41110001100ab89098cd325]) (by decide +kernel))
  have e4 : 7 = n4d4.length := by decide +kernel
  have f5 := S n4cfg (nx := n4x4) q4 e4 rfl
  have q5 : L n4T 5 n4d5 := (f5 n4d5 (Y n4h 10 32 [0x5436f27b7ffffb4613712ca05fd3e]) (by decide +kernel))
  exact lowSearch n4B q5 (by decide +kernel)
def n5T := 0x88f088f088f088f0
def n5R : List Nat := [0,1,2,3]
def n5E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem n5B : Bp n5T n5R n5E := by decide +kernel
def n5z0 : List SliceD := [(0xaaaa,3,[1,2,3],false)]
def n5Z : List SliceD := n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : GoodSlices n5R n5T n5Z :=
  (show GoodSlices n5R n5T n5z0 from zCons (mkMap (m := 0x6421) n3B n3L (by decide +kernel)) (zNil))
def n5C := (BC (C 1 2 512 [0x0]))
def n5X := cutIndex n5Z n5C
def n5t : Tabs := (n5C.flatten.map (mkCut true n5Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 1 6 10 n5X := mkDagCfgOf n5B n5tp (cutIndex_flat _ _) (by decide +kernel)
def n5d3 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 4 := by
  have f3 := S n5cfg (nx := B []) (nl := 0) (Z n5T 2) rfl rfl
  have q3 : L n5T 3 n5d3 := (f3 n5d3 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n5B q3 (by decide +kernel)
def n6T := 0x2fe02fe02fe02fe
def n6R : List Nat := [0,1,2,3]
def n6E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n6B : Bp n6T n6R n6E := by decide +kernel
def n6z0 : List SliceD := [(0x3333,3,[0,2,3],false)]
def n6Z : List SliceD := n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : GoodSlices n6R n6T n6Z :=
  (show GoodSlices n6R n6T n6z0 from zCons (mkMap (m := 0x6402) n0B n0L (by decide +kernel)) (zNil))
def n6C := (BC (C 1 2 512 [0x0]))
def n6X := cutIndex n6Z n6C
def n6t : Tabs := (n6C.flatten.map (mkCut true n6Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 1 8 8 n6X := mkDagCfgOf n6B n6tp (cutIndex_flat _ _) (by decide +kernel)
def n6d3 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 4 := by
  have f3 := S n6cfg (nx := B []) (nl := 0) (Z n6T 2) rfl rfl
  have q3 : L n6T 3 n6d3 := (f3 n6d3 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n6B q3 (by decide +kernel)
def n7T := 0x3e3e3e3e3e3e3e3e
def n7R : List Nat := [0,1,2]
def n7E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n7B : Bp n7T n7R n7E := by decide +kernel
def n7Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : GoodSlices n7R n7T n7Z :=
  zNil
def n7C := (BC [])
def n7X := cutIndex n7Z n7C
def n7t : Tabs := (n7C.flatten.map (mkCut true n7Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 0 5 3 n7X := mkDagCfgOf n7B n7tp (cutIndex_flat _ _) (by decide +kernel)
def n7w : Code := (J (J (J (V 125) (V 141)) (V 78)) (J (V 69) (J (J (V 18) (V 50)) (J (V 75) (V 82)))))
def n7d1 := F Wd 125 ((U 128 73 [0x2945]).take 2)
def n7x1 := (B n7d1)
def n7d2 := F Wd 125 (Y n7w 141 128 [0xce893])
def n7x2 := (B n7d2)
def n7d3 := F Wd 125 ((U 128 73 [0x13a2b2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 4 := by
  have f1 := S n7cfg (nx := B []) (nl := 0) (Z n7T 0) rfl rfl
  have q1 : L n7T 1 n7d1 := (f1 n7d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n7d1.length := by decide +kernel
  have f2 := S n7cfg (nx := n7x1) q1 e1 rfl
  have q2 : L n7T 2 n7d2 := (f2 n7d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 2 = n7d2.length := by decide +kernel
  have f3 := S n7cfg (nx := n7x2) q2 e2 rfl
  have q3 : L n7T 3 n7d3 := (f3 n7d3 (U 4 256 [0x39]) (by decide +kernel))
  exact lowSearch n7B q3 (by decide +kernel)
def n8T := 0x3efe3efe3efe3efe
def n8R : List Nat := [0,1,2,3]
def n8E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem n8B : Bp n8T n8R n8E := by decide +kernel
def n8z0 : List SliceD := [(0x5555,4,[1,2,3],false)]
def n8Z : List SliceD := n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : GoodSlices n8R n8T n8Z :=
  (show GoodSlices n8R n8T n8z0 from zCons (mkMap (m := 0x6420) n1B n1L (by decide +kernel)) (zNil))
def n8C := (BC (C 5 2097152 24 [0x1000468002240010a0008000000]))
def n8X := cutIndex n8Z n8C
def n8t : Tabs := (n8C.flatten.map (mkCut true n8Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 5 12 4 n8X := mkDagCfgOf n8B n8tp (cutIndex_flat _ _) (by decide +kernel)
def n8d4 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 5 := by
  have f4 := S n8cfg (nx := B []) (nl := 0) (Z n8T 3) rfl rfl
  have q4 : L n8T 4 n8d4 := (f4 n8d4 (U 8 170 [0x8d1000]) (by decide +kernel))
  exact lowSearch n8B q4 (by decide +kernel)
def n9T := 0xab80ab80ab80ab8
def n9R : List Nat := [0,1,2,3]
def n9E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n9B : Bp n9T n9R n9E := by decide +kernel
def n9z0 : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xff,3,[0,2,1],false)]
def n9Z : List SliceD := n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : GoodSlices n9R n9T n9Z :=
  (show GoodSlices n9R n9T n9z0 from zCons (mkMap (m := 0x6421) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x6402) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x462) n3B n3L (by decide +kernel)) (zNil))))
def n9C := (BC (C 4 16777216 21 [0x100041400000000000800000]))
def n9X := cutIndex n9Z n9C
def n9t : Tabs := (n9C.flatten.map (mkCut true n9Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 4 6 10 n9X := mkDagCfgOf n9B n9tp (cutIndex_flat _ _) (by decide +kernel)
def n9w : Code := (J (J (V 78) (J (V 69) (V 106))) (J (J (V 50) (J (V 13) (V 125))) (J (J (J (V 49) (V 109)) (J (V 126) (V 141))) (V 94))))
def n9d3 := F Wd 125 (Y n9w 141 128 [0x3b83dc15])
def n9x3 := (B n9d3)
def n9d4 := F Wd 125 (Y n9w 141 128 [0x1dc5cf88ef115])
def n9x4 := (B n9d4)
def n9d5 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 6 := by
  have f3 := S n9cfg (nx := B []) (nl := 0) (Z n9T 2) rfl rfl
  have q3 : L n9T 3 n9d3 := (f3 n9d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n9d3.length := by decide +kernel
  have f4 := S n9cfg (nx := n9x3) q3 e3 rfl
  have q4 : L n9T 4 n9d4 := (f4 n9d4 (U 8 170 [0x2103ac4]) (by decide +kernel))
  have e4 : 3 = n9d4.length := by decide +kernel
  have f5 := S n9cfg (nx := n9x4) q4 e4 rfl
  have q5 : L n9T 5 n9d5 := (f5 n9d5 (U 8 170 [0x4a02590492048249249]) (by decide +kernel))
  exact lowSearch n9B q5 (by decide +kernel)
def n10T := 0xacfcacfcacfcacfc
def n10R : List Nat := [0,1,2,3]
def n10E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem n10B : Bp n10T n10R n10E := by decide +kernel
def n10z0 : List SliceD := [(0x5555,3,[1,2,3],false)]
def n10Z : List SliceD := n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : GoodSlices n10R n10T n10Z :=
  (show GoodSlices n10R n10T n10z0 from zCons (mkMap (m := 0x6420) n0B n0L (by decide +kernel)) (zNil))
def n10C := (BC (C 1 2 512 [0x0]))
def n10X := cutIndex n10Z n10C
def n10t : Tabs := (n10C.flatten.map (mkCut true n10Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 1 10 6 n10X := mkDagCfgOf n10B n10tp (cutIndex_flat _ _) (by decide +kernel)
def n10d3 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 4 := by
  have f3 := S n10cfg (nx := B []) (nl := 0) (Z n10T 2) rfl rfl
  have q3 : L n10T 3 n10d3 := (f3 n10d3 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n10B q3 (by decide +kernel)
def n11T := 0x38a038a038a038a
def n11R : List Nat := [0,1,2,3]
def n11E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem n11B : Bp n11T n11R n11E := by decide +kernel
def n11z0 : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xf0f,3,[0,3,1],false)]
def n11Z : List SliceD := n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : GoodSlices n11R n11T n11Z :=
  (show GoodSlices n11R n11T n11z0 from zCons (mkMap (m := 0x2461) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x4062) n0B n0L (by decide +kernel)) (zNil)))
def n11C := (BC (C 2 8388608 22 [0x200000000000]))
def n11X := cutIndex n11Z n11C
def n11t : Tabs := (n11C.flatten.map (mkCut true n11Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 2 5 11 n11X := mkDagCfgOf n11B n11tp (cutIndex_flat _ _) (by decide +kernel)
def n11w : Code := (J (J (V 69) (V 94)) (J (J (V 50) (V 78)) (J (J (V 9) (V 92)) (J (V 125) (V 141)))))
def n11d3 := F Wd 125 (Y n11w 141 128 [0x6b0bd43])
def n11x3 := (B n11d3)
def n11d4 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 5 := by
  have f3 := S n11cfg (nx := B []) (nl := 0) (Z n11T 2) rfl rfl
  have q3 : L n11T 3 n11d3 := (f3 n11d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n11d3.length := by decide +kernel
  have f4 := S n11cfg (nx := n11x3) q3 e3 rfl
  have q4 : L n11T 4 n11d4 := (f4 n11d4 (U 4 256 [0x78]) (by decide +kernel))
  exact lowSearch n11B q4 (by decide +kernel)
def n12T := 0x2efe2efe2efe2efe
def n12R : List Nat := [0,1,2,3]
def n12E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n12B : Bp n12T n12R n12E := by decide +kernel
def n12z0 : List SliceD := [(0x5555,3,[1,2,3],false),(0xff00,3,[0,1,2],false)]
def n12Z : List SliceD := n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : GoodSlices n12R n12T n12Z :=
  (show GoodSlices n12R n12T n12z0 from zCons (mkMap (m := 0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x1642) n0B n0L (by decide +kernel)) (zNil)))
def n12C := (BC (C 2 8388608 22 [0x200000000000]))
def n12X := cutIndex n12Z n12C
def n12t : Tabs := (n12C.flatten.map (mkCut true n12Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 2 11 5 n12X := mkDagCfgOf n12B n12tp (cutIndex_flat _ _) (by decide +kernel)
def n12w : Code := (J (J (V 69) (V 78)) (J (J (V 50) (V 94)) (J (J (V 75) (V 76)) (J (V 125) (V 141)))))
def n12d3 := F Wd 125 (Y n12w 141 128 [0x6c63d61])
def n12x3 := (B n12d3)
def n12d4 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 5 := by
  have f3 := S n12cfg (nx := B []) (nl := 0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3 := (f3 n12d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n12d3.length := by decide +kernel
  have f4 := S n12cfg (nx := n12x3) q3 e3 rfl
  have q4 : L n12T 4 n12d4 := (f4 n12d4 (U 4 256 [0x63]) (by decide +kernel))
  exact lowSearch n12B q4 (by decide +kernel)
def n13T := 0x8a808a808a808a8
def n13R : List Nat := [0,1,2,3]
def n13E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem n13B : Bp n13T n13R n13E := by decide +kernel
def n13Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : GoodSlices n13R n13T n13Z :=
  zNil
def n13C := (BC [])
def n13X := cutIndex n13Z n13C
def n13t : Tabs := (n13C.flatten.map (mkCut true n13Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 0 4 12 n13X := mkDagCfgOf n13B n13tp (cutIndex_flat _ _) (by decide +kernel)
def n13d3 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 4 := by
  have f3 := S n13cfg (nx := B []) (nl := 0) (Z n13T 2) rfl rfl
  have q3 : L n13T 3 n13d3 := (f3 n13d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n13B q3 (by decide +kernel)
def n14T := 0x88ba88ba88ba88ba
def n14R : List Nat := [0,1,2,3]
def n14E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n14B : Bp n14T n14R n14E := by decide +kernel
def n14Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : GoodSlices n14R n14T n14Z :=
  zNil
def n14C := (BC [])
def n14X := cutIndex n14Z n14C
def n14t : Tabs := (n14C.flatten.map (mkCut true n14Z),[],[],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 0 7 9 n14X := mkDagCfgOf n14B n14tp (cutIndex_flat _ _) (by decide +kernel)
def n14d3 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 4 := by
  have f3 := S n14cfg (nx := B []) (nl := 0) (Z n14T 2) rfl rfl
  have q3 : L n14T 3 n14d3 := (f3 n14d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n14B q3 (by decide +kernel)
def n15T := 0x38bcf8a038bcf8a
def n15R : List Nat := [0,1,2,3,4]
def n15E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,0,16)]
theorem n15B : Bp n15T n15R n15E := by decide +kernel
def n15z0 : List SliceD := [(0x55555555,5,[3,1,2,4],false),(0xaaaaaaaa,4,[3,4,2,1],true),(0xc0c0c0c,3,[0,3,4],false),(0xf0f0f0f,5,[0,3,4,1],false),(0xf0f0f0f0,4,[1,0,3,4],false),(0xff00ff,4,[0,1,4,2],false),(0x55005500,3,[4,2,1],true),(0xffff0000,4,[3,2,1,0],true)]
def n15Z : List SliceD := n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : GoodSlices n15R n15T n15Z :=
  (show GoodSlices n15R n15T n15z0 from zCons (mkMap (m := 0x82640) n11B n11L (by decide +kernel)) (zCons (mkMap (m := 0x42681) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x64012) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x64082) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x86124) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x60842) n14B n14L (by decide +kernel)) (zCons (mkMap (m := 0x21460) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x12468) n10B n10L (by decide +kernel)) (zNil)))))))))
def n15C := (BC (C 11 33554432 20 [0x34001a1800000100045e000000000002800000d000214000004000003000000400000]))
def n15X := cutIndex n15Z n15C
def n15t : Tabs := (n15C.flatten.map (mkCut true n15Z),[],[[]],[1,3,7,8,9,10,11,14,15,16,17,19,23,24,25],[0,2,4,5,6,12,13,18,20,21,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 11 15 17 n15X := mkDagCfgOf n15B n15tp (cutIndex_flat _ _) (by decide +kernel)
def n15w : Code := (J (J (V 116) (J (J (V 126) (V 141)) (V 78))) (J (J (J (V 50) (V 92)) (J (V 101) (J (V 65) (V 125)))) (J (V 69) (V 94))))
def n15d4 := F Wd 125 ((U 128 73 [0x74cb7ae45]).take 5)
def n15x4 := (B n15d4)
def n15d5 := F Wd 125 (Y n15w 141 128 [0x117e7d3cb23e6d1])
def n15x5 := (B n15d5)
def n15d6 := F Wd 125 ((U 128 73 [0x74bd3a2b2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 7 := by
  have f4 := S n15cfg (nx := B []) (nl := 0) (Z n15T 3) rfl rfl
  have q4 : L n15T 4 n15d4 := (f4 n15d4 (U 2 512 []) (by decide +kernel))
  have e4 : 1 = n15d4.length := by decide +kernel
  have f5 := S n15cfg (nx := n15x4) q4 e4 rfl
  have q5 : L n15T 5 n15d5 := (f5 n15d5 (U 16 128 [0x1501154b238ba32]) (by decide +kernel))
  have e5 : 3 = n15d5.length := by decide +kernel
  have f6 := S n15cfg (nx := n15x5) q5 e5 rfl
  have q6 : L n15T 6 n15d6 := (f6 n15d6 (U 16 128 [0x177527232323377b3135932c230701061d0102030301]) (by decide +kernel))
  exact lowSearch n15B q6 (by decide +kernel)
def n16T := 0xac80ac80ac80ac8
def n16R : List Nat := [0,1,2,3]
def n16E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n16B : Bp n16T n16R n16E := by decide +kernel
def n16z0 : List SliceD := [(0xaaaa,3,[1,3,2],false),(0xcccc,3,[0,2,3],false)]
def n16Z : List SliceD := n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : GoodSlices n16R n16T n16Z :=
  (show GoodSlices n16R n16T n16z0 from zCons (mkMap (m := 0x4621) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6412) n0B n0L (by decide +kernel)) (zNil)))
def n16C := (BC (C 2 8388608 22 [0x200000000000]))
def n16X := cutIndex n16Z n16C
def n16t : Tabs := (n16C.flatten.map (mkCut true n16Z),[],[[],[0,2]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 2 5 11 n16X := mkDagCfgOf n16B n16tp (cutIndex_flat _ _) (by decide +kernel)
def n16d3 := F Wd 125 ((U 128 73 [0xbd3990c]).take 4)
def n16x3 := (B n16d3)
def n16d4 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 5 := by
  have f3 := S n16cfg (nx := B []) (nl := 0) (Z n16T 2) rfl rfl
  have q3 : L n16T 3 n16d3 := (f3 n16d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n16d3.length := by decide +kernel
  have f4 := S n16cfg (nx := n16x3) q3 e3 rfl
  have q4 : L n16T 4 n16d4 := (f4 n16d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact lowSearch n16B q4 (by decide +kernel)
def n17T := 0xaefeaefeaefeaefe
def n17R : List Nat := [0,1,2,3]
def n17E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n17B : Bp n17T n17R n17E := by decide +kernel
def n17Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : GoodSlices n17R n17T n17Z :=
  zNil
def n17C := (BC [])
def n17X := cutIndex n17Z n17C
def n17t : Tabs := (n17C.flatten.map (mkCut true n17Z),[],[],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 0 12 4 n17X := mkDagCfgOf n17B n17tp (cutIndex_flat _ _) (by decide +kernel)
def n17d3 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 4 := by
  have f3 := S n17cfg (nx := B []) (nl := 0) (Z n17T 2) rfl rfl
  have q3 : L n17T 3 n17d3 := (f3 n17d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n17B q3 (by decide +kernel)
def n18T := 0xaaccfac8aaccfac8
def n18R : List Nat := [0,1,2,3,4]
def n18E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,2,18)]
theorem n18B : Bp n18T n18R n18E := by decide +kernel
def n18z0 : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xcccccccc,4,[0,2,4,3],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xf0f0000,3,[0,1,3],false)]
def n18Z : List SliceD := n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : GoodSlices n18R n18T n18Z :=
  (show GoodSlices n18R n18T n18z0 from zCons (mkMap (m := 0x86420) n16B n16L (by decide +kernel)) (zCons (mkMap (m := 0x68412) n17B n17L (by decide +kernel)) (zCons (mkMap (m := 0x86142) n10B n10L (by decide +kernel)) (zCons (mkMap (m := 0x16042) n3B n3L (by decide +kernel)) (zNil)))))
def n18C := (BC (C 5 16777216 21 [0x100042400000000000c00000800000]))
def n18X := cutIndex n18Z n18C
def n18t : Tabs := (n18C.flatten.map (mkCut true n18Z),[],[],[3,6,7,9,11,12,13,14,15,18,19,22,23,25,27,29,31],[0,1,2,4,5,8,10,16,17,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 5 17 15 n18X := mkDagCfgOf n18B n18tp (cutIndex_flat _ _) (by decide +kernel)
def n18d5 := F Wd 125 ((U 128 73 [0x74bd3a2b2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 6 := by
  have f5 := S n18cfg (nx := B []) (nl := 0) (Z n18T 4) rfl rfl
  have q5 : L n18T 5 n18d5 := (f5 n18d5 (U 8 170 [0x223448]) (by decide +kernel))
  exact lowSearch n18B q5 (by decide +kernel)
def n19T := 0x2ee02ee02ee02ee
def n19R : List Nat := [0,1,2,3]
def n19E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n19B : Bp n19T n19R n19E := by decide +kernel
def n19Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : GoodSlices n19R n19T n19Z :=
  zNil
def n19C := (BC [])
def n19X := cutIndex n19Z n19C
def n19t : Tabs := (n19C.flatten.map (mkCut true n19Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 0 7 9 n19X := mkDagCfgOf n19B n19tp (cutIndex_flat _ _) (by decide +kernel)
def n19d3 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 4 := by
  have f3 := S n19cfg (nx := B []) (nl := 0) (Z n19T 2) rfl rfl
  have q3 : L n19T 3 n19d3 := (f3 n19d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n19B q3 (by decide +kernel)
def n20T := 0x88b888b888b888b8
def n20R : List Nat := [0,1,2,3]
def n20E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n20B : Bp n20T n20R n20E := by decide +kernel
def n20z0 : List SliceD := [(0xf0f0,3,[3,1,0],true)]
def n20Z : List SliceD := n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : GoodSlices n20R n20T n20Z :=
  (show GoodSlices n20R n20T n20z0 from zCons (mkMap (m := 0x2146) n0B n0L (by decide +kernel)) (zNil))
def n20C := (BC (C 1 2 512 [0x0]))
def n20X := cutIndex n20Z n20C
def n20t : Tabs := (n20C.flatten.map (mkCut true n20Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 1 6 10 n20X := mkDagCfgOf n20B n20tp (cutIndex_flat _ _) (by decide +kernel)
def n20d3 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 4 := by
  have f3 := S n20cfg (nx := B []) (nl := 0) (Z n20T 2) rfl rfl
  have q3 : L n20T 3 n20d3 := (f3 n20d3 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n20B q3 (by decide +kernel)
def n21T := 0x88b8dcfc88b8dcfc
def n21R : List Nat := [0,1,2,3,4]
def n21E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,5,13),(4,2,18)]
theorem n21B : Bp n21T n21R n21E := by decide +kernel
def n21z0 : List SliceD := [(0x55555555,4,[2,1,3,4],false),(0xf0f0f0f0,5,[3,4,1,0],true),(0xff00ff,4,[0,2,1,4],false),(0xff00ff00,4,[1,0,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
def n21Z : List SliceD := n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : GoodSlices n21R n21T n21Z :=
  (show GoodSlices n21R n21T n21z0 from zCons (mkMap (m := 0x86240) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x42168) n16B n16L (by decide +kernel)) (zCons (mkMap (m := 0x80462) n10B n10L (by decide +kernel)) (zCons (mkMap (m := 0x81624) n14B n14L (by decide +kernel)) (zCons (mkMap (m := 0x18642) n20B n20L (by decide +kernel)) (zNil))))))
def n21C := (BC (C 10 33554432 20 [0xa000845000414800319400198a000cb0000004000003000000800000000000]))
def n21X := cutIndex n21Z n21C
def n21t : Tabs := (n21C.flatten.map (mkCut true n21Z),[],[[]],[2,3,4,5,6,7,10,11,12,14,15,19,20,21,23,27,31],[0,1,8,9,13,16,17,18,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 10 17 15 n21X := mkDagCfgOf n21B n21tp (cutIndex_flat _ _) (by decide +kernel)
def n21w : Code := (J (J (J (V 94) (J (J (J (V 141) (V 38)) (V 27)) (J (V 42) (V 106)))) (J (V 78) (V 116))) (J (J (J (J (J (V 75) (V 128)) (J (J (V 7) (V 26)) (J (V 28) (V 32)))) (J (J (J (V 52) (V 53)) (J (V 65) (V 104))) (V 117))) (V 50)) (J (V 69) (J (J (J (J (V 127) (V 130)) (V 30)) (V 126)) (V 125)))))
def n21h : Code := (J (J (J (V 4) (V 3)) (J (V 2) (J (J (V 8) (V 9)) (J (V 6) (J (V 7) (V 5)))))) (J (J (V 0) (V 1)) (V 10)))
def n21d3 := F Wd 125 ((U 128 73 [0xd13a2b2]).take 4)
def n21x3 := (B n21d3)
def n21d4 := F Wd 125 (Y n21w 141 256 [0x704e4fe789df0626f840bbf13acfc84e4fca76e9d64ff83ac7f721c876e1d65f3b3d3f3b4a3f9da11])
def n21x4 := (B n21d4)
def n21d5 := F Wd 125 (Y n21w 141 256 [0x7721c841f040bbe09a9bfa384eb3f04ec9f82778fe4ecff83b4])
def n21x5 := (B n21d5)
def n21d6 := F Wd 125 ((U 128 73 [0x74bd3a2b2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 7 := by
  have f3 := S n21cfg (nx := B []) (nl := 0) (Z n21T 2) rfl rfl
  have q3 : L n21T 3 n21d3 := (f3 n21d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n21d3.length := by decide +kernel
  have f4 := S n21cfg (nx := n21x3) q3 e3 rfl
  have q4 : L n21T 4 n21d4 := (f4 n21d4 (U 16 128 [0xa89]) (by decide +kernel))
  have e4 : 15 = n21d4.length := by decide +kernel
  have f5 := S n21cfg (nx := n21x4) q4 e4 rfl
  have q5 : L n21T 5 n21d5 := (f5 n21d5 (U 32 102 [0x84240c6f452e2110852caee2901305462804863468d31c06002a024c62b04186263248c4363dae52c21]) (by decide +kernel))
  have e5 : 10 = n21d5.length := by decide +kernel
  have f6 := S n21cfg (nx := n21x5) q5 e5 rfl
  have q6 : L n21T 6 n21d6 := (f6 n21d6 (Y n21h 10 32 [0x1504a05952b19810d7c53d4576db5dbf32c1851a696e639]) (by decide +kernel))
  exact lowSearch n21B q6 (by decide +kernel)
def n22T := 0x1a1a1a1a1a1a1a1a
def n22R : List Nat := [0,1,2]
def n22E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n22B : Bp n22T n22R n22E := by decide +kernel
def n22Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : GoodSlices n22R n22T n22Z :=
  zNil
def n22C := (BC [])
def n22X := cutIndex n22Z n22C
def n22t : Tabs := (n22C.flatten.map (mkCut true n22Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 0 3 5 n22X := mkDagCfgOf n22B n22tp (cutIndex_flat _ _) (by decide +kernel)
def n22w : Code := (J (J (V 50) (J (J (V 75) (V 126)) (V 125))) (J (V 78) (J (J (V 141) (J (V 27) (V 38))) (J (J (V 52) (V 54)) (J (V 69) (V 73))))))
def n22d1 := F Wd 125 ((U 128 73 [0x4e93f5a32]).take 5)
def n22x1 := (B n22d1)
def n22d2 := F Wd 125 (Y n22w 141 128 [0xa54dcc9bc8b])
def n22x2 := (B n22d2)
def n22d3 := F Wd 125 ((U 128 73 [0x13a2b2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 4 := by
  have f1 := S n22cfg (nx := B []) (nl := 0) (Z n22T 0) rfl rfl
  have q1 : L n22T 1 n22d1 := (f1 n22d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n22d1.length := by decide +kernel
  have f2 := S n22cfg (nx := n22x1) q1 e1 rfl
  have q2 : L n22T 2 n22d2 := (f2 n22d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 4 = n22d2.length := by decide +kernel
  have f3 := S n22cfg (nx := n22x2) q2 e2 rfl
  have q3 : L n22T 3 n22d3 := (f3 n22d3 (U 4 256 [0x27]) (by decide +kernel))
  exact lowSearch n22B q3 (by decide +kernel)
def n23T := 0x1afa1afa1afa1afa
def n23R : List Nat := [0,1,2,3]
def n23E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem n23B : Bp n23T n23R n23E := by decide +kernel
def n23z0 : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
def n23Z : List SliceD := n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : GoodSlices n23R n23T n23Z :=
  (show GoodSlices n23R n23T n23z0 from zCons (mkMap (m := 0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x6412) n0B n0L (by decide +kernel)) (zNil)))
def n23C := (BC (C 4 8388608 22 [0x20008c40011000000400000]))
def n23X := cutIndex n23Z n23C
def n23t : Tabs := (n23C.flatten.map (mkCut true n23Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 4 9 7 n23X := mkDagCfgOf n23B n23tp (cutIndex_flat _ _) (by decide +kernel)
def n23d4 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 5 := by
  have f4 := S n23cfg (nx := B []) (nl := 0) (Z n23T 3) rfl rfl
  have q4 : L n23T 4 n23d4 := (f4 n23d4 (U 4 256 [0xe114]) (by decide +kernel))
  exact lowSearch n23B q4 (by decide +kernel)
def n24T := 0x388038803880388
def n24R : List Nat := [0,1,2,3]
def n24E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n24B : Bp n24T n24R n24E := by decide +kernel
def n24z0 : List SliceD := [(0xaaaa,4,[1,2,3],false)]
def n24Z : List SliceD := n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : GoodSlices n24R n24T n24Z :=
  (show GoodSlices n24R n24T n24z0 from zCons (mkMap (m := 0x6421) n22B n22L (by decide +kernel)) (zNil))
def n24C := (BC (C 5 2097152 24 [0x1000478002240008e0004200000]))
def n24X := cutIndex n24Z n24C
def n24t : Tabs := (n24C.flatten.map (mkCut true n24Z),[],[],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 5 4 12 n24X := mkDagCfgOf n24B n24tp (cutIndex_flat _ _) (by decide +kernel)
def n24d4 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 5 := by
  have f4 := S n24cfg (nx := B []) (nl := 0) (Z n24T 3) rfl rfl
  have q4 : L n24T 4 n24d4 := (f4 n24d4 (U 8 170 [0x8d1000]) (by decide +kernel))
  exact lowSearch n24B q4 (by decide +kernel)
def n25T := 0xbfa0bfa0bfa0bfa
def n25R : List Nat := [0,1,2,3]
def n25E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem n25B : Bp n25T n25R n25E := by decide +kernel
def n25z0 : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
def n25Z : List SliceD := n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : GoodSlices n25R n25T n25Z :=
  (show GoodSlices n25R n25T n25z0 from zCons (mkMap (m := 0x6402) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x6412) n0B n0L (by decide +kernel)) (zNil)))
def n25C := (BC (C 4 8388608 22 [0x20004440008400000400000]))
def n25X := cutIndex n25Z n25C
def n25t : Tabs := (n25C.flatten.map (mkCut true n25Z),[],[],[1,3,4,5,6,7,8,9,11],[0,2,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 4 9 7 n25X := mkDagCfgOf n25B n25tp (cutIndex_flat _ _) (by decide +kernel)
def n25d4 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 5 := by
  have f4 := S n25cfg (nx := B []) (nl := 0) (Z n25T 3) rfl rfl
  have q4 : L n25T 4 n25d4 := (f4 n25d4 (U 4 256 [0x14e4]) (by decide +kernel))
  exact lowSearch n25B q4 (by decide +kernel)
def n26T := 0xbfafffa0bfafffa
def n26R : List Nat := [0,1,2,3,4]
def n26E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,0,4),(3,0,8),(4,10,26)]
theorem n26B : Bp n26T n26R n26E := by decide +kernel
def n26z0 : List SliceD := [(0x55555555,5,[2,1,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xffff0000,5,[0,1,2,3],false)]
def n26Z : List SliceD := n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : GoodSlices n26R n26T n26Z :=
  (show GoodSlices n26R n26T n26z0 from zCons (mkMap (m := 0x86240) n23B n23L (by decide +kernel)) (zCons (mkMap (m := 0x86402) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x86412) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x18642) n25B n25L (by decide +kernel)) (zNil)))))
def n26C := (BC (C 11 16777216 21 [0x500068900068c00000800000400000d0004150002190002110006a100068000000]))
def n26X := cutIndex n26Z n26C
def n26t : Tabs := (n26C.flatten.map (mkCut true n26Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,24,25,27],[0,2,16,18,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 11 23 9 n26X := mkDagCfgOf n26B n26tp (cutIndex_flat _ _) (by decide +kernel)
def n26w : Code := (J (J (J (J (J (V 127) (V 128)) (J (J (V 13) (V 51)) (J (V 87) (V 96)))) (V 78)) (J (V 116) (J (V 88) (V 93)))) (J (J (V 69) (J (J (J (V 107) (V 129)) (V 21)) (V 50))) (J (V 94) (J (V 125) (J (J (V 141) (V 76)) (J (V 109) (V 126)))))))
def n26h : Code := (J (J (V 0) (V 11)) (J (J (J (V 7) (J (V 9) (V 10))) (V 8)) (J (J (J (V 4) (V 5)) (J (J (V 2) (V 3)) (V 1))) (V 6))))
def n26d3 := F Wd 125 ((U 128 73 [0xbb62295]).take 4)
def n26x3 := (B n26d3)
def n26d4 := F Wd 125 (Y n26w 141 256 [0x5f3013627e9b5e5d38687165e1c1fe875d363ff43b5])
def n26x4 := (B n26d4)
def n26d5 := F Wd 125 (Y n26w 141 256 [0x29b42e9f707d009cbceba70ed5d38748])
def n26x5 := (B n26d5)
def n26d6 := F Wd 125 ((U 128 73 [0x74bd3a2b2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 7 := by
  have f3 := S n26cfg (nx := B []) (nl := 0) (Z n26T 2) rfl rfl
  have q3 : L n26T 3 n26d3 := (f3 n26d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n26d3.length := by decide +kernel
  have f4 := S n26cfg (nx := n26x3) q3 e3 rfl
  have q4 : L n26T 4 n26d4 := (f4 n26d4 (U 16 128 [0xbbb]) (by decide +kernel))
  have e4 : 9 = n26d4.length := by decide +kernel
  have f5 := S n26cfg (nx := n26x4) q4 e4 rfl
  have q5 : L n26T 5 n26d5 := (f5 n26d5 (U 32 102 [0x2cca5644002906420c8343da73090b6a5495292108661098f10496c399c831c10]) (by decide +kernel))
  have e5 : 6 = n26d5.length := by decide +kernel
  have f6 := S n26cfg (nx := n26x5) q5 e5 rfl
  have q6 : L n26T 6 n26d6 := (f6 n26d6 (Y n26h 11 32 [0xdb6bab6dac973e6d7fff8ffffff8fe00000420000]) (by decide +kernel))
  exact lowSearch n26B q6 (by decide +kernel)
def n27T := 0x1818181818181818
def n27R : List Nat := [0,1,2]
def n27E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n27B : Bp n27T n27R n27E := by decide +kernel
def n27Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : GoodSlices n27R n27T n27Z :=
  zNil
def n27C := (BC [])
def n27X := cutIndex n27Z n27C
def n27t : Tabs := (n27C.flatten.map (mkCut true n27Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 0 2 6 n27X := mkDagCfgOf n27B n27tp (cutIndex_flat _ _) (by decide +kernel)
def n27w : Code := (J (J (V 78) (J (J (J (V 88) (V 127)) (J (V 141) (V 18))) (J (J (V 43) (V 75)) (J (V 126) (J (V 24) (V 25)))))) (J (J (J (J (J (V 27) (V 29)) (J (V 40) (V 44))) (J (J (V 47) (V 52)) (J (V 74) (V 82)))) (V 50)) (J (V 125) (V 69))))
def n27d2 := F Wd 125 (Y n27w 141 128 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n27x2 := (B n27d2)
def n27d3 := F Wd 125 (Y n27w 141 128 [0x11122deb3dc59e999e82cf5e67ba])
def n27x3 := (B n27d3)
def n27d4 := F Wd 125 ((U 128 73 [0x13a2b2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 5 := by
  have f2 := S n27cfg (nx := B []) (nl := 0) (Z n27T 1) rfl rfl
  have q2 : L n27T 2 n27d2 := (f2 n27d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n27d2.length := by decide +kernel
  have f3 := S n27cfg (nx := n27x2) q2 e2 rfl
  have q3 : L n27T 3 n27d3 := (f3 n27d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n27d3.length := by decide +kernel
  have f4 := S n27cfg (nx := n27x3) q3 e3 rfl
  have q4 : L n27T 4 n27d4 := (f4 n27d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact lowSearch n27B q4 (by decide +kernel)
def n28T := 0x3ce03ce03ce03ce
def n28R : List Nat := [0,1,2,3]
def n28E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n28B : Bp n28T n28R n28E := by decide +kernel
def n28z0 : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xf0f,4,[0,1,3],false)]
def n28Z : List SliceD := n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : GoodSlices n28R n28T n28Z :=
  (show GoodSlices n28R n28T n28z0 from zCons (mkMap (m := 0x2461) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n7B n7L (by decide +kernel)) (zNil)))
def n28C := (BC (C 4 8388608 22 [0xa0008500000280011000000]))
def n28X := cutIndex n28Z n28C
def n28t : Tabs := (n28C.flatten.map (mkCut true n28Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 4 7 9 n28X := mkDagCfgOf n28B n28tp (cutIndex_flat _ _) (by decide +kernel)
def n28d4 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 5 := by
  have f4 := S n28cfg (nx := B []) (nl := 0) (Z n28T 3) rfl rfl
  have q4 : L n28T 4 n28d4 := (f4 n28d4 (U 4 256 [0xac84]) (by decide +kernel))
  exact lowSearch n28B q4 (by decide +kernel)
def n29T := 0x1e1e1e1e1e1e1e1e
def n29R : List Nat := [0,1,2]
def n29E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n29B : Bp n29T n29R n29E := by decide +kernel
def n29Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : GoodSlices n29R n29T n29Z :=
  zNil
def n29C := (BC [])
def n29X := cutIndex n29Z n29C
def n29t : Tabs := (n29C.flatten.map (mkCut true n29Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 0 4 4 n29X := mkDagCfgOf n29B n29tp (cutIndex_flat _ _) (by decide +kernel)
def n29w : Code := (J (J (V 75) (J (V 50) (V 69))) (J (J (V 125) (J (V 24) (V 141))) (V 78)))
def n29d1 := F Wd 125 ((U 128 73 [0x274b]).take 2)
def n29x1 := (B n29d1)
def n29d2 := F Wd 125 (Y n29w 141 128 [0x70e23e5])
def n29x2 := (B n29d2)
def n29d3 := F Wd 125 ((U 128 73 [0x13a2b2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 4 := by
  have f1 := S n29cfg (nx := B []) (nl := 0) (Z n29T 0) rfl rfl
  have q1 : L n29T 1 n29d1 := (f1 n29d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n29d1.length := by decide +kernel
  have f2 := S n29cfg (nx := n29x1) q1 e1 rfl
  have q2 : L n29T 2 n29d2 := (f2 n29d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n29d2.length := by decide +kernel
  have f3 := S n29cfg (nx := n29x2) q2 e2 rfl
  have q3 : L n29T 3 n29d3 := (f3 n29d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact lowSearch n29B q3 (by decide +kernel)
def n30T := 0x1ee01ee01ee01ee
def n30R : List Nat := [0,1,2,3]
def n30E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n30B : Bp n30T n30R n30E := by decide +kernel
def n30z0 : List SliceD := [(0x5555,4,[1,2,3],false)]
def n30Z : List SliceD := n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : GoodSlices n30R n30T n30Z :=
  (show GoodSlices n30R n30T n30z0 from zCons (mkMap (m := 0x6420) n22B n22L (by decide +kernel)) (zNil))
def n30C := (BC (C 5 2097152 24 [0x1000478002240008e0004200000]))
def n30X := cutIndex n30Z n30C
def n30t : Tabs := (n30C.flatten.map (mkCut true n30Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 5 7 9 n30X := mkDagCfgOf n30B n30tp (cutIndex_flat _ _) (by decide +kernel)
def n30d4 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 5 := by
  have f4 := S n30cfg (nx := B []) (nl := 0) (Z n30T 3) rfl rfl
  have q4 : L n30T 4 n30d4 := (f4 n30d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact lowSearch n30B q4 (by decide +kernel)
def n31T := 0xbcbcbcbcbcbcbcbc
def n31R : List Nat := [0,1,2]
def n31E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem n31B : Bp n31T n31R n31E := by decide +kernel
def n31Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : GoodSlices n31R n31T n31Z :=
  zNil
def n31C := (BC [])
def n31X := cutIndex n31Z n31C
def n31t : Tabs := (n31C.flatten.map (mkCut true n31Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 0 5 3 n31X := mkDagCfgOf n31B n31tp (cutIndex_flat _ _) (by decide +kernel)
def n31w : Code := (J (J (J (V 125) (V 141)) (V 69)) (J (V 78) (J (J (V 38) (V 39)) (J (V 43) (V 50)))))
def n31d1 := F Wd 125 ((U 128 73 [0x2727]).take 2)
def n31x1 := (B n31d1)
def n31d2 := F Wd 125 (Y n31w 141 128 [0xb3863])
def n31x2 := (B n31d2)
def n31d3 := F Wd 125 ((U 128 73 [0x13a2b2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 4 := by
  have f1 := S n31cfg (nx := B []) (nl := 0) (Z n31T 0) rfl rfl
  have q1 : L n31T 1 n31d1 := (f1 n31d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n31d1.length := by decide +kernel
  have f2 := S n31cfg (nx := n31x1) q1 e1 rfl
  have q2 : L n31T 2 n31d2 := (f2 n31d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 2 = n31d2.length := by decide +kernel
  have f3 := S n31cfg (nx := n31x2) q2 e2 rfl
  have q3 : L n31T 3 n31d3 := (f3 n31d3 (U 4 256 [0xb1]) (by decide +kernel))
  exact lowSearch n31B q3 (by decide +kernel)
def n32T := 0xbfc0bfc0bfc0bfc
def n32R : List Nat := [0,1,2,3]
def n32E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
theorem n32B : Bp n32T n32R n32E := by decide +kernel
def n32z0 : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f,4,[0,1,3],false)]
def n32Z : List SliceD := n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : GoodSlices n32R n32T n32Z :=
  (show GoodSlices n32R n32T n32z0 from zCons (mkMap (m := 0x6420) n29B n29L (by decide +kernel)) (zCons (mkMap (m := 0x6421) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n31B n31L (by decide +kernel)) (zNil))))
def n32C := (BC (C 6 16777216 21 [0x500042606542500041800000000000400000]))
def n32X := cutIndex n32Z n32C
def n32t : Tabs := (n32C.flatten.map (mkCut true n32Z),[],[[]],[2,3,4,5,6,7,8,9,11],[0,1,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 6 9 7 n32X := mkDagCfgOf n32B n32tp (cutIndex_flat _ _) (by decide +kernel)
def n32w : Code := (J (J (V 69) (V 94)) (J (J (J (J (V 12) (V 30)) (J (V 60) (V 81))) (V 50)) (J (V 78) (J (J (V 106) (V 126)) (J (V 141) (V 125))))))
def n32h : Code := (J (V 0) (J (V 2) (J (V 1) (J (J (V 5) (J (V 3) (V 4))) (V 6)))))
def n32d3 := F Wd 125 ((U 128 73 [0xbd462b2]).take 4)
def n32x3 := (B n32d3)
def n32d4 := F Wd 125 (Y n32w 141 128 [0x13ccbcc4dfccb1fcca1])
def n32x4 := (B n32d4)
def n32d5 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 6 := by
  have f3 := S n32cfg (nx := B []) (nl := 0) (Z n32T 2) rfl rfl
  have q3 : L n32T 3 n32d3 := (f3 n32d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 1 = n32d3.length := by decide +kernel
  have f4 := S n32cfg (nx := n32x3) q3 e3 rfl
  have q4 : L n32T 4 n32d4 := (f4 n32d4 (U 8 170 [0x58245588]) (by decide +kernel))
  have e4 : 4 = n32d4.length := by decide +kernel
  have f5 := S n32cfg (nx := n32x4) q4 e4 rfl
  have q5 : L n32T 5 n32d5 := (f5 n32d5 (Y n32h 6 16 [0x1557f6f9f8f555063006]) (by decide +kernel))
  exact lowSearch n32B q5 (by decide +kernel)
def n33T := 0x8fa08fa08fa08fa
def n33R : List Nat := [0,1,2,3]
def n33E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem n33B : Bp n33T n33R n33E := by decide +kernel
def n33Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : GoodSlices n33R n33T n33Z :=
  zNil
def n33C := (BC [])
def n33X := cutIndex n33Z n33C
def n33t : Tabs := (n33C.flatten.map (mkCut true n33Z),[],[],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 0 7 9 n33X := mkDagCfgOf n33B n33tp (cutIndex_flat _ _) (by decide +kernel)
def n33d3 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 4 := by
  have f3 := S n33cfg (nx := B []) (nl := 0) (Z n33T 2) rfl rfl
  have q3 : L n33T 3 n33d3 := (f3 n33d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n33B q3 (by decide +kernel)
def n34T := 0x8ada8ada8ada8ada
def n34R : List Nat := [0,1,2,3]
def n34E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,4,12)]
theorem n34B : Bp n34T n34R n34E := by decide +kernel
def n34z0 : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f0,3,[3,0,1],true)]
def n34Z : List SliceD := n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : GoodSlices n34R n34T n34Z :=
  (show GoodSlices n34R n34T n34z0 from zCons (mkMap (m := 0x4602) n22B n22L (by decide +kernel)) (zCons (mkMap (m := 0x2164) n0B n0L (by decide +kernel)) (zNil)))
def n34C := (BC (C 4 8388608 22 [0x80000040008c80010800000]))
def n34X := cutIndex n34Z n34C
def n34t : Tabs := (n34C.flatten.map (mkCut true n34Z),[],[],[1,3,4,6,7,9,11,15],[0,2,5,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 4 8 8 n34X := mkDagCfgOf n34B n34tp (cutIndex_flat _ _) (by decide +kernel)
def n34d4 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 5 := by
  have f4 := S n34cfg (nx := B []) (nl := 0) (Z n34T 3) rfl rfl
  have q4 : L n34T 4 n34d4 := (f4 n34d4 (U 4 256 [0xff90]) (by decide +kernel))
  exact lowSearch n34B q4 (by decide +kernel)
def n35T := 0x8bffcc008bffcc
def n35R : List Nat := [0,1,2,3,4]
def n35E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,16,20),(3,0,8),(4,0,16)]
theorem n35B : Bp n35T n35R n35E := by decide +kernel
def n35z0 : List SliceD := [(0x55555555,5,[1,3,2,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x11111111,4,[3,2,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0,4,[1,0,3,4],false),(0xff00ff,5,[1,0,4,2],false),(0xffff0000,4,[3,2,1,0],true)]
def n35Z : List SliceD := n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : GoodSlices n35R n35T n35Z :=
  (show GoodSlices n35R n35T n35z0 from zCons (mkMap (m := 0x84620) n30B n30L (by decide +kernel)) (zCons (mkMap (m := 0x86421) n25B n25L (by decide +kernel)) (zCons (mkMap (m := 0x62400) n22B n22L (by decide +kernel)) (zCons (mkMap (m := 0x86042) n32B n32L (by decide +kernel)) (zCons (mkMap (m := 0x86124) n33B n33L (by decide +kernel)) (zCons (mkMap (m := 0x60824) n34B n34L (by decide +kernel)) (zCons (mkMap (m := 0x12468) n17B n17L (by decide +kernel)) (zNil))))))))
def n35C := (BC (C 7 33554432 20 [0x3000002000000800000a000001000003000000000000]))
def n35X := cutIndex n35Z n35C
def n35t : Tabs := (n35C.flatten.map (mkCut true n35Z),[],[],[2,3,6,7,8,9,10,11,12,13,14,15,16,17,19,23],[0,1,4,5,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 7 16 16 n35X := mkDagCfgOf n35B n35tp (cutIndex_flat _ _) (by decide +kernel)
def n35d6 := F Wd 125 ((U 128 73 [0x74bd3a2b2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 7 := by
  have f6 := S n35cfg (nx := B []) (nl := 0) (Z n35T 5) rfl rfl
  have q6 : L n35T 6 n35d6 := (f6 n35d6 (U 8 170 [0x192f52766db6e131b6db92cb10240003000010000]) (by decide +kernel))
  exact lowSearch n35B q6 (by decide +kernel)
def n36T := 0x7f007f007f007f0
def n36R : List Nat := [0,1,2,3]
def n36E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n36B : Bp n36T n36R n36E := by decide +kernel
def n36z0 : List SliceD := [(0xaaaa,4,[2,1,3],false)]
def n36Z : List SliceD := n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : GoodSlices n36R n36T n36Z :=
  (show GoodSlices n36R n36T n36z0 from zCons (mkMap (m := 0x6241) n22B n22L (by decide +kernel)) (zNil))
def n36C := (BC (C 5 2097152 24 [0x1000478002240008e0004200000]))
def n36X := cutIndex n36Z n36C
def n36t : Tabs := (n36C.flatten.map (mkCut true n36Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 5 7 9 n36X := mkDagCfgOf n36B n36tp (cutIndex_flat _ _) (by decide +kernel)
def n36d4 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 5 := by
  have f4 := S n36cfg (nx := B []) (nl := 0) (Z n36T 3) rfl rfl
  have q4 : L n36T 4 n36d4 := (f4 n36d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact lowSearch n36B q4 (by decide +kernel)
def n37T := 0x7f207f207f207f2
def n37R : List Nat := [0,1,2,3]
def n37E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n37B : Bp n37T n37R n37E := by decide +kernel
def n37z0 : List SliceD := [(0xaaaa,3,[3,1,2],true),(0x3333,4,[0,2,3],false),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false)]
def n37Z : List SliceD := n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : GoodSlices n37R n37T n37Z :=
  (show GoodSlices n37R n37T n37z0 from zCons (mkMap (m := 0x2641) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6402) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x6214) n22B n22L (by decide +kernel)) (zCons (mkMap (m := 0x2064) n0B n0L (by decide +kernel)) (zNil)))))
def n37C := (BC (C 10 16777216 21 [0x500042900044900023500022a06a23606922800000400000c00000000000]))
def n37X := cutIndex n37Z n37C
def n37t : Tabs := (n37C.flatten.map (mkCut true n37Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 10 8 8 n37X := mkDagCfgOf n37B n37tp (cutIndex_flat _ _) (by decide +kernel)
def n37w : Code := (J (J (V 78) (J (V 125) (V 50))) (J (J (J (J (V 141) (V 18)) (J (V 84) (V 95))) (V 94)) (J (J (J (V 128) (J (V 9) (V 21))) (J (J (V 48) (V 88)) (J (V 109) (V 126)))) (V 69))))
def n37h : Code := (J (J (V 10) (V 0)) (J (J (J (J (V 8) (V 9)) (V 3)) (J (J (V 4) (V 5)) (J (V 6) (V 7)))) (J (V 1) (V 2))))
def n37d3 := F Wd 125 (Y n37w 141 256 [0xe4693e591a4f1])
def n37x3 := (B n37d3)
def n37d4 := F Wd 125 (Y n37w 141 128 [0xdace9ba7ca9f16a9f66a9fba7d154f93])
def n37x4 := (B n37d4)
def n37d5 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 6 := by
  have f3 := S n37cfg (nx := B []) (nl := 0) (Z n37T 2) rfl rfl
  have q3 : L n37T 3 n37d3 := (f3 n37d3 (U 8 170 [0x965]) (by decide +kernel))
  have e3 : 4 = n37d3.length := by decide +kernel
  have f4 := S n37cfg (nx := n37x3) q3 e3 rfl
  have q4 : L n37T 4 n37d4 := (f4 n37d4 (U 16 128 [0x10011811ab0076076cd329]) (by decide +kernel))
  have e4 : 7 = n37d4.length := by decide +kernel
  have f5 := S n37cfg (nx := n37x4) q4 e4 rfl
  have q5 : L n37T 5 n37d5 := (f5 n37d5 (Y n37h 10 32 [0x5a378fffdff3dca27130590274fbf]) (by decide +kernel))
  exact lowSearch n37B q5 (by decide +kernel)
def n38T := 0x1aa01aa01aa01aa
def n38R : List Nat := [0,1,2,3]
def n38E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n38B : Bp n38T n38R n38E := by decide +kernel
def n38z0 : List SliceD := [(0x3333,4,[0,2,3],false)]
def n38Z : List SliceD := n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok : GoodSlices n38R n38T n38Z :=
  (show GoodSlices n38R n38T n38z0 from zCons (mkMap (m := 0x6402) n22B n22L (by decide +kernel)) (zNil))
def n38C := (BC (C 5 2097152 24 [0x1000478002240008e0004200000]))
def n38X := cutIndex n38Z n38C
def n38t : Tabs := (n38C.flatten.map (mkCut true n38Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 5 5 11 n38X := mkDagCfgOf n38B n38tp (cutIndex_flat _ _) (by decide +kernel)
def n38d4 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 5 := by
  have f4 := S n38cfg (nx := B []) (nl := 0) (Z n38T 3) rfl rfl
  have q4 : L n38T 4 n38d4 := (f4 n38d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact lowSearch n38B q4 (by decide +kernel)
def n39T := 0x1fff0a001fff0a
def n39R : List Nat := [0,1,2,3,4]
def n39E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,1,5),(3,0,8),(4,0,16)]
theorem n39B : Bp n39T n39R n39E := by decide +kernel
def n39z0 : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0x22222222,3,[4,2,3],true),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,5,[0,3,2,4],false),(0x3030303,4,[0,3,4],false),(0xf0f0f0f0,5,[3,0,1,4],false),(0xff00ff,4,[4,0,1,2],false)]
def n39Z : List SliceD := n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : GoodSlices n39R n39T n39Z :=
  (show GoodSlices n39R n39T n39z0 from zCons (mkMap (m := 0x86420) n36B n36L (by decide +kernel)) (zCons (mkMap (m := 0x26401) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x86402) n37B n37L (by decide +kernel)) (zCons (mkMap (m := 0x84612) n28B n28L (by decide +kernel)) (zCons (mkMap (m := 0x64002) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x82164) n38B n38L (by decide +kernel)) (zCons (mkMap (m := 0x20864) n19B n19L (by decide +kernel)) (zNil))))))))
def n39C := (BC (C 9 33554432 20 [0x90006b480034c0000012000820000006000005000003000000400000]))
def n39X := cutIndex n39Z n39C
def n39t : Tabs := (n39C.flatten.map (mkCut true n39Z),[],[],[1,3,8,9,10,11,12,13,14,15,16,17,18,19,20],[0,2,4,5,6,7,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 9 15 17 n39X := mkDagCfgOf n39B n39tp (cutIndex_flat _ _) (by decide +kernel)
def n39h : Code := (J (J (J (V 4) (V 3)) (V 2)) (J (V 0) (J (J (V 6) (J (J (V 5) (V 7)) (J (V 8) (V 9)))) (V 1))))
def n39d6 := F Wd 125 ((U 128 73 [0x74bd3a2b2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 7 := by
  have f6 := S n39cfg (nx := B []) (nl := 0) (Z n39T 5) rfl rfl
  have q6 : L n39T 6 n39d6 := (f6 n39d6 (Y n39h 9 16 [0x2dfafd573abc8c379b27a69423805bd982c5]) (by decide +kernel))
  exact lowSearch n39B q6 (by decide +kernel)
def n40T := 0x7a007a007a007a0
def n40R : List Nat := [0,1,2,3]
def n40E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
theorem n40B : Bp n40T n40R n40E := by decide +kernel
def n40z0 : List SliceD := [(0xaaaa,4,[2,1,3],false),(0xcccc,5,[0,2,3],false)]
def n40Z : List SliceD := n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : GoodSlices n40R n40T n40Z :=
  (show GoodSlices n40R n40T n40z0 from zCons (mkMap (m := 0x6241) n22B n22L (by decide +kernel)) (zCons (mkMap (m := 0x6412) n27B n27L (by decide +kernel)) (zNil)))
def n40C := (BC (C 6 8388608 22 [0x280023d00046a0008b40011200000000000]))
def n40X := cutIndex n40Z n40C
def n40t : Tabs := (n40C.flatten.map (mkCut true n40Z),[],[],[5,7,8,9,10],[0,1,2,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 6 5 11 n40X := mkDagCfgOf n40B n40tp (cutIndex_flat _ _) (by decide +kernel)
def n40h : Code := (J (V 0) (J (J (J (V 4) (V 5)) (J (V 6) (J (V 2) (V 3)))) (V 1)))
def n40d5 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 6 := by
  have f5 := S n40cfg (nx := B []) (nl := 0) (Z n40T 4) rfl rfl
  have q5 : L n40T 5 n40d5 := (f5 n40d5 (Y n40h 6 8 [0x191eb7fffffc000]) (by decide +kernel))
  exact lowSearch n40B q5 (by decide +kernel)
def n41T := 0xafc0afc0afc0afc
def n41R : List Nat := [0,1,2,3]
def n41E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n41B : Bp n41T n41R n41E := by decide +kernel
def n41z0 : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,1,3],false)]
def n41Z : List SliceD := n41z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : GoodSlices n41R n41T n41Z :=
  (show GoodSlices n41R n41T n41z0 from zCons (mkMap (m := 0x6421) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n3B n3L (by decide +kernel)) (zNil)))
def n41C := (BC (C 4 8388608 22 [0x20008440010400000400000]))
def n41X := cutIndex n41Z n41C
def n41t : Tabs := (n41C.flatten.map (mkCut true n41Z),[],[],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 4 8 8 n41X := mkDagCfgOf n41B n41tp (cutIndex_flat _ _) (by decide +kernel)
def n41d4 := F Wd 125 ((U 128 73 [0xbd3a2b2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 5 := by
  have f4 := S n41cfg (nx := B []) (nl := 0) (Z n41T 3) rfl rfl
  have q4 : L n41T 4 n41d4 := (f4 n41d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact lowSearch n41B q4 (by decide +kernel)
def n42T := 0xaadfcc00aadfcc
def n42R : List Nat := [0,1,2,3,4]
def n42E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,0,8),(4,1,17)]
theorem n42B : Bp n42T n42R n42E := by decide +kernel
def n42z0 : List SliceD := [(0x33333333,6,[0,2,4,3],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf000f,3,[0,1,4],false)]
def n42Z : List SliceD := n42z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : GoodSlices n42R n42T n42Z :=
  (show GoodSlices n42R n42T n42z0 from zCons (mkMap (m := 0x68402) n40B n40L (by decide +kernel)) (zCons (mkMap (m := 0x86042) n41B n41L (by decide +kernel)) (zCons (mkMap (m := 0x60042) n3B n3L (by decide +kernel)) (zNil))))
def n42C := (BC (C 14 16777216 21 [0x10006a100069100045100067100043100042100041100040100062100061100022000000400000800000]))
def n42X := cutIndex n42Z n42C
def n42t : Tabs := (n42C.flatten.map (mkCut true n42Z),[],[],[2,3,6,7,8,9,10,11,12,14,15,17,19,21,23],[0,1,4,5,13,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 14 15 17 n42X := mkDagCfgOf n42B n42tp (cutIndex_flat _ _) (by decide +kernel)
def n42h : Code := (J (J (V 1) (J (J (J (V 11) (V 12)) (J (V 13) (V 14))) (J (J (J (V 3) (V 4)) (J (V 5) (V 6))) (J (J (V 7) (V 8)) (J (V 9) (V 10)))))) (J (V 2) (V 0)))
def n42d6 := F Wd 125 ((U 128 73 [0x74bd3a2b2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 7 := by
  have f6 := S n42cfg (nx := B []) (nl := 0) (Z n42T 5) rfl rfl
  have q6 : L n42T 6 n42d6 := (f6 n42d6 (Y n42h 14 16 [0x2ae58623fbf3555d73137ae3b6d69bc60355]) (by decide +kernel))
  exact lowSearch n42B q6 (by decide +kernel)
def n43T := 0x3f3400043f34fffc
def n43R : List Nat := [0,1,2,3,4,5]
def n43E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,0,4),(3,0,8),(4,3,19),(5,3,35)]
theorem n43B : Bp n43T n43R n43E := by decide +kernel
def n43z0 : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[3,4,5,2,1],false),(0xcccccccccccccccc,6,[2,5,0,4,3],true),(0xf0f0f0f0f0f0f0f,7,[4,3,1,0,5],false),(0x50005000500050,3,[1,5,4],true),(0x5500550055005500,4,[1,2,5,4],true),(0xffff0000,5,[3,0,2,1],false),(0xffffffff,7,[3,0,2,1,4],false),(0x8888888888888888,4,[2,5,4,3],true)]
def n43z1 : List SliceD := [(0x505050505050505,4,[4,1,3,5],false),(0xa0a0a0a0a0a0a0a,4,[3,4,1,5],false),(0xa000a000a000a0,3,[1,5,4],true),(0x55005500550055,6,[4,5,1,2],false),(0xaa00aa00aa00aa,5,[2,4,5,1],false),(0xaa00aa00aa00aa00,4,[1,2,5,4],true),(0x555500005555,4,[1,2,3,5],false),(0x55550000,4,[3,1,2],false)]
def n43z2 : List SliceD := [(0xaaaa0000,3,[3,2,1],false),(0x55555555,5,[3,1,2,4],false),(0xaaaaaaaa,5,[3,2,1,4],false),(0x5555555500000000,6,[4,3,1,2],false),(0xaaaaaaaa00000000,4,[4,3,2,1],false),(0xc0c0c0c0c0c0c0c,5,[0,5,3,4],true),(0x4400440044004400,3,[2,5,4],true),(0xcccccccc33333333,7,[4,3,0,2,1],false)]
def n43z3 : List SliceD := [(0xcccccccc00000000,4,[2,0,3,4],true),(0x5000500050005000,3,[1,5,4],true),(0xf0f00f0ff0f00f0f,7,[3,0,5,2,1],false),(0xf0f00000f0f,4,[1,3,0,5],false),(0xf0f0f0f00f0f0f0f,7,[4,3,0,1,2],false),(0xf0f0f0f00000000,4,[4,3,1,0],false),(0xff000000ff,4,[1,2,0,5],false),(0xff0000,4,[2,0,1],false)]
def n43z4 : List SliceD := [(0xff00ff,5,[2,0,1,4],false),(0xff00ff00000000,5,[4,2,0,1],false),(0xffff000000000000,5,[3,0,2,1],false)]
def n43Z : List SliceD := ((n43z0 ++ n43z1) ++ (n43z2 ++ (n43z3 ++ n43z4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok : GoodSlices n43R n43T n43Z :=
  (zAppend (zAppend (show GoodSlices n43R n43T n43z0 from zCons (mkMap (m := 0x6428a1) n15B n15L (by decide +kernel)) (zCons (mkMap (m := 0x48a216) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0xa24068) n21B n21L (by decide +kernel)) (zCons (mkMap (m := 0x460120) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x681420) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x12684) n25B n25L (by decide +kernel)) (zCons (mkMap (m := 0xa2684) n26B n26L (by decide +kernel)) (zCons (mkMap (m := 0x468211) n10B n10L (by decide +kernel)) (zNil))))))))) (show GoodSlices n43R n43T n43z1 from zCons (mkMap (m := 0x826040) n10B n10L (by decide +kernel)) (zCons (mkMap (m := 0x842061) n14B n14L (by decide +kernel)) (zCons (mkMap (m := 0x460121) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x420860) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x640281) n11B n11L (by decide +kernel)) (zCons (mkMap (m := 0x681421) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x806420) n6B n6L (by decide +kernel)) (zCons (mkMap (m := 0x12640) n7B n7L (by decide +kernel)) (zNil)))))))))) (zAppend (show GoodSlices n43R n43T n43z2 from zCons (mkMap (m := 0x12461) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x82640) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x82461) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x124860) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x124681) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x486012) n16B n16L (by decide +kernel)) (zCons (mkMap (m := 0x461210) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0xa248a6) n35B n35L (by decide +kernel)) (zNil))))))))) (zAppend (show GoodSlices n43R n43T n43z3 from zCons (mkMap (m := 0x186214) n17B n17L (by decide +kernel)) (zCons (mkMap (m := 0x461120) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6828a4) n39B n39L (by decide +kernel)) (zCons (mkMap (m := 0x804026) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0xa24a86) n42B n42L (by decide +kernel)) (zCons (mkMap (m := 0x124068) n20B n20L (by decide +kernel)) (zCons (mkMap (m := 0x800426) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x10264) n22B n22L (by decide +kernel)) (zNil))))))))) (show GoodSlices n43R n43T n43z4 from zCons (mkMap (m := 0x80264) n23B n23L (by decide +kernel)) (zCons (mkMap (m := 0x120486) n24B n24L (by decide +kernel)) (zCons (mkMap (m := 0x112684) n25B n25L (by decide +kernel)) (zNil)))))))
def n43C := (IC 64 (IC 32 (IC 16 (BC (C 16 268435456 18 [0x74000006c00000540000050000006000000400000078000000c000008000000480000004000004400000380000020000001c000001000000])) (BC (C 16 268435456 18 [0x550006655000653c00000640000018000004c000007c00000700000068000000800000190008c4500064140000000000002c000008400000]))) (IC 16 (BC (C 16 268435456 18 [0x4900021280000045000413d000414d000654e0806539000455500041580000045000662e0402305000662d0004021000632d000238208144])) (BC (C 16 268435456 18 [0x4900068890006701000843400000310004731000457d000478100047850006b550004230000004d000692400000150006481000444500042])))) (IC 32 (IC 16 (BC (C 16 268435456 18 [0x9000677d000211500046810002185000451d000634d000680100045710006b490002285000683d000420500083020614502045610100061])) (BC (C 16 268435456 18 [0x15000234e0656811000200a065830a081652e021602d0006081000682d00021090006581000231608e46090008309000810a067830a08167]))) (IC 16 (BC (C 16 268435456 18 [0xa08147150004109000478500062810006a190006b1a06b414e06a651a0416b69000611a08c6b19000691a0b0691a0698c4d0006a4e0656a])) (IC 16 (BC (C 16 268435456 18 [0x2d000682e08c210a08365310006285000200a0678185000477d000235c0000015000421a08c411a0418c8900041190004188000000a04783])) (BC (C 7 268435456 18 [0x90002185000230a0812309000230a0aa2371000852d0006b]))))))
def n43X := cutIndex n43Z n43C
def n43t : Tabs := (n43C.flatten.map (mkCut true n43Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,18,20,21,24,25,26,27,28,29,34,50,52,53,56,57,58,59,60,61],[0,1,16,17,19,22,23,30,31,32,33,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,51,54,55,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp : TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg : Cf n43R n43T n43E n43t 135 33 31 n43X := mkDagCfgOf n43B n43tp (cutIndex_flat _ _) (by decide +kernel)
def n43w : Code := (J (J (J (V 69) (V 122)) (J (J (J (V 65) (V 50)) (V 126)) (J (J (J (J (J (J (V 1) (V 4)) (J (V 15) (V 16))) (V 56)) (J (J (J (V 18) (V 57)) (V 9)) (V 92))) (V 128)) (J (J (J (J (V 110) (J (V 61) (V 8))) (V 130)) (J (V 88) (J (J (V 21) (V 106)) (J (V 131) (J (V 70) (V 10)))))) (V 124))))) (J (J (J (J (J (V 129) (V 141)) (V 127)) (J (J (J (V 20) (V 107)) (J (J (V 114) (V 12)) (J (V 22) (V 80)))) (V 125))) (V 116)) (J (J (V 109) (J (J (J (J (J (V 32) (V 63)) (J (V 120) (J (V 14) (V 17)))) (J (J (J (V 79) (V 83)) (J (V 86) (V 102))) (V 100))) (J (V 115) (V 38))) (J (J (J (J (V 3) (V 31)) (J (V 43) (V 59))) (J (J (V 62) (V 64)) (J (V 66) (J (V 112) (V 0))))) (J (V 101) (J (V 81) (J (V 2) (V 98))))))) (J (V 94) (V 78)))))
def n43h : Code := (J (J (J (J (J (V 7) (V 46)) (V 9)) (V 135)) (J (J (J (J (J (J (J (V 42) (V 27)) (J (V 54) (V 114))) (J (J (J (V 58) (V 61)) (J (V 86) (V 95))) (J (J (V 97) (J (V 50) (V 66))) (J (J (V 100) (V 109)) (J (V 111) (V 112)))))) (J (J (J (J (J (J (V 69) (V 84)) (J (V 89) (V 90))) (J (J (V 93) (V 116)) (J (V 119) (V 127)))) (J (J (J (V 131) (V 132)) (J (V 133) (J (V 24) (V 62)))) (J (J (J (V 71) (V 80)) (J (V 94) (V 98))) (J (J (V 99) (V 104)) (J (V 105) (V 117)))))) (V 75)) (V 25))) (J (J (J (J (V 63) (V 65)) (V 33)) (J (J (J (J (J (J (V 121) (V 122)) (J (V 124) (V 125))) (J (J (V 126) (V 128)) (J (V 129) (V 134)))) (V 52)) (V 48)) (V 15))) (V 11))) (J (J (V 31) (V 12)) (V 4))) (J (J (J (J (V 53) (J (V 22) (J (J (V 102) (V 23)) (V 82)))) (V 19)) (J (V 41) (J (V 28) (J (J (V 83) (J (V 81) (V 113))) (V 55))))) (V 14)))) (J (J (J (J (J (V 6) (J (V 29) (V 30))) (V 39)) (J (J (V 5) (J (J (J (J (J (V 67) (V 70)) (J (V 74) (V 77))) (J (J (V 78) (V 92)) (V 37))) (J (V 72) (J (V 38) (V 88)))) (V 36))) (V 1))) (J (V 8) (V 3))) (J (J (J (J (J (V 45) (J (J (J (V 107) (V 118)) (J (J (V 115) (V 85)) (V 21))) (V 56))) (V 16)) (V 13)) (J (J (V 17) (J (J (V 43) (J (V 76) (J (V 34) (V 35)))) (J (V 44) (J (J (V 96) (J (V 120) (J (V 32) (V 68)))) (J (J (J (V 101) (V 108)) (J (V 123) (V 130))) (V 20)))))) (V 10))) (J (J (J (J (V 110) (J (V 26) (J (J (V 57) (V 59)) (V 64)))) (J (J (J (J (V 79) (J (V 40) (V 49))) (J (J (V 73) (V 91)) (J (V 103) (V 106)))) (V 47)) (J (V 51) (J (V 18) (V 87))))) (J (V 60) (V 2))) (V 0)))))
def n43d3 := F Wd 125 ((U 128 73 [0x72db1527de9ca2a3]).take 9)
def n43x3 := (B n43d3)
def n43d4 := F Wd 125 (Y n43w 141 256 [0x1315ea75b1399636269b32c6c486f2eb9ee2f9ba627d20554c49a8dec52aa71b5d2b3b1bb1469d6e34e17137ba426b2fc553462134d462121b7de7c1d6293f006,0x12939312992ff54a4d36119943bdb7994e171b34a4c1b439f538daf32f488de6949869cd29])
def n43x4 := (B n43d4)
def n43d5_0 := F Wd 125 (Y n43w 141 256 [0x189f8a517f16ba9aafe3eea7cdf63f028d3167f109a6a7f154e3a8e73f8a506a3f028d302436fbcca1d6f2b3f150c469578fc6baf18b43148481b2acfc3efdb,0x88bf8123aabf8935537b1177bf146988d2aaff1b5d5566234c6b69aaaced4dd88bb7f1464e304dc56a65b909a7f14b0d4fe0486aafe18bab97e22ebbc51aff9b,0x69b3efdbf8c7665311aa5f11ba94c424379aeb9ee34ed5f374c6bb60d0e3b53cbb50e06e96f6aeb30f8a76f9be2acc13760e5b82fd3e0554fc56ea9f885d53f,0x194c46a97c46ea53109])
def n43d5_1 := F Wd 125 (Y n43w 141 256 [0x6bd4c6b69cfaab38fa9bb152ab38ca6ec5529d6ea5385d78e488ca6db8fa996e5529da57946c4e6536dc84e1cfabf862f3eb97e2a5cbf157abfe6ea73eafe3ee,0xe6e9a94fa40b3ea7e2b7994c49b32ab38ca6ec46cfa9bd8a94dec55ea6234b3e3936f4907dfb7f1529fb6ea538fabfc6d7994fdb64b0e7d5598a94c56ea5310b,0x7d5d73dd4a727a6a94da57186d2b7c36f50e38caadb218caeddbcace4c7c725dc7d4f2e3ea1d6a5276f2b936f5d2dfc665567edbccaeb9eea57])
def n43d5 := (n43d5_0 ++ n43d5_1)
def n43x5 := (I 64 (B n43d5_0) (B n43d5_1))
def n43d6_0 := F Wd 125 (Y n43w 141 256 [0x1af9bc45fc0a35fc09a6aafe2a71d54e757f1283553f01b7de65567e2bc7e230fc0a5529f8d750c49a6a53121206ccaacfc54393e254ebbc44fc4a2fe35befdb,0xf8126ea9834dfc46bb9fc0b5d53128d7f1ada6bc0a51be359baabb7f11a60d37167f1484d3f8109aabf8961aabf8435575de234fc59fc17f02946bf8d75354c1,0xd5660dcb7b576f9ad5d4bb5792ed5fa7c53b705d7781557f08eaafe33755fc1d434cf0b82eb50835defc46dce0be6fb1ce37f028d39d5fc16e35fc469553f117,0x6ab3b53776])
def n43d6_1 := F Wd 125 (Y n43w 141 256 [0x17cdf194fc0aa57f11aa530d352988cafe2134d997f6fe2bd5fc4657f154e3b329832bf8902c39f5307d5fc46530657f14a0d994e4f8a94fc0aa530d35298121b,0x1e2f3eafe232bf8a586cfabf8a95fc090d995fc3179972edeaebbc54aebbc552bfe6ebd4c1f7edfc4653f14abd5fc4657f16ba9ccafe3eecca726d2b4c3e2a5,0xe65567194ddc65752c57a988ca60b72a94c26ea53b7abf8d6d39f5f1acdd99559c653771f576fe2a576fe2af53b4a726dea6e2329da537146532dc84e657f19b,0xf9dcf70d7f02a95fe36bcd7f12228735fc0b590c3994c195fc4a37994c485e1])
def n43d6_2 := F Wd 125 (Y n43w 141 256 [0x13936f4ef1c907dfb7b7abbdf8a94fe329f86dd4aef7f17f7b80abd4c1f57f05ba94ed29bdbd5fc46a95fc1bc32cca727c26f3ea7694e4dbd4c1964832fedfc6b,0x3e332baef0890e6576f9bea5567694ddda5cb7b4afd3e05994fc56f329f885e653f152bf8123b3e9d1175fc66f32bf89366576fe2366537b8ca625c6536c86de,0x6575cf7529c657cdd352bae12ebd55da576ed2871c65567263ea7694e4bb8c45db4a7971943adeaaced2ab936974bb7ae5bc7d5dbe68caeb30c7d5e4b])
def n43d6 := (n43d6_0 ++ (n43d6_1 ++ n43d6_2))
def n43x6 := (I 64 (B n43d6_0) (I 64 (B n43d6_1) (B n43d6_2)))
def n43d7_0 := F Wd 125 (Y n43w 141 256 [0x19d6dce0d7cde235dcfe052aafe13755fc6baafe240baafe24d357c48dd55fc484d57f026aafe255355fc533ef329f8901b32baef1529f8954afe35d3f893efdb,0xcaa57f1aea57f902ea732bf8905c3994ed2be6f152bf8154afe01752bf869a95fc09a6ccafe2a71d994fc481a1cca60cafe2506cca7e0379aeded5d778aa60d3,0x65f02954be359bb32bb7f1529da537b7abf88cafe2909ccafe0426ccaebbc54a7e2552bf8d7c5e657f12c36657f086ccaebbc54a60face97f6fe232bfda57f02,0x1f57f1205e657f12178732bb7f1529da537b7abf8954afe13752bf8d6d39f5f11])
def n43d7_1 := F Wd 125 (Y n43w 141 256 [0x84386a5b73da57cdf194c1f3b9ee1774b3a537f02a94c195fc16ea57f11a5994fc54afe049bcca76f4e88b9d1de1a0ca6fe2a57f02d79afe052218732bb7f00b,0x195fc1d439f4e8f30ce88ba7694e4dbd4c19674a7241f5b7032b4c20cacf0832b1c20cbfb0656185edeaf9ad2badc3695d6a1b4aef7695c4bf152bf84486a57f,0xcaace329bb8caacedeaeed2e5bc6576f9a3e9d1175d7465752e32bc97195fa7c66576f695d77816657f08eccafe3379])
def n43d7 := (n43d7_0 ++ n43d7_1)
def n43x7 := (I 64 (B n43d7_0) (B n43d7_1))
def n43d8 := F Wd 125 (Y n43w 141 256 [0x1a0ca60cb6e7b4af9bc54afe052ccafe137995fc6bccafe240bccafe24d3997c48dd995fc484e657f026ccafe25c5e657f12a9ccafe29b35fc49f7995fc4bdb,0x6576f195d778cca76f4e88b9d1de19d1da1])
def n43x8 := (B n43d8)
def n43d9 := F Wd 125 ((U 128 73 [0x3d74bd3a2b2]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L : Lo n43R n43T 10 := by
  have f3 := S n43cfg (nx := B []) (nl := 0) (Z n43T 2) rfl rfl
  have q3 : L n43T 3 n43d3 := (f3 n43d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n43d3.length := by decide +kernel
  have f4 := S n43cfg (nx := n43x3) q3 e3 rfl
  have q4 : L n43T 4 n43d4 := (f4 n43d4 (U 256 64 [0x788887]) (by decide +kernel))
  have e4 : 29 = n43d4.length := by decide +kernel
  have f5 := S n43cfg (nx := n43x4) q4 e4 rfl
  have q5 : L n43T 5 n43d5 := (A (f5 n43d5_0 (U 256 64 [0x8b94958e212c8d3b3b930329920992962991915b911e908e218f218f89901f1f0e8c8a8f8b96928b03958a948a3b8a8b928994898d3b8808a087782a2e880d78,0x2e98299c8a981d9f97299c8997039622222c943b934b2d039521203b3b2590258f]) (by decide +kernel)) (f5 n43d5_1 (U 256 64 [0x5a0a3a0aa24ba21d789695942d4b9c009957935e5d5d024a0802087c2e0992299da0919d2e2e08089da09b7d9f1f9d9a995757908f8e998d60970d980a8b2e03,0x32a2d4b2f4187a39ba17e2b4b4b9a9e2a292929883a2a2929a32c5a]) (by decide +kernel)))
  have e5 : 118 = n43d5.length := by decide +kernel
  have f6 := S n43cfg (nx := n43x5) q5 e5 rfl
  have q6 : L n43T 6 n43d6 := (A (f6 n43d6_0 (Y n43h 135 256 [0x21d60a1e264445d091582ce1e2ebf69ecea1d494eca2b6d4ecadef7b6adabdefbaad8862194535c3c28a28a0e1c3870e1fbb483945692b663eca6a77bde9dd5b,0x1be8bb03b080dac18307191575fcc675ed910e1c3875225228992441c3b5c646b9228a8d61c1f7070e1c3870f110a1ac62a423633c37e4578aac15562e2acb07,0x83074fb060efa2ec0ebe038c18307a16cb4b1f6f644ac889392d375a9d8ddb295d377eb949272c7d92939313ec8cf855929c1c84deacb543a935c7c8e8bb5383,0x1deaad762533d37bdd58f2f28956ab55cdc9a9b979d7f2667c2eac94e0e266444465337234c84ab911253298ea63a9d331329096cc49c9bb596886b95929176,0x1a59493725c5514e28aa091d29a1452cb023b8a2b0b2764e53c88aa19292964477514a19ddd27292774842bb4f714570f5f0f5f7652577353bb94f695bbf5cfc,0xe92b4ef612b38122b7425a72c83ac1d65aa253c596580b5545960fc6583d3ca99a70f7087ddc515d111d111dd49454292aa552c3c3a7c3c3c3c3c3f6c3c3c3,0xd3f6eeaa6eea62cb627a914514503bc80caa707841830651594e92b4b53bb94e95a7772a78561e194514553ddca728183c34f4f4f4f4f87bb994f753791454c4,0xf564ab91bdbf9a60ad3050871a74c41456594fcd3dda7b4f4b4b69a74f76594748c2a8a715dcb2c1fa3e5acee28aea22ef914484d3330aa19a12959692824703,0x1c3af886ba61e1ef0ec7b79bbedad68a28a2a6a14514d5b572f2e26eb7bc20820945218222a088a9228a2a4a4b60eee1d6b5ddbdd8ded3bb9776f7637b4eee5bd,0x4a2b745158410416adab55aaf70a556abbe8ab5db750d94b1eb62ed7b28b5ad6ee52128b4812ca622925b4dc47531d4cf409776ecdc2824577356d5efb825c12,0x69f15a4a792a594a630000006aed50d57bdef763dccc3ba863d9cdd4e4c3f6c3def0f0f71b92b68d5b572525bb24dd6514dd7ba515b04a2b0eb5a9d9730a2b7b,0x69e9c183a894a64a9e4956ab8796b29ec6534a5312a7a7a7a7a7a7a707b4fa888892a792a7]) (by decide +kernel)) (A (f6 n43d6_1 (Y n43h 135 256 [0xf07e59126bddd5b2327c903c84d808195acb6ff33ee47cc080caf067adbf5459655965b7dd56c28b2cb2adb3165968e875c7022aacb2aefbaae948aaa865555,0x3f2d3ae4acc480e3c59eb6fd531a4165956596df755b1a2cb2c1659694875c7122aacb2c6fbaac1432aaac9cc49be1cdd4870e6f2a0116c94864cedd57fcfbc2,0x7f2276eac79df926e76459a9911b2f9ce72baeabe72f0b83e5cb224d7bc39b3323922e54e09bdaa6264c84bcc79bfffffeb7f5f01038d65b7f87dcdd8ffff6d1,0x7a7bce73a199b3126a4a099f3b962aab055dd557c124f56cfc55aae8a6454545555b442163c9e8aba25f9d99717d63ffeabf3932a36f8e4cff8b6dffefffe10,0x2b10b0aa5aac575a55e7a49a936c9ca899a3309d7dd873e1d6759d7af30e1c37225968e3bb0e1d18c9cebeee582cb2c75eb4ca28a51ceee889ddddd9d3b026ac,0x1dd569ad4f362420aab2d0833c210de938421b10645bb32c3c3f6f6c38408bbaf0fb7b7b7b7b534d78aaaaab1d58aba7162aa89d554b55558ad2cd68ab1d48ab0,0x555555565976a2ab3aaaaaf3c588585960b1110b0b1cd23777dd57777dd777f9e87583acb070eb2db73622cc520eb2cb46b71c59687112cb2cab2cb05965b7,0x1d3a74eea66ec8437a421082afc3bb7623bb637b4eeee9ab3a60cdd43faf9b3167c6ff311fffebfeeb7fc62a26dc]) (by decide +kernel)) (f6 n43d6_2 (Y n43h 135 256 [0xb66d18d39a438e6eec8ef001032b596dfd67fc4a7a78a9c50af0ec4c3eded87095c4b617bcc3870b5f14a72b8419d78ef867b55e3225e53866ea5f31e09bab31,0x1c521e64deb6bed8d7bd7b91af426f5aefbf1ad7fab9c93b277465d946ef65b96ec6f65b96e7c8e6b8976d55538e45c319659556de8a5c44b2d8539e6f49c213,0xadbc2f72d35582c6fed3d701707e017472cb68ce0100805e93bbbb8a0097af777b97af777637b866ee37be00bce4f5ef74f5eeeec6f704dee59156fe40e1c387,0x1ff0cb0587fd74d7b422083870e44c387092724f8f3ba6e1aaaad849f7dfa24776cdb7df78efffbeffadf75df9a423eb272c596ff8f24ff5802c7fd7f5fc38755,0x1b49d5ea4047116732661fb43eca754eb9aa256dbad8ce99b5113c513ffe9c58ac7fcb58ac7fec215ecc4145045716b8ffe9458ac7fc32c563ff5f0ae08284211,0x1dd487ee2774f0dfebedbff3f9c3c3f6f6f6f6deeaa842f19ede537db2a7b55e7b79297faaaafc562083294a5973c64a5870e1aaadc3870db4b59d5eaca72b567,0x63cfe7f3c4bcf12f3eb4a4fe7011afc442117ef7bf87fffc3db7fc6ea794fdefffffe082f806f5fff8fc211b99e33d57fffd57fe3eab1f09bef9b0520295177c,0x1db949fcfe7f3d15144ba66bca4f790affffffd67faa272fd4bf5f8fc563773de7d3c6cfff54106f5f5f8fc563e929cadad508959c00c5e7238daf761218e3888,0x1a2f07ed7ff71775dd775dd7ff78d1441c5ae3d523ff1dc32af44def64a5fea8a57f4bbc7ae6fbeebbc77b55fdfb9674f4f12897d42b8944a25193d235b595d27,0x6fe7e4ff5453ffadd67d9114a295d75e6ab7d01d115d103f]) (by decide +kernel))))
  have e6 : 186 = n43d6.length := by decide +kernel
  have f7 := S n43cfg (nx := n43x6) q6 e6 rfl
  have q7 : L n43T 7 n43d7 := (A (f7 n43d7_0 (Y n43h 135 512 [0x1de77bce210ca444c4218878b4887a4ad256d0b538b6d4ed0b52899b6a50f36d4ed0b5221ec43dcdb9b734db9b4ef7bdec43dcdb9b736f439a6def7bdc7b9b7b,0x791103870e1c3a2a070f8a43e8c7a736b45c9ce7307a5a40e318e4ff0f3dc3ac76287dfbbd75fd0f37bdee73de73b267bdecc7dcc9deeaab79cc175e0cf086c9,0x8917fb5a463589123a3583d2d207ffdd3dc3a96a1f78b48ac0f19c43872fc3afc75c3fa266f7bd929dce7bc53d9cf6e7baaade72abaebbe73bcf7dacf62ef7e,0xc6ee85a16820099808d43a1684979b00042ec968988bb6eee835ad6b57f35abc9add6b63d6a35a8d6b5ad6b5add6b43874840e1fbff91b03aa87c5218747c464,0x3bbad6c96b41d697535bad6a1d6b5ad6bb5aed6b5add6b409d9189392137201a63e17c2002493d13524b77bd069e49c5bce88d076959bd6c94600000006c1bd8,0x2a385714a29c5769d3c968a58514515bbdec24e151a74f7683b2b7ad2b0f272b93f272b93ecaded43c53bbddb2550f8ed25da8714e2950cda87245543e28aedd,0x3bbbb371b66eeeeec521c86a79dc515dd5290fba4aa476853ca690a6a50a64aa40e80471d8000020008054a00088c00ea9038152054aa552a954a2a40828a524,0xed8101deb5a5483bc3de1ec1d83b041d83a77bdef7ddba77623bb637b4ee87bb1b1bdbdbbdd6ee83bbbb940e6cdbdbbdca991d36ec6f2a26eec6c6f6ac26e9dd,0x1d256eeeeb5b25add6b58335a0eb4875ad6b5ad6b5ad6b5add6b4c7def0d5137b294d30ca56c564c3d2879bdaaa2ae61a6a69c3d25692b7bdef0c1db0e03b041,0x757d025bca19abd812d554096e9574ddddd8fafa98efaf43ed0febd3f5c4e687a1efd7f5eee27585bab09616c9627295f24b13ea1585a55d3713c969c4fa4a,0xe9cb2385bd3b385a762377bb7bb66d9b74c4776ec6c6f6f6ef7777763795737777766622d994f239691673a13913716d34c728a14b59a7a3637b7b669a684bc,0xee9d202bb4f00a8d2b691a62234c034940e9deef5a740028ad3a72c81b06c00d9b7a76b89ba614134c145692bb4ad6769eeed3da53118501d3bddeb4e94569,0x7b040ca060c18307bbdef003f7744440201d1d896734a4e6958c027614051c3b6f525a0b126f40998006c580a7072476564928c00d836006006006cdbd3b5cc,0x7b6083c0ec1df070fca99ddc76e0001c8881c3ad271494852ca72921451dbb8187ea749406c694e0f8ec0ced4fcad94e0e9d5f01f1b041f040f040cedc0f0476,0x2c294a6306f7bdec11b00201b06c1b06fb7bee077b07b69f8083b55f7771d957c763b76b5ae44cded7b39569e852ac1077b5dc078a2b9520ed57b55ef7bdec1,0x12d625710716b8b2647fe3bb1e2a84fb83f07ed7ed7fc72fe7f0272f792c8fc4bf8dee222235ad46f71240ec1d82080316022316f6be90083bdc903000452952c,0x31fff5d7f07fa5fde1fffe3d17e3ffc7fff2ffd2719b17e2cb8beabffebaffbfabf7f7ffebf1ff07fff5fe9280dacadac1f95f83f6bf6545dd776445dd427dcb,0x14ac6946df168cfcffc5b6feaf69cfdfffb6f87c3dcb3ffdb171fd7ff777ffacb7f2f7ffaebfe081ff95e97ff7ffe2ef8fc7ffffd2919d167eb1664f8ffaadc25,0x3bc7739d4147775be1b77f7777dde21ad2175add8e3dddf78ffd5d6bcd8ec6eac377f7d2d0c2556ac55413526f15df4b1aeae85b1ff0abbeeaaab050cabeba5f,0x1dd778e721957d74beab3e8ab054bcfaf7761b13776310d48d99ad6ec71eeee8237db53f777d5df42d8dd93c91cddfdfdd88ec77621051d6b7638f77763ff77d5,0xfb6e2eebbb5a2eea13ee002c638838b5c5b123ff1ddab15427de1f0f87c3c3797fc707fc36e5fcfe04e1b7f92487c0bf4c4949635d6e84bb1ff0aaab16ccdf7,0xfaebc7ff6bd4bc1e2fb5f39675e0bc17ce97f5c1cfc444622338888889c444467319c6311ddeffff5d7fd6ffe3abff7fff7fef8fffffa66038cae307f1f83f6b,0x1f3b82023888f5fff6d39a9c9d4c44437e444444444e223ab71c888c504b2e452440200d19d5a6e41208c1edd9d5ecdbe0f90b5351bd26bc5bb17ce578cd7f72c,0x1f5d7f07fa5fde1fc9ffffffdffe3d17fd7ff8fffe5ff8011b86471c4465943c27851c71c7e77246f4f3c75551c626b826e6de2dcb2e66c8bce88d54d4d29521d,0x2083fbebc36fe197d5b93d3d1c93fdb2fff371c5f395d75dc5179b66db5ea5f97daf9cee0e7f2dc9bfcf75d7a0455f755d3b1c31b4fdb45bf3f3ff18dc26d1ff,0x15047545f8ba667d5563ffebafebf57efafffefebf1f9ff07fff5fe9f8aba2744a255fafafafaaeebbaeebb865f09ff78d145571253173c5ff5dd5775f5f5f5f,0x3bafdb929ce57eeefff596fe8f7ffaebfe081ff95e97ff7cdffffffbffe2eff8fc7ffffcc731f6baeb98ebffaf1ff076bae8f52ebc175d7675e0bc7395f2baf9,0x16a4794eeeee9b2e4f89dfa6e9ce6a19f5eeef76eec7ab9f76b5ba8fa5bbbabffbbef6f8a777abed9eefeff772ebafffcbffaeeb80ed75d1ea5d7e5d75f7ce77,0x2b10055cc42aa82162aabc9cac385e31df30e130bbbb2cb8c2308c279cc3870e1c3554616ef7b0cd98632cbbb553561a90ee15141ebeeeee77476ceeeeedfbb7,0x157848ce339c6717749ce2aaec9182c160b05563c57ac559c161359acd6735998cb355502ce7359aacd5471df22b158ac55562ed8b9caac62aaaad58aaf48aab0,0x184c34f0e187031e063c261a01a7098298068403420a58f38aaaaaaf48aa89de520ab9caeeaa961770a0faf96ab1ff19cb3aa923273ade30eb64ea75ab275464,0x2a79d4f77777029ee054bba3d2eeeedfbb790fbba73ede1bf44474474429a61fb3da7b61c19e187067833e1fb029c305330533678419f0e1ed00d031e109c270,0xc2104938649cc219843200034bb4bbbbba3d2d28fa4390fbb0e1e8e3d2d28e3e90e43eef3f75f1842e7b410b0e1f3f75c7a5a51d11dc68e38e388e388e388e38,0x5ef35a4536eec6c6f6c3a6e5bbbbbbbbbeeeaaf98ababbafc8bb0dd6b751f2dddf75ffd5d9e73bf9cfaa23de6e108420f8908420abba0ee1523d50833c20baf0,0x98c1d6318a1ad39ac5aaca05a210c65a6632cb2cb2d110b10da1b42d10b774366d0ab0d690b3f642ad05888802c44442d0085a1f226ddeddee7dc8ed9a6dd8de,0xc42ac43f642c141b8aa3aa22217fe23fe1623f339854c0eb3ee07594a1a87591b03a98cb0728650c3ac1c3ad3557d482d059659659591167f4559f120b41f316,0xe5b1bbdddb96ec65d965bb1bd96b1165bbb1b1bdbdb96a1ddd54eeec4774447bfe7ac42ac1775551bc46effde088ff86cce63f39f88dd85]) (by decide +kernel)) (f7 n43d7_1 (Y n43h 135 512 [0x167dee3190a51273dd8e639eedddd311ddbb1b1bdbdbbdd8de814dddddd0f7ebdd8f6688cea27cc46339ce731944f906f398eace6325e73e0fe731ff967cae739,0x305e0bc175e135e019782ebc32be6305d78422b83f99a4f5f2bf1fd79acf5d75d7fd55024ab9068129cfa444e77bcb76133241dc0a548f54166f3982ebc19e10,0x1a90a142bd4bef7b5e0baebafb5e0baece63af95f315f2be57f9b4f5d78ffc2aab7bdc36bc178421086e10866199c330cc20aaaaac9098bd4bed7daf088bc17,0x5784d79c179971041dfb5557b18fbdfb23d55617bcdef0bda7b6185c84cf6caaab2cb7941a64de997b65872c28f55552a6add5babd95354c208556154d52d8a9,0x1ddce57ff77d5dc9dce77abd993b9fcfab65395c2e15d3ae56bd3ae8e8bc2a419e0cef8906784d9c34e119c69e338ce2baf18ce109b3c578af15e2bafc75e7517,0x55f01b595b583f2bf07ed7f0c8bbaeef98bbacf72e6b19c41c6719c7fe3bcd567b83f07ed7ed7fe5fcee7fef3f9eff32e2ae9f5eeece79ddcf564cc9d6b751f2,0x315fd632232718ffc5577555bddef731f9fc6330bbffc6319c639d47c18e7d6121d27388487c9eeb66cabbaaadeef3bc7fc65577dd6bc8fc9ce0927084f3f9f,0x1ddf7b7deec6f13b9fcface4db0cb84b7e4ddb011c027feafff446c84d89298b29128fa938ce3ff176458ac63a5a40f83c7a31dc0b159ef1ff8c6338c572e3fc7,0x77bb777288ee81c9b7763637b7b77b36ec6f41a6eeeee87bb6eef76eee511dda9b7763637b7b66dddb7637a0b37777743faf777bb3bb988eed6f763ab77398ff,0x1d91777773a613dc4f776724f6fbb664ae124f72d251177723e72cb47777459926ee9d3eec103ee2bd2eeee80cffedcc6e5ba7bac1f9932553ba735fd7fd0e6,0xc4623fdb4775551988dcffc6f0bbffc44659231cfe7fbbbbb9b36eedd557677ed8ffecef6ebc871774e79fcfada753111104c4c989c46724c444e092622735ac,0x62f16aab7bb5d042ffaeebf1e9ebff38a456cb98c8140aab3550573f9d2faeb408abc166996aab7bbcef1ff0bbdaaac762aaaf76773359aae7f3eab3d8ab0588,0x72ecb2ca5297c54e556d4872dc3872cbb96aabb3bf6c7ff6ef76ee573cbcab9fcff7415710e45bbb1badeec756ee731ffbbdddbbf6f9ce779dd8cfe7f789d5bc,0x3badeec756efffffc7eeefdbf762dc833b9d6f83b9fd8de83cd88fabe3e3f7f7fe3ff78fcffc7ffffffaebfe5a72aaacb7796e4ea99465961c3961cb2cbb2cb2,0xfe7fe3e3fffdb53ffffd75fd733a9dddd6f763ab77ffffe3f7b777edfbb39cef3b9fcfec6f13b11f57c7c7efeffc7fef1f9ff8cffebfc1ffffff5d7fdd8c49eb,0xef4226c667f823dfffaff44446cca7aedb93799032aaacb7796e59651e1cb2e8f0e596519659651965872c953955b521cb638f0e1cb288fabe3e3f7f7fe3ff78,0x7266cca232370cc31bbe71a38ea43e7d54cce55b195c6d73891f9e3f3f1a133cfbb1a8bd7badeec756efffeeffec4f7f77b77edfbb16e59f33bff9d6f83b9fd8,0x107dc57a5ddfe1f8c65bb968e02ddbf4d6dd153b9a123cf09dfeca9398b97dfc7e5ffba152190008eaaa3d9b78b71a9b1991e96947d187eee8e388888e23e8e,0x185c8961c256d7fa5e0c387f0fffffdeff9eaa1fd63ff158fffffffaebffe97830e1fd7fffe7ffffbeff9ebff3fde23e23ff18c7ffffffd75ffba37005dfddf82,0x31c11d8395e96915f242070f1b9c57a5da5c6e7dceeee37471c7874b48af8387ec2ce9862539e330e1e3715b5e96915b5f070fdb08adae7936135f719af8d12e,0x3bcc6677ceb79e77041caea690a3a1d44b8ea28625e99e7a9b3cd9e738ce2cf1479ce3a8a19ce3389719c6319ce71678b3c751678b3c4b89718c41679c59f5a,0x2828c2308c23080300d08403425d210d6a2bb8092791424e082189382eb81a430303bcf79ef3de73de73df33c8399e6797149cf33cce73cef9df3be77cef96e4,0x1eee73c90bbb773dd971c9ce7dc0efaa47abbb3955d7edf39df7eedf7cbc9af647f6d461184611843da1a820a0820d084924211f68ea286323900d10d184610,0xef3f818275df5adf54545a41214149e2b66cbb8655904dc27dd67d1775f4ea622377ab90a2533311990bab8879495c06e2a8ea88ce57fe23fe19e16370bd812,0xab3ab3ab9a2cd22aab3ab3ab3ab3cd566aa082b19c418ce3358c563a559c633559b3afe6a891e8b4d95b2b656cabbaeebbaee19436e0865dd775dd775dc3286,0x1d214743a6cad95b2b65cef9df3be77c97b979dd775ddf917759ee59735de6b3df5adf33ceb33ccf2db2b907399e7335ccf7604065296c94818ac562b15567567,0x174410953551695557777771a8bb8dc6e42850e1aaa47edefa89c930d16154d5548a2a7b0e1e5ea5f7bdaeabaebafcbe77ceffebbafbb65fff2be6591790c60c,0x3f08fb470e263c65121aff0d083967f86846104130a4be657356779de6320fe7cbce73ff0b955cae657339ce7395c820ee8aaaa8bb7be54d55548f555babaa,0x154d5e78e239c48e23aaa8e37b8f3aa6aabcfe788e38a4ef392f949d8730fda613db0fe1f0f87c01f87830f0d09b4f8020fc3da18704141041a1f349f00d0f9ac,0x158bd22aa84cec49339fffff57eff7f329afff5f5f5f509ffffd5422fd7d437affafc73ff15ff558801b8eaaaa8eaab75447555111108638e3aaa8e37b8f3f9ea,0x18caa478fff26918ffc62f58aaa133b160239c48c1f1f83f17cde7afafafaf97afe3f97eacea07ec56755099c0052cb2d7f8fe5ac6388238a32991ff8af1ffcb,0xb1a5395cf215d3ff1e9ff8f4ffc7e3ff1f8fe57f4fe919f398597eaceacefe8aceaa13396596a1832c4ae34f145c]) (by decide +kernel)))
  have e7 : 120 = n43d7.length := by decide +kernel
  have f8 := S n43cfg (nx := n43x7) q7 e7 rfl
  have q8 : L n43T 8 n43d8 := (f8 n43d8 (Y n43h 135 256 [0x18998a7b989dcc4924ee6989c44e22664cf7bdef7bdef6850e2da1da14315373889b276850eb71ee3deb6493b04d36f14c0dce69b7bb269b7ab269b5b9b60ef5b,0x411b26200ed1f25e1d81d4da0464d4e40740c74d4dc0752701d0329348f02981a068eda816a05a816b5ad6a1e4d36f736e6dee69b736f736e69b736f7362c53,0x3aa3885084e580ba7858351c7aa48850d2c01658027a294d027d6b5a43a43a2cb0c18bd7a40daf181b418bd6204c091934c7690803b4d499809290f269a564b4,0x335fd7f5fd7ff2fcbff5cbfb08bfd545fd72ff408fe38f5fc72b64df362a89e493f36d3d3f7a369f8011d7b9c1a19e0f97a2fe326a3478f5a0035880841a8e3,0x28f1e28f5e006cd37cfac6fc5d3fc5127c98d44fd783e0febe36023ae9183c1e0f0781b46d80da6da65b6faf9eda31c4153238a3592ae009893e08dc28b68dc2,0x3a2cbd165e9ce597df0bd4cbd6206e28f7e3e26044de0d6dcdbb7bb7147da4fe8c7106cd1d8ff8e6d1e5fd7f5fd7ffc5f8bfd72fed62ff6717f5cbf816b1023f,0x158e7a59ce659a76328167a2cd40a492b39cf4ae7066a0a97a9ac74d214743ad165e8b4284bd4d1b48d34332cb9a3173d23cf53433b6932e65ce739eb5ad21d21,0x12e602c300b0c08f9c9cc2b88617276cad95b2b6559acd66b39acd6ea5cc9aa93326732664dbc9ab66cb32492567382c160b055a28b7715566b3559c16135d4e3,0x778a403669bb4658c4e933b1b75a0e83bad90808efa4600471811a78a608e304f14ef64e7398238c01b1622e65968c1a779034e6596000018818808c5965960,0x66d6d0da36235797a69f4dd3d46846ec39851197a6ddb769b669b61b368e55e86c37777628e6e245de46d465dbf90d8604d816ac69a3d478ec6ddb5b39e822c6,0x49dcd4c89398ccc9273d9dcee773b9a49b8f33b99ecf3a4e73927302d139139478c9cb59d584e8209cf2480667c4e67c4e492725e89c93973824e75991936e0c,0x434f3a6549928e4824c4427261355090c4cc99820820b9c1738219ce0fd40c0cdce0fac73825965c949b71a65b1cb28d88d9b2cbb7bb671d38f672ce53124939,0x1d4d1f581268665973d085cf48e4e89424e7c24b24b2664cf5ad690e90e8b2f4597a997af685e9ce597270147cd88e082191c1b381b32060668e0dfc9e5c9de4,0x1d6449a3d478f5a6edad249d04544de6900d9f58dbc13a7b34d34dbbb6eeeec52cdf39d5ef5b4df29216e4c90b49cf9a0eeb41dd6ca4d214743ad165e8b4284b,0x1f999573920e759272593ace66b3ca939ce49ccacd0e5a4dbaf26d0f668dda362366eddbb7bb6f6476c4d49c4eec4cc4ecd34c4931592ae6d4263ade4f6613d02,0x1f97870b2e1991c28e592c562bacc79139d644e66249cefc2419b28a4e40ab965359ace6ab355266b9cb39139273b309cc72a49392724acc927396572b95cd345,0x127f2f0783c0497edb2c80da6da736c4f93f36d36df3f6d9cb39139273b50900320c93e02624e5b6664e7f3f9fcfb9c907f5e4f964ebfcbf2fff33f9e7c9cfe49,0x633d3c9fd2919ad7cf9f96b1b98aa8d35fd7f5fd7f07cb2f5ee7fc80febcbfa78597ffb0b2fcbf5cbf465ff2a2feb97f3101973cc81af8f227f5913f3124ff2c,0x638b31cce33cc49ce724e666023ea91835f1c71fe81637cd8a6fe99d1305e5a95f96b693cb5ec9e5ace7eb1a830a2cd51a60029602d67e09ac6388238a3a909,0x3aca6de5365b266def2cb78a20c9390463bdcdbcb2dcc92724e664cdbdcd39c6719e72ce449392724ee6249cc731c9392739676e7241ceb24e4b2759cef3bca1,0x1edab65c5c059941dcbbe5e5e9ac6e9ba6e9a7d8979197b734db27a652576e776f7cad9b2f2af4160a0f69665d772c3950ae255e42a8cbd9720b042bacc79139,0x18db6f1644df37ce237b8c51fd93e371c764c4de4fee488dee23fe22da3c525fd7f07f5f37ebd7f5ffd0fe2ff5d0ffbc5ff322feba1fd2c7d1aeba6df4dbe9a6,0xa3c71a3e349a6d791d74e791f1ae270ce323a18e34742866990c68e87ee79e354a3a1f88a9439b15285528e875f1c47fa89b7136e0008f8f89b17cde089811b,0x33c14e264f624e7e4f4e4eea4e68d3e397c72f8e5f1cbe3cec2ffa71cb9a3168dc79e74e3ce7a10b8140a68e38e3c51cd1a3c71f1b064d371afa47c6ee9d523,0x410c0cd181469a34d1834d191a65965828f30671527e52761261a6e7041f08e79ce739a9822bee85782c11595e0a8245ced9d711a68d3c388d3464699659732b,0x25860471831262c4a116582e704b2c05fec2c008e3063cc58bce16e70412cb01658142bb9f31429b80a3fc4470410c8e0dac0def0302082082e705ce0d8c0ce7,0x339011fdc8c008e30038812c00003103100b]) (by decide +kernel))
  have e8 : 23 = n43d8.length := by decide +kernel
  have f9 := S n43cfg (nx := n43x8) q8 e8 rfl
  have q9 : L n43T 9 n43d9 := (f9 n43d9 (U 256 64 [0x1b111a118b1199111b161a168f1698168e11169b96111b1a1a1b90879793118a9511168d941612111211121112111189119d1111128c119c1211911211129211,0x881b1a9a1a1b]) (by decide +kernel))
  exact lowSearch n43B q9 (by decide +kernel)

def raw : Nat := 4554265141418721276
def wit : Circuit := ⟨[⟨.and,[2,1]⟩,⟨.or,[5,4]⟩,⟨.or,[3,2]⟩,⟨.or,[8,0]⟩,⟨.not,[6]⟩,⟨.and,[10,8]⟩,⟨.and,[9,7]⟩,⟨.or,[8,1]⟩,⟨.not,[12]⟩,⟨.and,[11,4]⟩,⟨.or,[15,14]⟩,⟨.and,[16,13]⟩],17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit,legal,by decide,witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n43T) (V := 12) (p0 := 2) (p1 := 19) (p2 := 27) (p3 := 31)
    (by decide +kernel) (by decide +kernel) n43B n43L h hlt
end PEqualNP.Outside.V_meta_128054__k12

theorem PEqualNP.Outside.V_meta_128054__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4554265141418721276 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4554265141418721276 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128054__k12.upper, PEqualNP.Outside.V_meta_128054__k12.lower⟩
