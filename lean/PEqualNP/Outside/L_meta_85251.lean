import Mathlib
import PEqualNP.Defs

-- The signed live-wire search, its checker and the input-fixing lift are copied from the merged
-- L_meta_15281 and L_meta_10856 (same repository, Apache-2.0), which follow L_meta_8453 and L_meta_1667.
-- New here: the search tables for this six-input function, the lift and the AND/OR circuit.

namespace PEqualNP.Outside.L_meta_85251.Model
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 512
def zero : Sig := 0
def one : Sig := BitVec.allOnes 512
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 512) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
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
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
theorem getRep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (getRep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (getRep w i) (getRep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (getRep w i)

-- Remove a last computed signal from a backward derivation. A gate whose value
-- is already available, or is unused by the suffix, needs no entry in the plan.
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

theorem extractPlan {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

theorem bRead (i) (w : List Sig) (j : Nat) :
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
  simp only [bRead]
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

theorem exeBits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega


abbrev Row := Fin 512
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)


theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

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
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def inputs : List Sig := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000]
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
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
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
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
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega



def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) := bin c.1 c.2.1 c.2.2
def allowedB (u : Bool) (d : Nat) := decide (d<2) || (u && decide (d<4))
theorem allowedB_ok {u d} (h : allowedB u d=true) : allowed u d := by
  simpa [allowedB,allowed] using h
def choiceOK (u : Bool) (d : Sig) (pool : List Sig) (c : Choice) :=
  allowedB u c.1 && (availableB u d pool c.2.1 && availableB u d pool c.2.2)

theorem pay_choice {u} {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (c : Choice) (valid : choiceOK u d pool c = true) :
    ∃ next, Reach u roots (q+1) next ∧ poolSupply u f next (choiceVal c :: pool) := by
  simp only [choiceOK,Bool.and_eq_true] at valid
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime (allowedB_ok valid.1) (availableB_sound dom hs valid.2.1)
    (availableB_sound dom hs valid.2.2)
  refine ⟨_,Reach.two op hp hx hy,?_⟩
  intro a hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal,obs_bin,restrict_comb,e]
    exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)

def makePool (u : Bool) (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK u d pool c then makePool u d (choiceVal c::pool) cs else none

theorem makePool_sound {u} {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (cs : List Choice) {result} (ok : makePool u d pool cs = some result) :
    ∃ next, Reach u roots (q+cs.length) next ∧ poolSupply u f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction

def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d
theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false,masked_zero dom hz⟩
        · exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih

def poolCut (u : Bool) (d : Sig) (L k p : Nat) (pool ws : List Sig) :=
  decide (k+p < L+ws.countP (isMaskedConstant d)) && ws.all (availableB u d pool)

theorem poolCut_sound {u raw T d L} (slice : Slice u raw T d L) (cs : List Choice)
    {pool ws cap} (built : makePool u d raw cs = some pool)
    (nd : ws.Nodup) (cut : poolCut u d L cap cs.length pool ws = true) :
    Impossible u T cap ws.toFinset := by
  intro k hk h
  obtain ⟨f,roots,dom,base,nc,lo⟩ := slice
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) base cs built
  simp only [poolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
  obtain ⟨ineq,all⟩ := cut
  have coveredS : supply u bank ((ws.map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact availableB_sound dom hs (List.all_eq_true.mp all a ha)
  have b := projected_bound f (list_run h ws nd rfl) nc hr coveredS lo
  have massLo := count_constants dom ws
  have hu := ineq
  simp only [Nat.zero_add] at b
  omega



abbrev Move := Sig × Sig × Row
def shifted (d r : Row) : Row :=
  if h : r.val < 512-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(512-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 512 (512-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 512-d.val <;> simp [shifted,h,r.isLt]

theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp

theorem bit_mux (r : Row) (m a b : Sig) :
    bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,
    decide_true,Bool.true_and]
  exact bool_mux _ _ _

theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]
  cases bit r m.1 <;> cases bit r m.2.1 <;> rfl

def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r
def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a
theorem bit_moved (ms : List Move) (a : Sig) (r : Row) :
    bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact (bit_move r m _).trans (ih _)
theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm

def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w
theorem freeWord_ok {u roots w} (ok : freeWord roots w = true) :
    Available u (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
  · exact Or.inr (Or.inl ⟨true,funext bit_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)

def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))

theorem map_correct {u ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧
    ∀ a ∈ raw, Available u (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩

theorem lower_map {u ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (nT : plainWord T=true) (nR : raw.all plainWord=true) (pG : proper G)
    (hL : Lower u base G L) : Lower u raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT nT nR pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL

theorem slice_correct {u ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower u base G L) :
    Slice u raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,all,bit_one]
  · intro a ha
    rw [←observe_rename]
    exact supp a ha
  · rw [obs]
    exact observe_proper properG
  · rw [obs]
    exact hL

def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) &&
  roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)
theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩

def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  plainWord T && raw.all plainWord && xs.all (fun a => witnessB T raw a.1 a.2)
theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  intro a ha
  obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok.2 _ hm)

theorem essential_plain {T raw xs} (ok : checkEssential T raw xs = true) :
    plainWord T=true ∧ raw.all plainWord=true := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  exact ok.1
theorem lower_count {u raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) :
    Lower u raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,S,hk,run,sub⟩ := reach_live properT (essential_plain ok).1 (essential_plain ok).2 hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := live_size run
  omega

def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)

theorem lift_ok {u ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower u base G L) :
    Lower u raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha
  obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]
    exact ⟨false,funext bit_zero⟩
  · rw [h]
    exact ⟨true,funext bit_one⟩



def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 9).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def fixRows (z o : Nat) : List Move :=
  (List.range 9).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 512 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 512 d)

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
abbrev BoundPool := Sig × Nat × Nat × List Sig
def BoundPool.domain (c : BoundPool) : Sig := c.1
def BoundPool.bound (c : BoundPool) : Nat := c.2.1
def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2

def ValidPool (u : Bool) (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True

theorem build_valid {u raw T d lb} (h : Slice u raw T d lb) (cs : List Choice) {ws}
    (build : makePool u d raw cs = some ws) : ValidPool u raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa [BoundPool.paid] using hr,hs,trivial⟩

theorem valid_exclude {u raw T c} (valid : ValidPool u raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB u c.domain c.wires a = true)
    (buy : if paid then choiceOK u c.domain c.wires choice = true
       else availableB u c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat <
      c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) :
    Impossible u T k (choiceVal choice :: rest).toFinset := by
  intro t ht run
  obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach u (roots.map observe) n out)
      (zs : poolSupply u f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply u out ((ws.map observe).map (restrictRows f)) := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have point : ∀ v ∈ c.wires, Available u out (restrictRows f (observe v)) :=
        fun v hu => hc v (List.mem_cons_of_mem _ hu)
      exact availableB_sound dom point (known _ hm)

def scalarPoolCut (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op
  let extra := !(availableB u c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB u c.domain c.wires)) && (!extra || choiceOK u c.domain c.wires op)

theorem scalarPoolCut_sound {u raw T c} (valid : ValidPool u raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut u c k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB u c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut
    exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB u c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
    exact cut.1.1

def materialize (u : Bool) (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool u d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)
theorem materialize_sound {u raw T d L cs c} (slice : Slice u raw T d L)
    (h : materialize u raw cs d L = some c) : ValidPool u raw T c := by
  unfold materialize at h
  cases he : makePool u d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst c
    exact build_valid slice cs he


abbrev Bits := BitVec 152
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 152 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 152 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 152 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 152 → Row) (x : Decor) := x.2 = pairSig r s x.1
def bv {n : Nat} (d : Nat) (a b : BitVec n) : BitVec n :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1,bv d x.2.1 y.2.1,bv d x.2.2 y.2.2)

theorem ofRows_bin {n : Nat} (r : Fin n → Row) (d : Nat) (a b : Sig) :
    ofRows r (bin d a b) = bv d (ofRows r a) (ofRows r b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h
  rw [h]
  unfold bv
  split_ifs <;> simp [hj]
theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) :
    faithful r s (dbin d x y) := by
  change x.2 = _ at hx
  change y.2 = _ at hy
  simp only [faithful,dbin,pairSig,ofRows_bin,hx,hy]

def defaultDecor : Decor := (zero,0,0)
theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => exact faithful_default _ _
  | some v => exact all _ (List.mem_of_getElem? e)
def decodeBank (n : Nat) (bits : Nat) (ws : List Decor) : List Decor :=
  match n with
  | 0 => ws
  | k+1 =>
    let a := ws.getD (bits &&& 15) defaultDecor
    let b := ws.getD ((bits >>> 4) &&& 15) defaultDecor
    decodeBank k (bits >>> 10) (ws++[dbin ((bits >>> 8) &&& 3) a b])
theorem decode_faithful (n bits) (ws) (r s) (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ decodeBank n bits ws, faithful r s v := by
  induction n generalizing ws bits with
  | zero => exact base
  | succ n ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hw | hz
    · exact base _ hw
    · obtain rfl := List.mem_singleton.mp hz
      exact faithful_bin _ (faithful_get base _) (faithful_get base _)

def asRow (cols : Nat → Bits) (i : Fin 152) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel
theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel
theorem coordinate8 : ∀ r : Row, bit r (inputs.getD 8 zero) = r.val.testBit 8 := by decide +kernel
theorem input_coords : ∀ (j : Fin 9) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
  · exact coordinate8 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 9 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<9 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hv
  split at hh
  next =>
    cases hh
    exact ⟨hv,rfl⟩
  next => contradiction
theorem raw_faithful (m) (p q : Nat → Bits) :
    ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm

abbrev Cov := Bits × Bits × Bits

def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Decor) : Cov :=
  v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)

def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : Bits) : Bits :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2



theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]

def delOne (ws : List Decor) (a : Decor) (keep : Bool) :=
  if keep then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) :=
  delOne (delOne ws a ka) b kb

theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) :
    ws.Perm (a::ws.erase a) := List.perm_cons_erase ha

theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 =
      (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _
    rw [cov_perm d (delOne_perm a ha)]
    exact (cov_one _ _).symm
  · rfl
theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))

theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]
    exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl

def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))
theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a
  simp only [List.mem_toFinset]
  exact ⟨h.1 a,h.2 a⟩


def keyWord (v : Sig) :=
  let n := v.toNat % 2305843009213693951
  ((n*n % 2305843009213693951)*(n+7)+971*n) % 2305843009213693951
def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0

def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws)).any (sameWords ws) || pools.any (fun p => scalarPoolCut u p k rest op)

theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ hx
  · exact scalarPoolCut_sound (pValid _ hp) nd ok

abbrev CovPair := Cov × Bool
def preCov (u : Bool) (ws : List Decor) : CovPair := (coverage (!u) ws,u)
def restCov (v : Cov) (a b : Bits) (ka kb : Bool) :=
  if ka then (if kb then v.1 else takeOne v b) else if kb then takeOne v a else takeTwo v a b

theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem keep_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    (delTwo ws a b ka kb).Sublist ws := (delOne_sub _ _ _).trans (delOne_sub _ _ _)
theorem len_keep (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) :
    (delTwo ws a b ka kb).length =
      ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;> simp [delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]

def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)

abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List (List Sig))
def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 152 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild cov.2 pools links (cap-1) rest (movedChoice op a b)

def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst
theorem evalMove_sound {u raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (pro : proper (dbin op a b).1) (fresh : (dbin op a b).1 ∉ ws.map Prod.fst)
    (test : evalMove (cap,ws.length,ws,preCov u ws,pools,links) op a b (dbin op a b) ka kb = true) :
    Impossible u T (cap-1) (moveFront ws op a b ka kb).toFinset := by
  let z := dbin op a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h (pair_sep pairs)
  let d := !u
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz : (coverage d rest).1 = restCov (coverage d ws) (column d a.2) (column d b.2) ka kb :=
    cover_two d a b ha hb ne ka kb
  have hf := faithful_bin op (faith _ ha) (faith _ hb)
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  exact closeChild_sound (op:=movedChoice op a b) (rest:=rest.map Prod.fst) pv lv ndc test k hk h

def testPair (ctx : NodeContext) (a b : Decor) (op : Nat) :=
  let z := dbin op a b
  let attempt := evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true
def opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]
theorem opsOf_mem {u d} (h : allowed u d) : d ∈ opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [opsOf]
  · cases u <;> simp [opsOf]
  · simp [opsOf]
  · simp [opsOf]
def testRow (ctx : NodeContext) (a : Decor) (bs : List Decor) :=
    bs.all (fun b => (opsOf ctx.2.2.2.1.2).all (testPair ctx a b))
def testAll (ctx : NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => testRow ctx a bs && testAll ctx bs

theorem all_binary {ctx ws} (h : testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) : (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx a b d=true) ∨
      (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx b a d=true) := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd => h.1 b bm d (opsOf_mem hd)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd => h.1 a haTail d (opsOf_mem hd)
      · exact ih h.2 haTail hbTail

theorem testPair_at {ctx a b d} (h : testPair ctx a b d = true) (ka kb : Bool) :
    evalMove ctx d a b (dbin d a b) ka kb = true := by
  simp only [testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2

theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]

theorem unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail

theorem kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,mem_delone wn,mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩

theorem binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (moveFront ws d a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha hb,keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all

theorem childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto

theorem node_sound {u raw T r s ws pools links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (checks : testAll (cap,ws.length,ws,preCov u ws,pools,links) ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a≠b := fun e => ne (congrArg Prod.fst e)
  have one (a b : Decor) (d : Nat) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
      (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test : testPair (cap,ws.length,ws,preCov u ws,pools,links) a b d = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun e => ne' (congrArg Prod.fst e)) hc' pv lv
      pr fr (testPair_at test ka kb)
  rcases all_binary checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)


theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<9
  · let i : Fin 9 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 512 ≤ 2^j := by
      change 2^9 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm

def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)
theorem composed_id {p q} (h : composedOK p q = true) (r : Row) :
    movedRow q (movedRow p r) = r := by
  apply agree_inputs
  intro a ha
  rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
  rw [eq]

def autoOK (T : Sig) (p : List Move) :=
  (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p
theorem rotate_excluded {u T n} {ws : List Sig} (hi : Impossible u T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible u T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k hk h
  have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      simpa only [inv] using hw
    · intro ha
      exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run
  exact hi k hk run

def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)


def selectLive {α : Type} (bits : Nat) : List α → List α
  | [] => []
  | w::ws => if bits &&& 1 == 1 then w::selectLive (bits >>> 1) ws else selectLive (bits >>> 1) ws
theorem selectLive_sub {α : Type} (bits : Nat) (ws : List α) : (selectLive bits ws).Sublist ws := by
  induction ws generalizing bits with
  | nil => exact List.Sublist.slnil
  | cons a ws ih =>
    unfold selectLive
    split
    · exact List.Sublist.cons₂ _ (ih _)
    · exact List.Sublist.cons _ (ih _)


end PEqualNP.Outside.L_meta_85251.Model

namespace PEqualNP.Outside.L_meta_85251
open PEqualNP.Outside.L_meta_85251.Model
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Atlas := Nat × List Decor × Sig × (Nat → Nat) × (Nat → Nat → Nat) ×
  (Nat → Nat → Nat) × (Nat → Nat → Nat)

def top (g : Atlas) := g.1
def first (g : Atlas) := g.2.1
def target (g : Atlas) := g.2.2.1
def count (g : Atlas) := g.2.2.2.1
def record (g : Atlas) := g.2.2.2.2.1
def tip (g : Atlas) := g.2.2.2.2.2.1
def locate (g : Atlas) := g.2.2.2.2.2.2
def items (g : Atlas) (k i : Nat) : List Decor :=
  let d := top g-k
  let v := record g k i
  selectLive (v >>> (10*d)) (decodeBank d v (first g))
def vals (g : Atlas) (k i : Nat) := (items g k i).map Prod.fst
def roots (g : Atlas) := (first g).map Prod.fst

def SB : Nat := 7

def tips (raw : List Sig) (v : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let b := v % 256
    (b/36,raw.getD (b/6 % 6) zero,raw.getD (b % 6) zero)::tips raw (v >>> 8) n

def deadTest (raw : List Sig) (ws : List Sig) (k hint : Nat) : Bool :=
  let j := min ((hint % 8)-1) 5
  let d := neg (raw.getD j zero)
  let cs := tips raw (hint >>> 6) (hint/8 % 8)
  (makePool true d raw cs).any (fun pool => poolCut true d SB k cs.length pool ws)

def mirrorSteps : List Move := [swapRows 49,swapRows 66]

def variant (g : Atlas) (code : Nat) (ws : List Sig) : List Sig :=
  if code % 2 == 1 && autoOK (target g) mirrorSteps then ws.map (movedWord mirrorSteps.reverse) else ws

theorem variant_ok {g k ws} (h : Impossible true (target g) k (List.toFinset ws)) (code : Nat) :
    Impossible true (target g) k (variant g code ws).toFinset := by
  unfold variant
  split
  next e =>
    simp only [Bool.and_eq_true] at e
    exact rotate_excluded h _ e.2
  next => exact h

def links (g : Atlas) (k tag : Nat) : List (List Sig) :=
  let code := locate g k tag
  let row := code / 2
  if row < count g k then [variant g code (vals g k row)] else []

def checkRow (g : Atlas) (k i : Nat) : Bool :=
  let ws := items g k i
  let vs := ws.map Prod.fst
  let h := tip g k i
  decide vs.Nodup && !vs.contains (target g) &&
    (if h != 0 then deadTest (roots g) vs k h else
      testAll (k,ws.length,ws,preCov true ws,[],links g (k-1)) ws)

def Ready (g : Atlas) (r s : Fin 152 → Row) :=
  properPairs (target g) r s ∧ (∀ a ∈ first g, faithful r s a) ∧
    ∀ k i, i < count g k → tip g k i ≠ 0 →
      Slice true (roots g) (target g) (neg ((roots g).getD (min ((tip g k i % 8)-1) 5) zero)) SB

theorem checked {g : Atlas} {r s} (ready : Ready g r s) (k : Nat)
    (good : ∀ l ≤ k, ∀ i < count g l, checkRow g l i = true) :
    ∀ i < count g k, Impossible true (target g) k (vals g k i).toFinset := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hi
    have h := good k (by omega) i hi
    simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not] at h
    by_cases hn : tip g k i = 0
    · simp only [hn,bne_self_eq_false, Bool.false_eq_true,ite_false] at h
      by_cases hk : k=0
      · subst k
        intro n cap run
        have : n=0 := by omega
        subst n
        have hm : target g ∈ (vals g 0 i).toFinset := run.1 ▸ Finset.mem_singleton_self _
        exact h.1.2 (List.mem_toFinset.mp hm)
      apply node_sound (raw:=roots g) ready.1 _ h.1.1 h.1.2 _ _ h.2
      · intro a ha
        exact decode_faithful _ _ _ _ _ ready.2.1 _ ((selectLive_sub _ _).subset ha)
      · simp
      · intro tag xs hx
        simp only [links] at hx
        split at hx
        next le =>
          obtain rfl := List.mem_singleton.mp hx
          exact variant_ok (ih (k-1) (by omega) (fun l hl => good l (by omega)) _ le) _
        next => simp at hx
    · simp only [bne_iff_ne.mpr hn, ite_true] at h
      have test := h.2
      simp only [deadTest,Option.any_eq_true] at test
      obtain ⟨bank,he,hc⟩ := test
      exact poolCut_sound (ready.2.2 k i hi hn) _ he h.1.1 hc

def segment (test : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => test (start+n) && segment test start n

theorem segmentRange {test start n} (h : segment test start n=true) (i : Nat)
    (lo : start ≤ i) (hi : i<start+n) : test i=true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ n ih =>
    simp only [segment,Bool.and_eq_true] at h
    by_cases eq : i=start+n
    · exact eq.symm ▸ h.1
    · exact ih h.2 (lt_of_le_of_ne (Nat.le_of_lt_succ hi) eq)

def blockOK (g : Atlas) (k start n : Nat) := segment (checkRow g k) start n

theorem block_range {g k a n} (h : blockOK g k a n=true) (i : Nat)
    (lo : a ≤ i) (hi : i<a+n) : checkRow g k i=true := segmentRange h i lo hi

def Interval (g : Atlas) (k start n : Nat) := ∀ i : Nat, start ≤ i → i < start+n → checkRow g k i=true
theorem concat {g k a m n} (x : Interval g k a m) (y : Interval g k (a+m) n) :
    Interval g k a (m+n) := by
  intro i lo hi
  by_cases mid : i<a+m
  · exact x i lo mid
  · exact y i (Nat.le_of_not_gt mid) (Nat.add_assoc a m n ▸ hi)

end PEqualNP.Outside.L_meta_85251

namespace PEqualNP.Outside.L_meta_85251
open PEqualNP.Outside.L_meta_85251.Model
def gbK8 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def gbK7 : Nat → Nat
  | 0 => 0x533c002601879411f0220005c002454000000000a0008072c05890083510c001a70c428946005740aa300e021080ac001262000c10010b7fe42fd42fc42ff41fe41fd41fc41fe31fd31fc31ff21fe21fd21fc21ff20fe20fd20fc20ff10fe10fd10fc10
  | _ => 0
def gbK6 : Nat → Nat
  | 0 => 0x841ff41083fc82107f50420fe20841ff31083fc62107f4c420fe18841ff21083fc42107b88420fe90841fc21083d842105f94020ffa0041fe40083fa80107f10020ff90041ef20083fc40107e88020fe90041ed20083f240107fd5310bfaa621fe54c42fca9887f55310beaa621fc54c42f8a9887fd4f10ff29e217e53c43faa7885f54f10fe29e217c53c43fe87887f90f10fea1e21fc43c43fea5885fd4b10ff296217e52c43faa5885f54b10fe296217c52c43fe85887f90b10fea1621fc42c43fe65887f8cb10fe99621fc32c43fe83887f90710fea0e21fc41c43fe63887f8c710fe98e21fc31c43fe43887f88710fe90e21fc21c43fe81887f90310fea0621fc40c43fe61887ecc310ff90621fe20c43fa41887f08310ffaa4217f54843fca9085f95210feaa4217d54843f8a9085f15210ffa9c217f53843fca7085f94e10fea9c217d53843f8a7087fd0e10ff21c21fd43843f887087fd4a10bfa9421fe52842fca5087f54a10bea9421fc52842f8a5087fd0a10ff21421fd42843f885087fcca10ff19421fd32843f865085f54610ffa0c21f741843fc83087f50610fe20c21f441843fe63087dcc610ff18c21fd31843f863087d0c610ff90c21f721843fc43087f48610fe10c21f421842fca1087fd0210ff20421fd40843f881087fcc210ff18421ff20843fc41087f48210fe10421ff10843ee21087ec4210ffaa2217f544437ea8884fd5110ff2a2217e54443faa8885f55110fe2a2217c5444378a8884f15110ffa9a217f53443bea68857d4d10ff29a217e53443faa6885f54d10fe29a217c53443b8a6885714d10ffa1a21fe43443fa86887f10d10ffa92217f52443dea4885bd4910ff292217e52443faa4885f54910fe292217c52443d8a4885b14910ffa1221fe42443fa84887f10910ff99221fe32443fa64887f0c910ffa0a21fe41443fa82887f10510ff98a21fe31443fa62887f0c510ff90a21fe21443fa42887f08510ffa0221fe40443fa80887f10110ff98221fe30443fa60887fc8110ff10221fd20443f840887fc4110fd88221fe10443ec20887fd5010bfaa021fe54042fca8087f55010beaa021fc54042f8a8087fd4c10bfa9821fe53042fca6087f54c10bea9821fc53042f8a6087fd0c10ff21821fd43043f886087fd4810bfa9021fe52042fca4087f54810bea9021fc52042f8a4087fd0810ff21021fd42043f884087fcc810ff19021fd32043f864085f94410ffa0821f741043fc82087f50410fe20821f441043fe62087dcc410ff18821fd31043f862087d0c410ff90821f721043fc42087f48410fe10821f421042fca0087fd0010ff20021fd40043f880087fcc010fd98021fe30043fa60087f0c010fc18021ff20043fc40087f48010fe10021ff10043ee20087f84010fd08021fd10043ea20087e44010
  | 1 => 0xd54486faa890ff15121be2a243ff53486fea690ff94d21bf29a43fd53486faa690ff14d21be29a43ff43487fc8690ff50d21ffa1243fe42487fa8490ff10921ff99243fe32487fa6490ff0c921ffa0a43fe41487fa8290ff10521ff98a43fe31487fa6290ff0c521ff90a43f721487fc4290fb88521ffa82437f50487fca090ff54121fe282437c50487fea810dfd5021ff2a0437e54087faa810df55021fe2a0437c54087fea610dfd4c21ff298437e53087faa610df54c21fe298437c53087fe8610ff90c21fea1843fc43086fca410ffd0821ff21043ee42087fa8410fb50821fe21043ff32087de6410ff8c821fe99043fc32087d86410df94421ffa0843fe41087fa8210ff10421ff98843fe31087fa6210ff0c421ff90843ef21087fc4210fd88421fe90843ed21087ea4210ffd4021ff280437e50087faa010df54021fe28043ff54c83fca9905f95320feaa6417d54c83f8a9905f15320ffa9e41fe53c82fca7907f54f20bea9e41fc53c83fe87907f90f20fea1e41fc43c83fe85907f90b20f721641fd42c83da85907f10b20ff99641fe32c83fa65907f0cb20ffa8e41fe51c82fca3907f54720bea8e41fc51c83fe83907f90720fea0e41fc41c83fe63907f8c720fe98e41fc31c83fe43907f88720fe90e41fc21c83fe81907fd5220bfaa441fe54882fca9107f55220beaa441fc54883fea7107f94e20bf29c41fd53882faa7107f14e20ffa1c41fe43883fa87107f10e20bea9441ff42883de85107f90a20fea1441fc42883d885107fcca20f799441fe32883fa65107f0ca20f619441ff51883fca3105f94620fea8c417d51883f8a3107fd0620ff20c41fd41883f883107fcc620ff18c41fd31883f863107fc8620ff10c41ee21883fa43107f08620f610c417e50883fe81107f90220ff90441ef20883f641107fd5120bfaa241bf544827ea8907f95120bf2a241fd54482faa8907f15120be2a241bc5448278a8907fd4d20bfa9a41df53482bea6907f94d20fea9a41fc53482f8a6907714d20ae29a41ff43483fc86907f50d20fe21a41ff42483fc84907b90920fea1241ed42483f884907fcc920ff19241fd32483f864907fd4520bfa8a41f751482eea2907f94520fea8a41fc51482f8a2907d14520ba28a41ff41483fc82907f50520fe20a41ff31483fc62907f4c520fe18a41ff21483fc42907f48520fe10a41ff40483fc80907f50120ff90241fb20483fc40907b88120ffaa0417f54083fca8105f95020df2a0413e54083faa8105f55020deaa0413d54083f8a8105f15020ffa9841fe53082fca6107f54c20bea9841fc53083fe86107f90c20fea1841fc43082fca4107fd0820f7a1041fe42083fa84107f10820f621041ff32083de64107f8c820fe99041fc32083d864107fd4420ff288417e51083faa2105f54420fe28
  | 2 => 0x7f8a7a0ffd4b41ff296837e52d07dca5a0db94b41fea96837d52d07daa5a0db54b41fe29683ff42d07fc85a0ff50b41fe21683fe32d07fea1a0ff94341bf28683fd50d06faa1a0ff14341beaa483ff53907fca720df94e41fea9c837d53907f8a720ffd4a41ff294837e52907faa520df54a41fe29483ff429077e8520ff90a41fea1483bd42907f88520ffcca41ff194837e51907fe8320efd0641fba0c83ff50907fca120df94241fea84837d50907f8a120ffd4d41bfa9a83fe53507faa6a0ff14d41be29a83ff52506fea4a0ff94941fea9283fc52506f8a4a0ffd0941ff21283fd42507f884a0ffcc941ff19283fd32507fe82a0fdd0541ff20a83be41507fea0a0dfd4141ff28283fd50507f8a0a0df14141bf2a083ff53107fca620df94c41fea98837d53107f8a620ffd4841ff290837e52107faa420df54841fe29083ff421077e8420ff90841fea1083bd42107f88420ffcc841ff19083fd32107f86420df94441ffa0883bf41107fc8220fd90441fea0883bd41107ea8220ffd4041ff280837e50107faa020df54041fe28083ff548c7fca918df95231feaa4637d548c7f8a918df54e31ffa9463fe528c6fca518ff54a31bea9463fc528c7fe8518ff90a31fea1463fc428c7fe6518ff8ca31fe99463fc328c6fca318ffd0631ff20c63fd418c7f88318ffcc631fb98c63ff508c7fca118df94231fea84637d508c7f8a118ffd4931bfa9263ef524c6dea498ff94931fea9263fc524c6f8a498fb14931b629263fe424c7fa8498ff10931ffa0a63fe414c7fa8298ff10531ff18a63de314c7fea098dfd4131fda82637b504c7fca098ff54131fe282637c504c7f0a098de14131ffa9063fe520c6fca418ff54831bea9063fc520c7fc8418ff50831fe210637e510c7fe8218ff90431fea0863fc410c7fc6218fd8c431fe98863f5310c7aa6218ffd4031ff280637e500c7faa018df54031fe28063ff54c86fea990ff95321bf2a643be54c867ca990ff55321beaa643bd54c867aa990ff15321be2a643ff53c86fea790ff94f21bf29e43fd53c86faa790ff14f21be29e43ff43c87fe8590ff90b21fea1643fc42c87fe6590ff8cb21fe99643fc32c87fe8390ff90721fea0e43fc41c87fe6390ff8c721fe98e43fc31c87fea190ff94321bf28643fd50c86faa190ff14321ffaa4437f54887fca910df95221feaa4437d54887f8a910df15221ffa9c437f53887fca710df94e21fea9c437d53887f8a710df14e21ffa1c43fe43886faa510ffd0a21ff21443ee42887fa8510fb50a21fe21443ff32887de6510ff8ca21fe99443fc32887d86510df94621ffa0c43fe41887fa8310ff10621ff98c43fe31887fa6310ff0c621ff90c43ef21887ee4310ffd4221ff284437e50887faa110df54221fe28443ff54486fea890ff95121bf2a243f
  | 3 => 0xd2eae8e8004a3601bec85984001afb7300004f1f8000019a64d00000000000000cc2d9cd2363bde148471a6000cfa528000000034d80038a000d9ad70000023b8006b32c40044d0013e47de1460b88d6d5f16ecb2d0bd5ea49c42598549b7a04d1112340c97be3ad49a2d374b7200072ad1c46ab1dc075b5e16a00000762ba91e80003d000467549f2001c480011c00177d8c00044af0d581400a2000000008660016f000ae64eefdb713fcc39b2bd793373e5f000000000003461287a57fd4400000000000000000004d710b2470c24fae8ab4005e1ee600061559bce0000030072d54eae8003897f78c77d0000df598e500000000000c6400243c5800000179a5f0007e0000000008d5103df08486ee642c93dd6aa31f7724104aee35a86bac006cc0016c9530009b3ba3b580003c0015c45f06c000006850017800000000000000208aca00261e90c80b34003b6b44a180003bca6ce8000fe85c0018b35a0427c0000e800019200cd1418e19601008a28651a2003b0502406c3e60000279408801669e01200ab8650230e48008410000638409e3823aa70c0c001619000608000a00223200a11a3c201939a304f804148d620814d98001a38000e28010c09208600018001649e01a28270e18428a20240020040491000238010000000010e20000a10290401238c1b868e00618a00200010650822269f18c9804844000120000000080061ae38e002496220010e80b0810240020811002259600010628401e18068209208010408438641808a18a1a421219411048210808008230078940071422e10a00008031809201e61210018008600018600c090002012300f1201830028008019818a09200078f602012002182000398002200500080700b000b880a60640000e00018821408438018000000419e98880c98000410428461402a11610000400c18019e70e08440c212026102084200000300288988b80300302016006918186b9623810020010000239e00000000641218c20400088c90008038070000060218218028800400800008010a18608048050ae8018a10010018800800020020600808030e1800065080842320802000b200c1844844802020863021f8104280082304a0a0000000020040001161887023021843825800df55242ffa9c85fe5390afca7217f54e42bea9c85fc5390afca5217fd0a42f7a1485ff5190bfca3215f94642fea8c857d5190bf8a3217fd4242ff284857e5090bfaa1215f54242fe28485fe4250b7c84a17fd4542bfa8a85fe5150bfaa2a17f14542be28a85ff5050afea0a17f94142fea8285fc5050af8a0a15f94842ff21085ee4210bfa84217b50842d6a1085ff5110bfca2215f94442fea88857d5110bf8a2217fd4042ff280857e5010bfaa0215f54042fe28085ff53d07fca7a0df94f41fea9e837d53d
  | 4 => 0xdd5a5e6a82812ab0f66f8e4e9358002368101c14d0604aef487c8eaae00000000091f2b6402fdeb2a40001cee843840001100178d7b40b0010480004dcad1654266ce32000004c7000003b067be503e90d3fe33fc6a846ab000345a50d94b38396af860445e0388f01306f0846499c33c94128c4608989e26330775859d0bd8fd5a74a987625454700095325f2ea14c2211e7b4738ae3d5210b2633905dd4b0324f1b7ad6818e01d733fd7c60035cce0ce40026e64700138eb0d52862dac8312558546fb8b9e4f4c1de3af100041d54bf92da1d90ee9927200024a9e00094fc27784ec0025c000000001ee8000000002f31c0016100c0d016200045800880002da10f0004b800342a468b34580022a000000007a3cf1458002f8000b398ab1900c2b6a0ae2003c824aca30267c000000000c625e0012d693800b95b894e1f4e8e34942989ad3c038635c7933740000000000000000b1a2b4b880000997309abc7380001fe3a5b2bf2653572d24af871cf00141dd98d5d22cec00000c02001f9550ce00016d8002a480a146120001280581c8a61883cd6e3164a13ce9acc6d0496f89001797b30f6ea951e733f4dce458000000d7120000004da00000000e76000001bb75d5221f5ab47ce840023be1e002e6f6318d48839bc0bb0c69404bc718ff2dc31b0000012a800000a9f8e6d3c32e6f544f7000ad4dae74d3aac4370be873c8f6c3d62bf06e181ddc17658487469dbc79f4b8f0b6beaa01ded8331581148d45599bbe831e737d418533324c4998b8a83961f10a73000011c749001bb15a6ffdf209546f0679aa58003e8e09593112eea1ecbd3364ea53840fe0435c8000ef8000016d800000001a22120000000000019328505c0017b457348100961b0002d700053b9e5c28c81228a2f1288c732aae9608e138dd9e8001c130400000710000003ac77a9f00021cdbd666f9f3e950293650234c89c50f9a93d5b7e450c337ddd50f739c8431000000821d6c000002e600000000582002b054f00000138419546514d1ad26cc58dfb9d932d369cec2942c810005570001a5aa4ccf1556eff6e6416000bf0a2ddae467e46d6bbd227881d296000001ff0007e76bbff62a48b8143d66e001b0c635c4001f9c8935a640c737917e15ec30000000000067d2edab000045cef91235cab4b440c00143ef2002d020f92c0000b71540b41b8ed1399f58dd31eecd5bf167a29000001e0e7562f22d6e5104864080017013947000724466000889ed0feebc773fa7123043a447df132c406178e8dc1e9800d6e7db7b0ce23ecd81596a27c2beea98f00129f246890016c03e9e552ba11689778b40026c69eefc71f5a00070000000000ac4003b46c2b14000e8024001b6c004b2004001089650001b0001db0017900040c68e39800000740002a8800001778005ad5
  | 5 => 0x304024940000aad9cdb4006eb5558b489c6052689332c4fb100000009da7600203000c4e0000020e00167bbb800000532896e53c235ddfd1e0002f0e580090c4a800000af4002351ec7520000000064eef94f8000016500acff9c917a3f15c39b8823ee7158c771a83db32eaa145000110000001bae6e6342ff8000020c0022ae8b648005ce00000298000bea0033161d000590001d80016f0003bb977968003480000000073236f03a49800000003818006c0002f43e400092fae0000000000061ccbc00000443c3ef980024e330000000b60015ab56a8100003fbda7767f6906f3403700024c1ef203c836d549430002f5aed000002440000009aed4800cbe0000025d6dc4f785eb179e0039111b000cd0bf800da800160000b5549b8a0000002840064d6e80008e8332b5406e2ef1aed80828484d4c4d1a6c8d8dcd4830f8ce2c00058000dba00000000b34f78714ebde4ac904c67d61012ede60c3400230d770c678a73b30e6a0000062ad64d389b8000008040027582239c0040fc7b1a027f05104001230fc0014c400068de80e34616c000c475fad33560001680057b17234d7b00002a570000001200000000000000000ee80038b8dc82a8c8004f5036001a4800000000a98810000015fd2dc4a000d5000001c7f189a8c86002f5769a04542bf1810006fc0047878bb406a0590132d984bc80014b8001f1937bc09d12391cfe0000000016fbb5000000003341af2de3a6108000000028ff8fc51d3120000d8c43303b44001c975ab0b65cd2dcd14dc37a1c5d800795d9ce4537a7d64400b5800000000000847e2f3d000006160002f74c43300a1243720005661e946faf6c8000000019adc40000031780014b45400000e7ab800000010d0a8006fa4421c94a00000163bb60002f20015780084464799e5710fc4581e15000000cd3c4d6d89800000000001c52dd000000000000007580026080474770b900000000028f000002ffddd000000004b7000002a537a193a49d90003e60000000001aa48fd89b7071f28c55f000fb0004bad2b8f800000d8000000000001075d55905a0e9e4ef6fa6ac74d74ec0b8000d39e3a2800000000358002fe33841400205000196002258000000021a000000000003450000000000080e001d257903447b5e800401abc006e00002b80072aadedefafe249dd2095ba6a00111000000000002d6000001c6d2c0325f600123d6726b5f73775dd961904b9ebcf8cc533800c1f0531c3d000075109f26000d322e800ca0000000000000000015876800099000000bc1da800e9d53a874370000015b000cb2198000c50000000000094c0000060acfeec25222f85a000006b8ddd1ecb467e2300000043a13ebf8000ff9bc000006825d0001b10006df1be0f80000127c0068a76e0c60000026000077800000e180000
  | 6 => 0xadc1e021a52516062889fcd945b4d99579d598540c4dbfbceaac0016c09a283270351e007c0000007500075f1b00000105800000001a9400000708f72128005de410000000de61e396bbc1a00379f856f09b80012c1a609e4a6d2dac5c80000000000284b97b048c40064f001afb62d72c0a039993ee9d4002a6000000001853645980028beaebd33894888c17474c005f86d9a70005d7a7969400000864cb000000648002baac4000000ba0001c7035942730010d98f14adde023679958ed5ae4653814d08000519686003b762b7a8003478004a89a3162e5113d60001474c243b5390b0012d389abe5cecb71dad609cc421db8b19b7c9de1d516e24a2b0006ac0027a50c83849b1a738a42709e14f3a148435224c8c860b290005662e5790f42294a87b800ea0f2c004c4000ab800000751a6000000406e64c200000120e92800c19674b135b00049c002ceb4c001fb55a0011240043848913a5e8003f4002fd234cf0b29f55dac12ca9a9b1464466e2115664c7f4000009a89cb868008eb01537b290001f0004afa84001648edcce9e17a800e80ab00000022f4ca3f800000000204d3000d5790df000036d0389929c958003e59d000000000000000002227738b913af445c0001ac260680010600004d30368ba2e0f725ed0008a4002e00009f4948e4e7374b3befa6f70010fd0c800000e376e17acb7e0962800bb3d5c0016600120400000001a580002cebcc482ab7ed883f4000000000037f000000fec97b9440c4e12ddcbc8a8fc1c800c8d8f16a398d55b90af1a1078a969e81f8a9673470004d2a6e36000000d3c00000001e1e868000000000060058e000006660005574fb87e6d9b522e2911e71882ea300000000044000001ea8001940000047023448184000e5c6180033c9cb4fdcaaabeca4d886c4c310f812456db4ec7d70f885f227b5d25c115b54bae8609765454878e10e050a80005371dec0dd00104c001e49416be64159af800000000001c28db0008c4002ee0678820000027ba6c0bf61be7054f8511cc67997b9bab8236915400680a0040094d973cdcc00042b8e200116aba0000007916ecec0023cb01075141b4c271477d8760001ad0680077a000000850a80180029c800000d4400000b84003325e6d78003646fba402361e2df5433ed3f16b0bb8cc7c2bb60d552fba12a23cd144bb82927d4c2d6c1c9d0699ccd921d9042401ba1a842630d1be000d8800000003a9000b902f400744ca853c004350000039644a00d64d6423cb5001400701000f64f38009927680036871c1e8005ec0014d2492e3af171a5cd04380be1faccea5e000000000000027f000000000000303a4581958cf000000000770000006d54d000000001100008dc002410003c6288006d45500017d00051800393a5751436c187e0000001cc4fa00278
  | 7 => 0x6f8baa7e8009a2000cee4a85f198171218cb4b3c6a97c2ca8acdaa4eff2b3b0d1a2aea1df7d4b000194cf23a7da7a2941bd338c3edd693c08c33b90006434e932f6da2d40cca1610000002d07eab8bb3260001808f599e6f00000049b2008dd2b71800bdb9acd84bf141257bb0004938c268000000000
  | _ => 0
def gbK5 : Nat → Nat
  | 0 => 0x621042fa6088410be582210427f65484109fd94210427d6508410db948210436d5208410f948421042fa6008410be580210437565084109d59421042f66408410bd19021042f66308410bd18c21042f66208410f998821043775208410f994821043755208410f954821043e64208410f950821043e73208410f90c821043f26008410bd58021043f160084109f992500427d64940109f98e500427d63940109f98a500427d62940109f58650043774194010dd10650043773194010dd0c650043772194010dd086500427d65d00109fd96400427d6590010cf952400433d5490010bd98640042f56190010ed106400427f6550010b7d8d40042dc6350010bbd8940042ec6250010bdd8540042f461500109fd94400427e65100109f594400427c6510010cf950400433d5410010bb98840042ed6210010bd98440042f56110010ed104400427d65cc010be597300437965cc010ded4f300437953cc010fcd8730042f961cc010fc187300437a51cc010fcd0730043f041cc010fccc730043f031cc010fcc8730043f021cc0109fd96300427d658c010d794e300435d538c010bd98630042f5618c010f50c630042fa608c0109fd9530042bf644c010af19130042ef624c010bb18930042f7614c010bd185300427e650c0109f594300427c650c010bd98430042f5610c010f50c43004379650c0109e59430043f2610c010be58430043f1610c010de94430043f3410c010fc10430043da310c010fc0c430043d0310c010fcc8430043f0210c0109f597200427f65880109f596200436e5288010db54a20042f66188010bd58620043e421880109fd9520042bf6448010af19120042df6348010b718d20042f76148010bd185200427f65080109f994200427d65080109f19420042be6408010af590200436e5208010db54820042f66108010bd58420043e42108010dd59710042f664c4010bd19310042f663c4010bd18f10042f662c4010bd18b10043f330c4010fc0c310042f56184010dd94610042f96584010de59610042796584010be98e10042f86384010be586100437a5184010fc94610043f34184010fc10610043f33184010fc0c610043f32184010fc086100427f6544010afd9110042bc6444010b7d8d10042dc6344010bbd8910042ec6244010bdd95100437765440109dd9510043b76444010bd99110042f46444010ed19110042b46444010f5d8d10042f66344010bd18d10043d46344010b518d10043e76244010bd98910042f46244010f918910042e46244010bdd8110043765044010fccc110043f03044010bed95100437b65440109ed9510043bb6444010ee19110043db6344010be98d10042f86344010f618d10042d86344010fad8910043e86244010bed8510043f36144010de94510043f25144010fccc510043f03144010
  | 1 => 0x427d6154810dd185520427f60548109f58152042be6414810af59052042de6314810b758c520436d52148109f990520433e64148108f990520427d6414810cf590520423d64148109f98c520435e63148109798c520427d6314810d758c520425d63148109f988520436e62148109f984520437661148109f980520437a60148109fd97420427e65d08109f597420427c65d0810cf953420433d54d0810bd98742042f561d08109fd96420427e65908109f596420427c6590810db94a420436d5290810bd98642042f561908109fd95420427e65508109f595420427c6550810cf951420433d5450810db949420436d5250810bdd8542042f46150810bed8142042f860508109fd94420427e65108109f594420427c6510810eb508420427f65cc8109f997320427d65cc8109f197320435e53cc810d754f320436f52cc810db14b32042f661cc810bd587320427f658c8109f996320427d658c8109f19632042be648c810af592320436e528c810db54a32042f6618c810bd58632042fa608c810be582320427f654c8109f995320427d654c8109f195320435e534c810d754d320436e524c810db54932042f7614c810bd18532042fb604c810be181320427f650c8109f994320427d650c8109f194320436f520c810db148320427e64944109f592510427d63944109f98a510427d62944109f59741042ee62d0410bb58b41042f565d0410dd597410437754d0410dd55341042f663d0410bd98b41043e662d0410b998b41043e562d0410bd583410427f65904109f596410433e5490410cf55241042f66190410be98241042f960904109fd95410427f65104109f594410433e5410410cf55041043b54110410be98041042f96010410dd59441042756510410bd99041043b66410410ddd5041043b65410410dd55041043b55410410bd98c41043b64310410ed10c41042f66210410edd0841043b54210410fc98041042f56010410fc580410427d65cc410bd597310437565cc410bd99331042f464cc410ddd4f310437553cc410bd98b31043f360cc410bd58331043f060cc4109fd96310427d658c410d794e310435d538c410bd98631042fa608c410be582310427f654c410afd9131042bc644c410bbd8931042ec624c410bed81310427f650c4109f594310435e530c410d754c31043d5310c410be98031042f9600c410dd5943104275650c410bd99031042f4640c410bd98c31043d6630c410ddd4c31043d6530c410dd54c31043d5530c410d554c31042f6620c410fc98031042f5600c410fc580310427d65c8410af99321042bd64c8410bd597210437565c8410bd99321043b664c8410ad99321043b564c8410bd19321042f663c8410bd18f210437752c8410dd54b21042f560c84109fd96210427d6588410db94a210436d5288410bd98
  | 2 => 0x5388110d714e204436f5288110db14a204427f65481109f595204427c6548110afd9120442bc6448110cfd51204433c5448110b7d8d20442dc6348110d7d4d204435c5348110dbd49204436c5248110bdd8520442f461481109f99420442be6408110af590204433f5408110cf150204435f5308110d714c204436f5208110db148204433f54c4110cf153104435f53c4110d714f104436f52c4110db14b10443bb54c4110ee15310443db53c4110de94f104437853c4110f614f104435853c4110fad4b10443e852c4110cfd52104433c5484110d7d4e104435c5384110dbd4a104436c5284110edd5210443765484110dd15210443b45484110cd15210443d75384110dd94e10443745384110f514e10443545384110f9d4a10443765284110dd14a10443e45284110d914a10443f350841109f98f540427d63d50109f98b540427d62d50109f987540437661d50109f983540437a60d50109f596540433f54950109f98e540427d63950109f98a540427d6295010cfd91540427f63550109f18d540427f62550109f189540427f61550109f58554043746155010cf55054042de6315010b758c54042ee6215010bb588540427e6415010cf990540427e6315010d798c540425e63150109f58c540435d63150109758c540427e6215010db988540426e62150109f588540436d62150109b588540427e6115010dd984540427e6015010de980540427e64d4c109f593530427e62d4c109f58b530437661d4c10de983530427d6594c10d7d4e530427e6494c109f592530427e6294c109f58a53042bf6454c10af19153042ef6254c10bb189530427f6454c10cfd91530423f6454c109f191530433c6454c108f191530435f6354c109fd89530436f6254c109bd89530427c6254c10db189530426c6254c109fd85530427d6154c10dd18553043786054c10af99053042bd6414c10d754c53042ee6214c10bb588530427e6214c10db988530426e6214c109f588530436d6214c109b588530427e6114c10dd984530427e6014c10de980530427f65d0c109f997430427d65d0c109f197430433e54d0c10cf55343042ee62d0c10bb58b43042f661d0c10bd58743042fa60d0c10be583430427f6590c109f996430427d6590c10cfd52430433c5490c10d794e430435d5390c10bd98643042f56190c109fd95430427e6550c109f595430427c6550c10cf951430433d5450c10d794d430435d5350c10bdd8543042f46150c10bed8143042f86050c109fd94430427e6510c109f594430433f5410c10cf150430427e64d48109f593520427e63d48109f58f520427e61d4810dd987520427e60d4810de983520427d6594810dbd4a520427e64948109f592520427e63948109f58e520427f64548109f191520427f63548109f18d520436f62548109fd85520
  | 3 => 0x910d7d4f324435c53cc910dbd4b324436c52cc9109fd96324427e658c9109f596324427c658c910af99232442bd648c910cfd52324433c548c910d7d4e324435c538c910dbd4a324436c528c9109fd95324427e654c9109f595324427c654c910cfd51324433c544c910d7d4d324435c534c910dbd49324436c524c9109fd94324427e650c9109f594324427c650c910cfd50324433c540c910d7d4c324435c530c910dbd48324436c520c910bd98432442f5610c9109f997414433f54d0510cf153414435f53d0510d714f41442ee62d0510bb58b414436f52d0510db14b41442fa60d0510be583414427e6590510cfd52414433c5490510d7d4e414435c5390510dbd4a414436c52905109f195414433f5450510cf151414435f5350510d714d414436f5250510db14941442fb6050510be181414427e6510510cfd50414433c5410510d7d4c414435c5310510dbd48414436c5210510cfd53314433c54cc510d7d4f314435c53cc510dbd4b314436c52cc510be98331442f960cc5109f996314433f548c510cf152314435f538c510d714e314436f528c510db14a31442bf644c510af191314433f544c510cf151314435f534c510d714d31442ef624c510bb189314436f524c510db14931442fb604c510be181314427e650c510cfd50314433c540c510d7d4c314436f520c510db14831443d5310c5109f99721442be64c8510af593214433f54c8510cf153214435f53c8510d714f214436f52c8510db14b21442fa60c8510be583214427e6588510cfd52214433c5488510d7d4e214435c5388510dbd4a214436c52885109f195214433f5448510cf151214435f5348510d714d214436f5248510db14921442fb6048510be181214427e6508510cfd50214433c5408510d7d4c214435c5308510dbd48214436c52085109f997404433f54d0110cf153404435f53d0110d714f404436f52d0110db14b40442f661d0110bd587404427e6590110cfd52404433c5490110d7d4e404435c5390110dbd4a404436c52901109fd95404427d65501109f195404433f5450110cf15140442df6350110b718d404435f5350110d714d40442ef6250110bb189404436f5250110db14940442f76150110bd185404427e6510110cfd50404433c5410110d7d4c404435c5310110bb98840442ed6210110dbd48404436c52101109f997304433f54cc110cf153304435f53cc110d714f304436f52cc110db14b30442f661cc110bd587304433f548c110cf152304435f538c110d714e304436f528c110db14a304427d654c1109f19530442ef624c110bb189304436f524c110db14930442f7614c110bd185304427e65c8110cfd53204433c54c8110d7d4f204435c53c8110dbd4b204436c52c8110bd98720442f561c81109f996204433f5488110cf152204435f
  | 4 => 0xfd96434427e6590d109f596434427c6590d10cfd52434433c5490d10d7d4e434435c5390d109fd95434427e6550d109f195434433f5450d10cf151434435f5350d10d714d434427f6510d109f994434427d6510d109f194434433f5410d10cf150434435f5310d10d714c43442f66110d10bd584434433f54d4910cf153524435f53d4910d714f524427e64d49109f593524427e63d49109f58f524436f54d4910ebd53524432f54d4910db953524436d54d4910db15352443ac54d4910cb153524436f53d4910f3d4f524434f53d4910db94f524436d53d4910db14f52443cc53d4910d314f524436f64d4910db993524436d64d4910db193524436f63d4910db98f524436d63d4910db18f524436f43d4910db90f524436d43d4910db10f524436f61d4910db587524436f60d4910db58352442be6494910af592524433f5494910cf15252442de6394910b758e524435f5394910d714e524436f52949109f992524433e64949108f992524427d6494910cf592524423d64949109f98e524435e63949109798e524427d6394910d758e524425d63949109f98a524426e62949109f586524437561949109f58252443796094910afd9152442bc6454910cfd51524433c5454910b7d8d52442dc6354910d7d4d524435c53549109fd91524433f64549108fd91524427c6454910cf191524423c64549109fd8d524435f635491097d8d524427c6354910d718d524425c6354910dbd89524427f6154910ddd85524427761549109fd81524437b60549109f994524433f5414910cf150524435f5314910d714c524436d52149109f990524427d64149109f98c524427d6314910db988524427e61149109f184524427e60149109f18052442ee6514910db994524426e6514910dbd5052443af5414910cbd50524436e5414910db550524436c5414910eb150524432c5414910dbd4c52443cf5314910d3d4c524436e5314910db54c524436c5314910f314c524434c5314910dbd90524436e6414910db590524436c6414910dbd8c524436e6314910db58c524436c6314910dbd0c524436e4314910db50c524436c4314910dbd84524436d6114910dbd80524436d6014910db440524427f65d09109f997424427d65d09109f197424433f54d0910cf153424435f53d0910d714f424436f52d0910db14b424427f65909109f996424427d65909109f196424433f5490910cf152424435f5390910d714e424436f5290910db14a424427f65509109f995424427d65509109f195424433f5450910cf151424435f5350910d714d424436f5250910db149424427f65109109f994424427d65109109f194424433f5410910cf150424435f5310910d714c424436f5210910db14842443ad42109109fd97324427e65cc9109f597324427c65cc910cfd53324433c54cc
  | 5 => 0x20842bf6448210af19120842df6348210b718d20842f76148210bd18520842be6408210af590208436e5208210db54820842f66108210bd58420843e42108210bd597108437565c4210bd99310842f464c4210bd98f10842f463c4210bd98b10842f462c4210be597108437965c4210de94f108427e63d51109f58f544427e62d51109f58b544433f63d5110cf98f544433d63d5110cf18f544433f62d5110cf98b544433d62d5110cf18b544433f61d5110cf587544433f60d5110cf583544433f5495110b798e54442dd6395110bb98a54442ed62951109f992544423e64951109f98e544435e63951109798e544427d6395110d758e544425d63951109f98a544436e62951109b98a544427d6295110db58a544426d62951109f586544437561951109f58254443796095110b7d8d54442dc6355110bbd8954442ec6255110cfd91544427f6355110d7d8d544425f63551109f18d544435c63551109718d544427f6255110dbd89544426f62551109f189544436c62551109b189544427f6155110ddd85544427761551109fd81544437b60551109f994544433d5415110cf990544427e63151109f58c544427e62151109f588544427e61151109f18454442be6515110cf994544423e6515110cfd8c544433e6315110cf58c544433c6315110cfd88544433e6215110cf588544433c6215110cfd84544433d6115110cfd80544433d6015110cf440544433f54d4d10cf153534427e64d4d109f593534427e62d4d109f58b534435f54d4d10e7d53534431f54d4d10d7953534435d54d4d10d7153534439c54d4d10c7153534435f64d4d10d7993534435d64d4d10d7193534435f62d4d10d798b534435d62d4d10d718b534435f61d4d10d7587534435f60d4d10d758353442be6494d10af592534433f5494d10cf152534435f5394d10bb98a53442ed6294d109f992534433e6494d108f992534427d6494d10cf592534423d6494d109f98a534436e6294d109b98a534427d6294d10db58a534426d6294d10dd58653443796094d10afd9153442bc6454d10cfd51534433c5454d10bbd8953442ec6254d109fd89534436f6254d109bd89534427c6254d10db189534426c6254d10ddd85534427f6054d10ded81534427b6054d109f994534433f5414d10cf150534435d5314d109f990534427d6414d10d798c534427e6214d109f588534427c6114d10b7994534435e6514d1097994534435f5414d10e7d50534431f5414d10d7950534435d5414d10d7150534439c5414d10c7150534435f6414d10d7990534435d6414d10d7190534435f6214d10d7988534435d6214d10d7188534435f6114d10d7d80534435d6014d10d7440534427e65d0d109f597434427c65d0d10cfd53434433c54d0d10d7d4f434435c53d0d10bb98b43442ed62d0d109
  | 6 => 0x33e6414a108f990528427d6414a10cf590528423d6414a109f98c528427d6314a10db98852843756114a10de980528427f65d0a109f997428427d65d0a109f197428433e54d0a10cf55342842f661d0a10bd587428427f6590a109f996428427d6590a109f196428436e5290a10db54a42842f66190a10bd586428427f6550a109f995428427d6550a109f195428433e5450a10cf551428436e5250a10db54942842f76150a10bd185428427f6510a109f994428427d6510a109f19442843ad4210a109fd97328427e65cca109f597328436e52cca10db54b32842f661cca10bd587328427f658ca109f996328427d658ca109f19632842be648ca10af59232842f6618ca10bd586328427f654ca109f995328427d654ca109f19532842f7614ca10bd185328427f650ca109f994328427d650ca10db948328436d520ca10cf953418433d54d0610bb98b41842ed62d0610be98341842f960d0610dd597418437754d0610ed953418437554d0610ed55341842f663d0610bd98b41843e662d0610b998b41843e562d0610fc98341842f560d0610fc583418433f5490610cf152418433e5450610cf55141842fb6050610be181418433f5410610cf15041843b54110610bd59441843756510610ed99041843775410610edd5041843755410610ed15041842f66310610ed90c41843b44310610bd98841843b74210610ed50841842f56010610d794f318435d53cc610be98331842f960cc610bd99331842f464cc610f594f318437553cc610f554f31842f662cc610fc98331842f560cc610fc583318435f538c610afd9131842bc644c610d794d318435d534c610bbd8931842ec624c610bed8131842f8604c610f54c431842f5650c610dd59431842f6640c610bd19031843d6630c610ddd4c31843d7530c610d5d4c3184375530c610f514c31842f6620c610bd58031842be64c8610af593218436e52c8610db54b21842fa60c8610be583218437565c8610bd99321843b664c8610ad99321843b564c8610bd19321842f663c8610bd18f218437752c8610f994b218437552c8610f954b21843f260c8610bd58321843f160c8610dbd4a218436c5288610db949218436d5248610bed8121842f86048610dbd48218436c5208610f948421842f56508610dd59421842f66408610bd19021842f66308610bd18c21843e66208610ddd4821843e75208610dd54821843e45208610f990821843e54208610f9cc821843e43208610bd580218433e5490210cf55240842f66190210bd58640843b44190210b7d8d40842dc6350210bbd8940842ec6250210bdd8540842f46150210cf950408433d5410210bb98840842ed6210210bd98440842f56110210ed10440842f6618c210bd58630843d4318c210db94a208436d5288210bd98620842f56188210f9086
  | 7 => 0x250b10bed8142c42f86050b109fd9442c427e6510b109f59442c427c6510b10cf95042c433d5410b10db94842c436d5210b10eb50842c427f65ccb109f99732c427d65ccb109f19732c436e52ccb10db54b32c427f658cb109f99632c427d658cb10af99232c42bd648cb10d794e32c435d538cb10be98232c42f9608cb109fd9532c427d654cb109f19532c42fb604cb10be18132c427f650cb109f99432c427d650cb109f19432c435e530cb10d754c32c436e520cb10db54832c42f6610cb10bd58432c42ee62d0710bb58b41c433e5490710cf55241c42fa6090710be58241c433e5410710cf55041c42fa6010710be58041c435e538c710d754e31c42fa608c710be58231c42bf644c710af19131c42ef624c710bb18931c42f8604c710d794c31c435d530c710f54c431c42fa600c710be58031c42be64c8710af59321c436e5288710db54a21c42fa6088710be58221c436e5208710db54821c42fa6008710be58021c433e54d0310cf55340c42f661d0310bd58740c433f5490310cf15240c433e5450310cf55140c42df6350310b718d40c42ef6250310bb18940c42f76150310bd18540c433f5410310cf15040c42ee6210310bb58840c42f661cc310bd58730c437965cc310fc98730c42f961cc310fc58730c436e52c8310db54b20c42f661c8310bd58720c436f5288310db14a20c42bf6448310af19120c42df6348310b718d20c436e5248310db54920c42f76148310bd18520c42be6408310af59020c436f5208310db14820c427e63d52109f58f548427e62d52109f58b548437561d5210de983548433f54952109f98e548427d63952109f98a548427d6295210cfd91548427f63552109f18d548427f62552109f18954843776155210cf55054842ee6215210bb588548433e64152109f98c548427d63152109f988548436e62152109b988548427d6215210db588548426d6215210dd584548437a6015210af99353842bd64d4e10bb98b53842ed62d4e109f98b538436e62d4e109b98b538427d62d4e10db58b538426d62d4e10de983538435f5394e109f992538427d6494e109f98a538427d6294e109fd91538427c6454e10d7d8d538427f6254e109f189538435d5314e109fd97438427e65d0e109f59743842ee62d0e10bb58b43842f661d0e10bd587438427f6590e109f996438427d6590e10cf952438433d5490e10bd98643842f56190e109fd95438427d6550e109f19543842f76150e10bd185438427f6510e109f994438427d6510e10cf950438433d5410e109f993528427d64d4a109f98f528427d63d4a10dd587528437a60d4a10dbd4a528427e6494a109f592528427e6394a109f58e528427f6454a109f191528427f6354a109f18d528436f6254a10ddd8552842be6414a10af590528436d5214a109f9905284
  | 8 => 0x20cf55220082ed6288020db94a20083ba5488020ee55220082f96288020de94a20083ea5288020fad0a20083e84288020facca20083e83288020fa88620083e821880209fd9520082bf6448020af191200833e5448020cf55120082df6348020b718d20082f76148020bd18520082ef6548020dbd95200826f6548020ebd9120082ee6448020bb19120083ac6448020ab191200836f5448020eb951200836d5448020eb551200832d5448020f3d8d20082ec6348020f318d20082cc6348020f9d8520082ec6148020f918520082e46148020bbd81200836e5048020bed95200837b65480209ed9520083bb6448020ee19120083ba5448020ee55120083db6348020f618d20082fb6248020fad89200837a5248020fa94920083f36148020fc18520082de63d5310b758f54c42ee62d5310bb58b54c427e63d5310d798f54c425e63d53109f58f54c435d63d53109758f54c427e62d5310db98b54c426e62d53109f58b54c436d62d53109b58b54c437661d5310de58354c433f5495310bb98a54c42ed62953109f98e54c427d63953109f98a54c436e62953109b98a54c427d6295310db58a54c426d6295310cfd9154c427f63553109f18d54c427f62553109f18954c433d5415310cf99054c427e63153109f58c54c427e62153109f58854c43766115310de58054c42be64d4f10af59353c42ee62d4f10bb58b53c435f5394f109f99253c427d6494f109f98a53c427d6294f109fd9153c427c6454f109fd8953c427c6254f10ded8153c435d5314f109f98853c427d6214f10dd98453c43796014f109fd9743c427e65d0f109f59743c435e53d0f10d754f43c42ee62d0f10bb58b43c42fa60d0f10be58343c427f6590f109f99643c427d6590f10cf95243c433d5490f109fd9543c427d6550f109f19543c42fb6050f10be18143c427f6510f109f99443c427d6510f10cf95043c433d5410f10d794c43c435d5310f10bd98443c42f56110f10af99352c42bd64d4b10b798f52c42dd63d4b109f99352c433e64d4b108f99352c427d64d4b10cf59352c423d64d4b109f98f52c435e63d4b109798f52c427d63d4b10d758f52c425d63d4b10dd98752c437960d4b10af99252c42bd6494b10dbd4a52c427e6494b10cf99252c423e6494b109f59252c433d6494b108f59252c427e6394b109f58e52c427f6454b109f19152c427f6354b109f18d52c436f6254b10db54852c427e6414b109f59052c427e6314b109f58c52c436e6214b10dd98452c43796014b109fd9742c427e65d0b109f59742c427c65d0b10cfd5342c433c54d0b10db94b42c436d52d0b109fd9642c427e6590b109f59642c427c6590b10cf95242c433d5490b10dbd4a42c436c5290b109fd9542c427e6550b109f59542c427c6550b10cfd5142c433c5450b10dbd4942c436c5
  | 9 => 0x54c32083cd320c820be98032082f9600c820bb99032082ec640c820dbd5032083ae540c820db55032083ad540c820cb55032082ee630c820f398c32083ce530c820db54c32083cd530c820bb98432083ea600c820bb58032083e9600c820af99351082bd64d4420cf953510833d54d4420cf952510833d5494420ddd46510827e64944209f592510827e63944209f58e510836f3294420db0ca510833e5454420cf551510827f64544209f191510827f63544209f18d51082be6414420af590510833e5414420cf55051082de6314420b758c510837551144209fd97410827e65d04209f597410833e54d0420cf55341082ee62d0420bb58b410827f65904209f996410827d6590420cf952410833d5490420bb98a41082ed6290420ebd0a410827f65504209f595410827c6550420cf951410833d5450420bbd8941082ec6250420bed8141082f860504209fd94410827e65104209f594410833e5410420cf55041083af42104209fd97310827e65cc4209f597310833e54cc420cf553310835e53cc420d754f31082ee62cc420bb58b310827f658c4209f996310827d658c420cf952310833d548c420bb98a31082ed628c420dd9463108375518c4209fd95310827d654c4209f19531082bf644c420af191310833e544c420cf551310835e534c420d754d31082ef624c420bb1893108376514c420dd54531082fb604c420be181310827f650c4209f994310827d650c420cf950310833d540c420f54c431082be64c8420af593210833e54c8420cf553210837651c8420dd54721082fa60c8420be583210827d6588420cf952210833d5488420bb596210836d6588420bb99221082ec6488420dbd5221083ae5488420db55221083ad5488420cb55221082ee6388420bb18e210836e5388420bb986210836d5188420bb582210827f6548420cf951210833d5448420cf950210833d5408420dd94421083755108420f948421082fa6008420be58021082ee6408420bb190210836f5408420eb950210836d5408420eb550210832d5408420bb98c21082ec6308420db94c21082ee6108420f998421083e65108420db54421083e55108420fa98021082ed6008420fa580210827e64940209f592500836f4294020db10a500836f3294020db0ca500836e2194020db086500827d65d0020cf953400833d54d0020ebd0b400827f65900209f596400833e5490020cf55240082ee6290020bb58a40083ac42900209fd95400833e5450020cf55140082df6350020b718d40082ef6250020bb18940083af4250020bdd8540082f461500209f994400827d65100209f19440082ee6210020bb58840083ac4210020cf953200833d54c8020bb99320082ec64c8020dbd5320083ae54c8020db55320083ad54c8020cb55320082ee63c8020bb987200833e54880
  | 10 => 0x483f351c8120fc147204833f5488120cf152204835f5388120d714e20483775188120dd14620482ef6488120bb59220483af5488120db952204836c5488120eb152204832c5488120f3d4e204836c5388120f314e204834c5388120f9d46204836c5188120f914620483645188120fad42204827e63d50209f58f540836e62d50209f987540827d61d5020de983540827d6595020cfd52540827e63950209f58e540827e61950209f586540823d6595020eb18a540833f6395020cf98e540833d6395020cf18e540833e6295020cf18a540833f6195020cf986540833d6195020cf186540833e6095020cf182540833f64550209fd8d540827c63550209fd89540827d6255020db189540827f61550209f185540833f6555020eb189540833f6355020cf98d540833d6355020cf18d540833e6255020cf189540832c6255020cfd85540833e6155020cf585540833c6155020cf981540833c6055020cf08154082be6415020cf550540827e6215020db988540826e62150209f984540827d61150209f980540837a6015020af99353082bd64d4c20cf953530833d54d4c20cf952530833d5494c20d7d4e530827e6494c209f592530827e6194c209f586530833e5454c20cf551530827f6454c209f191530827f6154c209f18553082be6414c20af590530833e5414c20cf550530835d5314c20bd98453082f56114c209fd97430827e65d0c209f597430833e54d0c20cf55343082ee62d0c20bb58b430827f6590c209f996430827d6590c20cf952430833d5490c20bb98a43082ed6290c209fd95430827d6550c209f195430833e5450c20cf55143082ef6250c20bb18943082fb6050c20be181430827f6510c209f994430827d6510c20cf950430833d5410c209f592520827d65d0820cf953420833d54d0820bb597420836d65d08209b597420836f54d0820eb953420836d54d0820eb553420832d54d0820bb98f42083ae43d0820eb10f42082ee61d0820bb583420827f65908209f596420833e5490820cf55242082ee6290820db94a42082fa6090820be582420827f6550820cf951420833d5450820db949420827f65108209f594420833e5410820cf55042083ad4210820be98042082f96010820db594420826d6510820bb99042083ae6410820dbd5042083ae5410820db55042083ad5410820cb55042082ee6310820bb98442083ea6010820bb58042083e960108209f597320833e54cc820cf55332082ed65cc820db59732082ee64cc820bb193320836f54cc820eb953320836d54cc820eb553320832d54cc820db54f32082ee61cc820bb58332082be648c820af592320833e548c820cf552320835e538c820d754e32082ee628c820be98232082f9608c8209fd95320833e544c820cf551320833e540c820cf550320835e530c820d7
  | 11 => 0xdf6354520b718d514835f5354520d714d514833f5414520cf150514835f5314520d714c514837551145209f990514827d64145209f98c514827d6314520db908514836d4214520bd99451483766514520ddd5051483b75414520cdd5051483765414520dd55051483745414520ed15051483345414520ddd4c51483d75314520d5d4c51483765314520dd54c51483745314520f514c51483545314520f990851483e54214520ddd9051483766414520dd59051483746414520ddd8c51483766314520dd58c51483746314520ddd0c51483764314520dd50c51483744314520ddd8851483774214520dd90851483664214520dd50851483654214520dd10851483773214520dd8c851483753214520dd0c851483776014520dd580514837520145209f997414827d65d05209f197414833f54d0520cf153414835f53d0520d714f41482ee62d0520bb58b414837751d0520dd147414827e65905209f596414827c6590520cfd52414833c5490520d7d4e414835c5390520eb50a41483775190520dd146414827f65505209f995414827c6550520cfd51414833c5450520d7d4d414835c5350520ddd45414837451505209f994414827d65105209f194414833f5410520cf150414835f5310520d714c41482ee6210520bb58841483ad4210520ddd44414837451105209f997314827d65cc5209f197314833f54cc520cf153314835f53cc520d714f314837751cc520dd147314827e658c5209f596314827c658c520cfd52314833c548c520d7d4e314835c538c520ddd463148374518c5209fd95314827e654c5209f19531482bf644c520af191314833f544c520cf151314835f534c520d714d31482ef624c520bb1893148377514c520dd14531482fb604c520be181314827e650c5209f594314827c650c520cfd50314833c540c520d7d4c314835c530c520bb98831482ed620c520ddd443148374510c520f54c4314827e65c8520af99321482bd64c8520cfd53214833c54c8520d7d4f214835c53c8520dd147214833f5488520cf152214835f5388520d714e21483775188520dd14621482fa6088520be582214833f5448520cf151214835f5348520d714d21483775148520dd14521482fb6048520be181214827e6508520cfd50214833c5408520d7d4c214835c5308520ddd44214827e65d0120cfd53404833c54d0120d7d4f404835c53d0120bb98b40482ed62d0120eb50b404837751d0120dd147404833f5490120cf152404835f5390120d714e40483ae4290120ddd46404837451901209f595404827c6550120bbd8940482ec6250120eb50940482f76150120bd18540483775150120dd145404833f54c8120cf153204835f53c8120d714f204837751c8120dd14720483bb54c8120ee15320483db53c8120f614f20483ea42c8120fa50b2
  | 12 => 0xd4d20d7987534835d61d4d20d7187534835f60d4d20d758353482be6494d20af592534833f5494d20cf152534835f5394d20bd98653482f56194d20afd9153482bc6454d20cfd51534833c5454d20bdd8553482f46154d20cfd50534833c5414d20d754c534827e6414d209f590534827e6114d209f58453482de6514d20d7994534835f5414d20e7d50534831f5414d20d7950534835d5414d20d7150534839c5414d20c7150534835f6414d20d7990534835d6414d20d7190534835f6214d20d7d84534835e6114d20d7584534835c6114d20d7d80534835d6014d20d7480534827e65d0d209f597434827c65d0d20cfd53434833c54d0d20d7d4f434835c53d0d20bb98b43482ed62d0d209f996434827d6590d209f196434833f5490d20cf152434835f5390d20d714e434827f6550d209f995434827c6550d20cfd51434833c5450d20d7d4d434835c5350d209f994434827d6510d209f194434833f5410d20cf150434835f5310d20d714c43482ee6210d20bb588434833f54d0920cf153424835f53d0920d714f42482fa60d0920be583424827e6590920cfd52424833c5490920d7d4e424835c5390920bb996424836e65909209b99642482ed6490920ebd52424836e5490920db15242483ac5490920cb15242483cf5390920db14e42483cc5390920d314e42482ee6090920cfd51424833c5450920d7d4d424835c5350920bed8142482f86050920ebd9142483af5450920db951424836c5450920eb151424832c5450920f3d4d424836c5350920f314d424834c5350920eb90d42483ac4350920fad8142482ec6050920fa181424827e6510920cfd50424835f5310920d714c42482ee6210920eb508424833f54cc920cf153324835f53cc920d714f32482fa60cc920be583324827e658c920af99232482bd648c920cfd52324833c548c920d714e324833f544c920cf151324835f534c920d714d32482fb604c920be181324827e650c920cfd50324833c540c920d7d4c324833f54d4520cf153514835f53d4520d714f514827e64d45209f593514827e63d45209f58f514837754d4520edd53514833754d4520dd953514837554d4520dd15351483b454d4520cd153514837753d4520f5d4f514835753d4520dd94f514837553d4520dd14f51483d453d4520d514f51483e642d4520f950b514837764d4520dd993514837564d4520dd193514837763d4520dd98f514837563d4520dd18f514837743d4520dd90f514837543d4520dd10f514837762d4520ddd0b514837642d4520dd50b514837442d4520ddccb514837632d4520dd4cb514837432d4520ddd83514837560d4520af99251482bd6494520cfd52514833c5494520b798e51482dd6394520d7d4e514835c5394520ddd4651482bf6454520af191514833f5454520cf15151482
  | 13 => 0xbb190328836d540ca20f398c32883cf530ca20db54c32883cc530ca20bb98432882ed600ca20ddd46518827e64946209f592518827e63946209f58e518836f3294620db0ca51882bf6454620af191518827f6454620cfd91518823f64546209f191518833c64546208f191518827f63546209f18d518837551146209fd97418827e65d06209f59741882ee62d0620bb58b418827f65906209f996418827d6590620cfd5241882ee6290620bb58a41883af42906209fd95418827d65506209f19541882ef6250620bb189418827f65106209f994418827d6510620cfd5041883af42106209fd97318827e65cc6209f59731882ee62cc620bb58b318827f658c6209f996318827d658c620bb98a31882ed628c6209fd95318827d654c6209f19531882bf644c620af19131882ef624c620bb18931882fb604c620be181318827f650c6209f994318827d650c620f54c431882be64c8620af59321883765188620dd54621882fa6088620be58221882ee6488620bb192218836f5488620db55221882ee6388620bb18e218836e5388620f9946218836d5188620f954621883ea6088620bb58221883e96088620dd94521883755148620bed8121882f86048620f948421882ed6508620db59421882ee6408620bb190218836f5408620db55021882ee6308620bb18c218836e5308620f998421883e75108620db54421883e45108620bb58021883af42d0220bb98a40882ed6290220eb10a40882ed65c8220db59720882ee64c8220bb193208836f54c8220db55320882ee63c8220bb98720882f965c8220de597208827e63d51209f58f544827e61d51209f58754483af62d5120cfd8f544833e63d5120cf58f544833c63d5120cfd8b544833d62d5120cfd87544833e61d5120cf587544833c61d5120cfd83544833d60d5120cfd5254482de6395120b758e54482f66195120bd586544827e6395120d798e544825e63951209f58e544835d63951209758e544836d62951209f986544837661951209d986544827d6195120dd58654482756195120de58254482df6355120b718d54482f76155120bd185544836f62551209fd85544837761551209dd85544827c6155120dd185544827461551209fd81544837b60551209f994544833d5415120cf990544827e63151209f58c544827c62151209f984544827d6115120af994544833e65151208f99454483ad6215120cfd8c544833e6315120cf58c544833c6315120cfd88544833f6115120cf984544833d6115120cf184544833f6015120cf580544833d2015120cfd53534833c54d4d209f993534827d64d4d209f987534827d61d4d20d7d53534839f54d4d20c7d53534835e54d4d20d7553534835c54d4d20e7153534831c54d4d20d7d93534835e64d4d20d7593534835c64d4d20d7d8b534835f61
  | 14 => 0x9542c836f6550b20ebd9142c83af5450b20db95142c836c5450b20eb15142c832c5450b20db94d42c83ae4350b20eb10d42c82ec6050b20cf95042c833d5410b20eb50842c82fa6010b20be58042c82be648cb20af59232c835e538cb20d754e32c82fa608cb20be58232c835e530cb20d754c32c82fa600cb20be58032c82be64d4720af59351c82de63d4720b758f51c837751947209f99251c827d64947209f98e51c827d6394720db90a51c836d42947209fd9151c827c64547209fd8d51c827c6354720dd54451c827f65d07209f99741c827d65d0720bb98b41c82ed62d0720dd94741c837551d07209fd9641c827e65907209f59641c833e5490720cf55241c83ad42907209fd9541c827d65507209f19541c82fb6050720be18141c827f65107209f99441c827d6510720cf95041c833d5410720bb98841c82ed6210720eb50841c83765110720dd54441c827f65cc7209f99731c827d65cc720dd94731c837551cc7209fd9631c827e658c7209f59631c835e538c720d754e31c827f654c7209f59531c827c654c720afd9131c82bc644c720bbd8931c82ec624c720bed8131c82f8604c7209fd9431c827e650c7209f59431c835e530c720d754c31c82ee620c720bb58831c8376510c720dd54431c83d5310c720af99321c82bd64c8720dd94721c837551c8720be98321c82f960c8720dd94421c83755108720be98021c82f96008720bb98b40c82ed62d0320eb50b40c827e61d52209f587548837a60d5220cfd52548827e63952209f58e548827e61952209f586548833f64552209fd8d548827c63552209fd85548827c6155220cf550548835f5394e209f992538827d6494e209f986538827d6194e20afd9153882bc6454e209fd91538833f6454e208fd91538827c6454e20cf191538823c6454e209fd85538827c6154e20d754c538827f65d0e209f997438827d65d0e20bb98b43882ed62d0e209fd96438827e6590e209f59643882ee6290e20bb58a438827f6550e209f595438827c6550e20bbd8943882ec6250e209fd94438827e6510e209f594438833e54d0a20cf55342882fa60d0a20be58342883ae54d0a20db55342883ad54d0a20bb98f42883ae43d0a20eb10f42882ee61d0a20fa98342882ed60d0a20fa583428833f5490a20cf951428833d5450a20bed8142882f86050a20eb50842882ed6510a20db59442883ae6410a20dbd5042883af5410a20cbd50428836d5410a20eb15042882ee6310a20bb98442882ed6010a20d794f328835d53cca20be98332882f960cca20bb99332882ec64cca20db55332883ce53cca20db54f32883cd53cca20bb98732883ea60cca20bb58332883e960cca20af99232882bd648ca20d794d328835d534ca20bed8132882f8604ca20f34c832882ed650ca20db59432882ee640ca2
  | 15 => 0x86ef640c821bb590320876f540c821db55032086ee630c821f398c320876f530c821f394c320876d530c821f354c320874d530c821f998432086ed610c821f958432086e5610c821bb980320867e64944219f592510867e63944219f58e510876e4294421db50a510876f3294421db0ca510867d65d0421bb98b41086ed62d04219fd96410867d6590421cf952410873d5490421bb98a41086ed6290421eb50a410867f65504219fd94410867e65104219f594410867c6510421cf950410873d5410421bb98841086ed6210421eb50841087b541104219f597310867f658c4219f596310875e538c421d754e31086ee628c421bb58a310867f654c421afd9131086bc644c421bbd8931086ec624c421bed8131086f8604c4219fd94310867e650c4219f594310867c650c421d794c310875d530c421bb98831086ed620c421f54c431086be64c8421af59321086ef64c8421eb99321086ed64c8421eb59321086ad64c8421bb98f21086ec63c8421bb98321086ed6288421db94a21086f56288421dd94a21087e65288421f990a21087e54288421f9cca21087e43288421bd982210867f6548421bbd95210876f65484219bd9521086ef6448421bb59121086ee6348421bb18d21086ef6148421db94521087e74148421f910521087e63148421f94c521086ec6048421bdd95210877765484219dd9521086f76248421f9d8921087765248421f994921087e74248421f910921087e63248421f94c921086f46048421ded42500867e64940219f592500867e63940219f58e500876f3294021db0ca50086bf6454021af19150086df6354021b718d500867f6454021cfd91500863f64540219f191500873c64540218f191500867f6354021d7d8d500865f63540219f18d500875c63540219718d500876e4254021db50950086be6414021af59050086de6314021b758c50087795014021b798f54c82dd63d5320bd98754c82f561d5320cfd5254c827e63953209f58e54c827e61953209f58654c827f63553209f18d54c827f61553209f18554c833d5415320db98854c827e61153209f58454c83796015320af99353c82bd64d4f20bd98753c82f561d4f20d7d4e53c827e6494f209f59253c827e6194f209f58653c827f6454f209f19153c827f6154f209f18553c835d5314f209fd9743c827e65d0f209f59743c835e53d0f20d754f43c82ee62d0f20bb58b43c827f6590f209f99643c827d6590f20cf95243c833d5490f209fd9543c827d6550f209f19543c82fb6050f20be18143c827f6510f209f99443c827d6510f20cf95043c833d5410f20d794c43c835d5310f20bb98843c82ed6210f20cf95242c833d5490b20be98242c82f96090b20db95242c83ae5490b20eb55242c836c5490b20db94e42c82ee6090b20fa98242c83e96090b20bbd
  | 16 => 0x5310c521af99321486bd64c8521ed99321487b564c8521dbd52214876d5488521db94e214876c5388521f9d46214867e64d41219f593504867e63d41219f58f504877b5094121afd9150486bc6454121b7d8d50486dc6354121de540504867e64141219f590504867e63141219f58c50487772114121db88450486de63d5021b758f540867e63d5021d798f540865e63d50219f58f540875d63d50219758f540867e62d5021db98b540867e61d5021dd987540867e60d50219f583540867d6595021cfd52540867e63950219f58e540876e62950219f982540867d6095021cfd91540867f63550219f18d540867f60550219f181540873d54150219f990540873e64150219f98c540867d63150219f988540876e62150219f984540877661150219f980540867d6015021af99353086bd64d4c219f993530873e64d4c218f993530867d64d4c21cf593530863d64d4c219f98b530876e62d4c219f987530877661d4c219f983530867d60d4c219f596530875f5394c219f992530867d6494c219f982530867d6094c219fd91530867c6454c21d7d8d530876c6254c219fd81530867c6054c21d754c530867e6414c219f590530867e6314c21d798c530867e6214c21db988530867e6114c21dd984530867e6014c219f580530867f65d0c219f997430867d65d0c219f197430875e53d0c21d754f43086ee62d0c21bb58b430867f6590c219f996430867d6590c219f196430873e5490c21cf552430867f6550c219f995430867d6550c219f19543086ef6250c21bb18943086f76150c21bd185430867e6510c219f594430867c6510c21bb98843086ed6210c21bd98443086f56110c219f992520873e64948218f992520867d6494821cf592520863d64948219f98e520867d63948219f597420873f54d0821cf153420867f65908219f596420873e5490821cf55242086f66190821bd586420876d65908219b59642086ed6490821db95242087ae5490821eb552420876c5490821bb98e420876e5390821db14e42087e66190821bb58642087e56190821b958642086ee60908219fd95420873f5450821cf15142086ef6550821dbd9542087af6450821ebd51420876e5450821db15142087ac5450821cb15142086ec6350821db94d420876c5350821eb90d42087ac4350821bbd8542086ec60508219fd94420867d6510821cf950420873d5410821bb98842087ad4210821bd98442086f561108219f59732086ed65cc821db59732086ef64cc821bb593320876f54cc821db553320876f53cc821db54f32086ed61cc821bb983320867f658c8219f59632086be648c821af592320875e538c821d754e32086ee628c821bd98632086f5618c8219fd95320867f650c8219f594320875e530c821d754c32086f6610c821bd584320876d650c8219b59432
  | 17 => 0xc621bbd8931886ec624c621bed8131886f8604c621d794c318875d530c621bb98831886ed620c621f54c431886be64c8621af59321886ed65c8621db59721886ef64c8621eb99321886ed64c8621eb59321886ad64c8621bb98f21886ec63c8621bb98321886f565c8621dd59721887b664c8621ed59321886be64d4221af59350886de63d4221b758f508877b50942219f992508867d64942219f98e508867d6394221dbcca508876c3294221ddc86508867f64542219f191508867f63542219f18d508876e4254221db509508877950142219f98f544867d63d51219f983544867d60d5121cfd52544867e64951219f98e544867d63951219f58a544876d62951219b58a544867d6195121dd586544867e60951219f58254486df6355121b718d54486fb6055121be181544873f64551219fd8d544875f635512197d8d544867c6355121d718d544865c63551219fd89544876f62551219fd85544877761551219fd81544877b60551219ed81544867c6055121de181544867860551219f994544873d5415121cf990544867e63151219f58c544867e60151219f580544867e64d4d219f593534867e60d4d219f583534875f5394d219f992534867d6494d219f98e534867d6294d21db58a534867d6194d21dd586534867e6094d219f58253486bf6454d21af19153486fb6054d21be181534867f6454d21cfd91534863f6454d219f191534873c6454d218f191534875f6354d219fd89534876f6254d219bd89534867f6154d21ddd85534867f6054d21ded81534867b6054d219f18153487786054d219e181534867e6514d21d754c534867e6414d219f590534875e6314d219f980534867d6014d219fd97434867e65d0d219f597434867c65d0d21d7d4f434875c53d0d21bb98b43486ed62d0d219fd96434867e6590d219f596434867c6590d21cfd52434873c5490d21bb98a43486ed6290d21bd98643486f56190d219f995434867d6550d219f195434867e65d0921cfd53424873c54d0921bd98742486f561d09219f996424867c6550921cfd51424873c5450921bdd8542486f461509219f99442487ad42109219f997324875f53cc921d714f32486f661cc921bd587324867e658c921af99232486bd648c9219f195324875f534c921d714d32486f7614c921bd185324867e650c921f34c8324867e65d0521cfd53414873c54d0521bb98b41486ed62d05219f996414873e5490521cf552414867f65505219f595414867c6550521cfd51414873c5450521bbd8941486ec62505219f994414873e5410521cf550414867e65cc521d7d4f314875c53cc521bb98b31486ed62cc5219f996314867f654c5219f595314867c654c521afd9131486bc644c521d7d4d314875c534c521bbd8931486ec624c521bed8131486f8604c5219f99431487d
  | 18 => 0xbbd8941c86ec6250721cf95041c873d5410721ed50441c873e54cc721cf55331c875e53cc721d754f31c86ee62cc721bb58b31c873e548c721cf55231c86bf644c721af19131c873e544c721cf55131c875e534c721d754d31c86ef624c721bb18931c86fb604c721be18131c873e540c721cf55031c87d5310c721af99350c86bd64d4321cf95350c873d54d4321b798f50c86dd63d4321cf95250c873d5494321ded4250c867e64943219f59250c867e63943219f58e50c873e5454321cf55150c867f64543219f19150c867f63543219f18d50c86be6414321af59050c873e5414321cf55050c877950143219f98f548867d63d5221db58b548877661d52219f983548867d60d5221cfd52548867e63952219f58e548876d62952219f982548867d6095221cfd91548867f63552219f18d548867f60552219f181548873d5415221b798c54886dd6315221cf990548867e6315221d798c548865e63152219f58c548875d63152219758c548876d6215221dd984548867e60152219f580548867e64d4e219f593538876d62d4e21dd987538867e60d4e219f583538875f5394e219f992538867d6494e219f982538867d6094e21afd9153886bc6454e219fd91538873f6454e218fd91538867c6454e21cf191538863c6454e21d7d8d538876f6254e219fd81538867c6054e21af99053886bd6414e21d754c538867e6414e21cf990538863e6414e219f590538873d6414e218f590538875e6314e21db58853887766114e219f980538867d6014e219fd97438867e65d0e219f597438867c65d0e21cf953438873d54d0e21bb98b43886ed62d0e219f996438867d6590e219f19643886f66190e21bd586438873e54d0a21cf55342886f661d0a21bd58742886ed6590a21db596428876e5490a21db15242886ee6390a21db94e428876c5390a21bb58642886ee6090a21cf951428873d5450a21bdd8542886f46150a21dbd9542887af6450a21db95142887ae5450a21cb95142887ad5450a21db15142886ec6350a21db94d428876c5350a21eb90d42886ef6150a21f9d8542887e46150a21bb18142887ad4210a21d794f328875d53cca21bd98732886f561cca21db59732886ef64cca21bb593328876f54cca21db553328876f53cca21f394f328876d53cca21f354f32887e661cca21bb58732887e561cca21bb98332886be648ca21af592328875e534ca21d754d32886f7614ca21bd18532886ed650ca21db59432886ef640ca21bb590328876f540ca21db55032887ce630ca21dbd4c328876d530ca21bb58432886ee600ca21bb98b41886ed62d0621cf952418873d5490621bb98a41886ed6290621eb50a418873e5410621cf55041886ee6210621bb58841887ad4210621d794e318875d538c621bb98a31886ed628c621afd9131886bc644
  | 19 => 0xc410c6dd6310431bd58e310c6d5638c431dd94e310c7d6538c431bd982310c67f654c431bbd89310c6ec624c431bed81310c6f8604c431bdd95310c777654c4319dd95310c7b7644c431ed191310c6f7634c431dd94d310c7d6534c431f9d89310c7e4624c431f5cc9310c7d6324c431f54c9310c7d4324c431fcd81310c6f4604c431fc181310c6f0604c431f5d95310c6d7654c431d5d95310c7d7624c431f1d89310c7d6624c431f5589310c7d4624c431f1189310c7d7524c431f5949310c7d5524c431f5149310c7d6424c431f5509310c7d4424c431f5d81310c7d3604c431f5981310c7d5604c431f5181310c6d4604c431f4181310c6d0604c431f54c7500c7d53194031ded42500c67e62940319f58a500c6ef6254031bb189500c7d531540319fd89500c76f62540319bd89500c67c6254031db189500c66c6254031bb988500c6ed6214031f54c4500c77950140319f98f54c867d63d5321db98b54c877561d53219f98354c867d60d5321cfd5254c867e63953219f58e54c867e60953219f58254c873f6395321cf98e54c873d6395321cf18e54c873e6295321cf18a54c873f6195321cf58654c873f6095321cf98254c873d6095321cf18254c873f64553219fd8d54c867c63553219fd8154c867c6055321cfd9554c873f6355321cf98d54c873d6355321cf18d54c873e6255321cf18954c873f6155321cf58554c873f6055321cf98154c873d6055321cf18154c873d5415321cf99054c867e63153219f58c54c876e6215321dd58454c867e60153219f58054c86be64d4f21af59353c873e54d4f21cf55353c86fa60d4f21be58353c867e64d4f21cf99353c863e64d4f219f59353c873d64d4f218f59353c876e62d4f21dd58753c867e60d4f21de98353c867a60d4f219f58353c877960d4f219e58353c873e5494f21cf55253c875f5394f219f99253c867d6494f219f98253c867d6094f21cf95153c873d5454f219fd9153c867c6454f21d7d8d53c867f6054f219f18153c86be6414f21af59053c873e5414f21cf55053c875d5314f219f99053c873e6414f218f99053c867d6414f21cf59053c863d6414f21d798c53c876e6214f21dd58453c867e6014f219f58053c867e65d0f219f59743c867c65d0f21bb98b43c86ed62d0f21cf95342c873d54d0b21cf95242c873d5490b21bd98642c86f56190b21cf95142c873d5450b21cf95042c873d5410b21eb50842c86f66110b21bd58442c873e54ccb21cf55332c86be648cb21af59232c873e548cb21cf55232c875e538cb21d754e32c86f6618cb21bd58632c873e544cb21cf55132c873e540cb21cf55032c875e530cb21d754c32c87cd320cb21bd98432c86f5610cb21cf95341c873d54d0721bb98b41c86ed62d0721cf95241c873d5490721cf95141c873d5450721
  | 20 => 0xc76f64d4931db993524c76d64d4931db193524c76f63d4931dbd87524c76d61d4931dbd83524c76e60d4931db583524c76c60d4931af992524c6bd6494931cfd52524c76f5294931be982524c6f96094931afd91524c6bc6454931cfd51524c6fb6054931be181524c73f5414931db548524c67e64149319f590524c67e60149319f580524c6ee6514931db994524c76f5414931ebd50524c72f5414931db950524c76d5414931db150524c7ac5414931cb150524c76f6414931db990524c76d6414931db190524c76f6314931dbd84524c76d6114931db4c4524c76f6014931db980524c76d6014931db180524c67e65909319f596424c67c6590931cfd52424c73c5490931b798e424c6dd6390931dbd4a424c76c5290931bd986424c6f561909319fd95424c67e65509319f195424c76f5250931db149424c67e65109319f594424c67c6510931dbd48424c76c5210931eb508424c73f54d0531cf153414c6de63d0531b758f414c6ee62d0531bb58b414c76f52d0531db14b414c67e6590531cf152414c76f5290531db14a414c73f5450531cf151414c6df6350531b718d414c76f5250531db149414c67e6510531cfd50414c76f5210531db148414c7b54110531cfd52314c73c548c531dbd4a314c76c528c531e7d52314c79c548c531f3d4a314c7cc528c531f5d46314c76f52d4131db14b504c67e62d41319f58b504c77b52d4131fad4b504c76b52d4131de94b504c77952d4131de14b504c7e852d4131da14b504c7da31d4131ded8b504c77a62d4131de58b504c77862d4131de90b504c77942d4131de10b504c77b61d4131ded07504c77a41d4131de507504c77841d4131de8c7504c6ee6294131bb58a504c76f5294131db14a504c77b5094131bbd89504c6ec6254131dbd49504c76c5254131dbd48504c76c5214131de540504c67e62141319f588504c75e3114131be994504c77a6514131ded48504c7eb5214131dad48504c77a5214131de548504c7785214131fa148504c7685214131f68c4504c77b6214131de988504c7796214131de188504c77a4214131de508504c7784214131ded84504c77b4114131de904504c7794114131de104504c77a3114131d68c4504c7793114131af993520c6bd64d4831af992520c6bd6494831dbd4a520c67e6494831cf992520c63e64948319f592520c73d64948318f592520c67e60948319f582520c67f64548319f191520c67f60548319f181520c76d52148319fd96420c67e65908319f596420c73e5490831cf552420c67f65508319f595420c67c6550831bdd85420c6f461508319fd94420c67e65108319f594420c76e5210831db548420c7ad42108319f597410c6ee62d0431bb58b410c73e5490431cf552410c6de6390431b758e410c67f6550431cf950410c73d5410431b798
  | 21 => 0x53d0841cf94b42107ae52d0841eb54b42107b661d0841af58742107b561d0841ad58742106be60d08419f59642106bd64908419fd9542106bf6550841cfd9542106bc6350841cf94d42107af6250841ebd49421073e5250841eb14942106bf6150841af18142106be6410841db948421076d5210841eb50842106f66110841bd584421067f65cc8419f997321067d65cc841db94b321076d52cc841eb50b321067f658c8419f996321067d658c841af99232106bd648c841d794e321075d538c8419fd95321067d654c8419f19532106bf644c841af19132106f7614c841bd185321067e650c8419f594321076e520c841db54832107ad420c841bd98432106f5610c841cfd0a511073d4294441bb98b41106ed62d0441af98f41107ae62d0441af58b41107ad62d0441ab58b41106be60d0441af592411073e5490441bd59241107765490441ed95241107b74290441ed50a41106f660904419fd9541106bf6550441cfd95411063f6550441af18d41106bf6250441afd85411073e5150441af18141106f76550441ddd9541106776550441bdd9141107b76450441dd95141107b65450441ed90941107b44250441bd181411077b50940419f98e501067d63940419f98a501067d6294041b7d8d50106dc6354041bbd8950106ec62540419fd8d501075f635404197d8d501067c6354041d718d501065c63540419fd89501076f62540419bd89501067c6254041db189501066c6254041cfd09501073d4254041b798c50106dd6314041bb98850106ed6214041de540501073f54952319f98a548c67d62952319f982548c67d60952319fd89548c67c62552319fd81548c67c6055231cf550548c6ee6215231bb588548c76f5294a319f992528c67d6494a319f982528c67d6094a319fd91528c67c6454a319fd81528c67c6054a31af990528c6bd6414a31db548528c67f65d0a319f997428c67d65d0a31cf953428c73d54d0a31bd987428c6f561d0a319fd96428c67e6590a319f596428c76e5290a31db54a428c6f66190a31bd586428c67f6550a319f595428c67c6550a31cf951428c73d5450a31b7d8d428c6dc6350a31db949428c76d5250a319fd94428c67e6510a319f594428c7ad4210a31af992328c6bd648ca31db94a328c76d528ca31bd986328c6f5618ca31db949328c76d524ca31bdd85328c6f4614ca31bb98b418c6ed62d0631cf952418c73d5490631b798e418c6dd6390631cf950418c73d5410631b798c418c6dd6310631ed504418c6f565cc631dd597318c6be64d4231af593508c6ee62d4231bb58b508c77b50942319f992508c67d64942319f98a508c67d6294231ddcc6508c67f64542319f191508c67f62542319f189508c77950142319f993524c67d64d49319f983524c67d60d4931dbd53524c7af54d4931cbd53524
  | 22 => 0x341bb58850d076e5214341db54850d07795014341d7d4e539067e6294e419f58a539067e6094e419f58253906ef6254e41bb189539067f6254e41dbd89539066f6254e419f189539076c6254e419b189539067f6054e419f181539075d5314e41bb98853906ed6214e41dbd4a529067e6394a419f58e529067e6094a419f582529067f6354a419f18d529067f6054a419f18152906de6314a41b758c529076d5214a41af597429073d65d0a41af98f429073e53d0a41cf94b42906bd61d0a41af983429076e5290a41db54a42906f66190a41bd586429076e5250a41db54942906f76150a41bd18542906bc6350a41cf94d42907af6250a41cf94942907ae5250a41cb94942907ad5250a41afd8542907b76150a41ed18542906bc6050a41eb508429067e65cca419f59732907ad42cca41bd98732906f561cca419fd96329067e658ca419f59632906be648ca41af592329076e528ca41db54a32906ee62d0641bb58b41906bd65d0641cf59741906be63d0641eb98b41906bd62d0641eb58b41906ad62d0641af98341906f565d0641dd59741907e662d0641f958b41906de63d4241b758f50906ee62d4241bb58b509077b50942419f98e509067d63942419f98a509067d6294241ddd06509067f63542419f18d509067f62542419f189509073f4254241cf509509077950142419f98b535067d62d4d419f983535067d60d4d41d7d4e53506ef6254d41bb18953506fb6054d41be181535075d5314d419f988535067d6214d419f980535067d6014d419f98f525067d63d49419f983525067d60d4941dbd4a52506df6354941b718d52506fb6054941be181525076d52149419f98c525067d63149419f980525067d60149419f997425076f5290941db14a42506f66190941bd586425076f5250941db14942506f76150941bd185425067e6510941eb508425067e65cc9419f597325067c65cc941af99332506bd64cc941dbd4b325076c52cc941bd98732506f561cc9419f996325067d658c9419f19632506be648c941af592325075f538c941d714e325067e654c9419f19532506ee62d0541bb58b41507e662d0541f958b415073c5390541cfd4a41507b751905419f98f505067d63d41419f98b505067d62d4141ded4250506df6354141b718d50506ef6254141bb189505077950141419f98c505067d63141419f988505067d6214141ddd04505073e4114141db98a541076d6295041bb98b53106ed62d4c41d7d4e531067e6294c419f58a531067e6094c419f582531067f6254c419f189531067f6054c419f181531075d5314c41b798f52106dd63d4841dbd4a521067e63948419f58e521067e60948419f582521067f63548419f18d521067f60548419f181521076d5214841db94b421076d52d0841bd98742106f561d0841af98f421073e
  | 23 => 0xd9845390af56114e42bb5974290b6d65d0a42bb9874290b7751946429f98e5190a7d6394642cfd0a5190a7e60946429f5825190a7f63546429f18d5190a7f60546429f1815190ade6314642b758c5190b755114642b798f5090add63d4242bd9875090af561d4242ded425090a7e63942429f58e5090b6f42942429f9865090a7d61942429fd8d5090a7c6354242cfd095090a7f61542429f1855090b795014242af98e4250baf5290942af9864250abd60909429f98f5150a7d63d45429f9835150a7d60d4542ddd465150adf6354542b718d5150afb6054542be1815150b7551145429f98c5150a7d63145429f9805150a7d60145429f9875050a7d61d4142ded425050af76154142bd1855050b795014142cf9085050a7e61141429f5845050aed6490842ab5924210b6e5490842eb9524210aee60908429fd954210aef6550842dbd954210a6f6550842bbd914210b6e5450842eb9514210aec6050842ebd954210aaf6550842cbd954210baf6150842eb9854210bad6150842eb1854210baf6050842eb9814210bad6050842eb1814210aac6050842eb50b5110bad4294442ddd465110a7e63944429f58e5110b3f4294442db90a5110b3d4294442db50a5110b2d42944429f9825110a7d6094442eb5095110a7f63544429f18d5110a7f60544429f1815110bad4214442dd5445110bad42d4042eb50a5010b7b50940429f9865010a7d6194042eb5095010af76154042bd1855010b6e4254042db5095010b2d42540429fd855010b7761540429dd855010a7c6154042dd1855010a746154042eb5085010b795014042bb98b53d06ed62d4f41be98353d06f960d4f41d7d4e53d067e6294f419f58a53d067e6094f419f58253d067f6254f419f18953d067f6054f419f18153d075d5314f41bb98853d06ed6214f41dbd4a52d067e6394b419f58e52d067e6094b419f58252d076f5394b41db94e52d076d5394b41db14e52d076c6494b41dbd8e52d076e6394b41db58e52d076c6394b41dbd8652d076d6194b41dbd8252d076e6094b41db58252d076c6094b419fd8d52d067c6354b419fd8152d067c6054b41dbd9552d076f5354b41db94d52d076d5354b41db14d52d076e6454b41dbd8d52d076e6354b41db58d52d076c6354b41dbd8552d076d6154b41dbd8152d076e6054b41db58152d076c6054b41db54852d076e52d0b41db54b42d06f661d0b41bd58742d076d5290b41db94942d076e5210b41db54842d07ad4210b41bd98442d06f56110b419f99632d067d658cb41db94a32d076d528cb41b798f50d06dd63d4341bb98b50d06ed62d4341db94b50d076d52d4341db94a50d076d5294341ded4250d067e63943419f58e50d067e62943419f58a50d076e5254341db54950d067f63543419f18d50d067f62543419f18950d06ee6214
  | 24 => 0x10141c000000412000d00c281b05000000a00800060103004240d00800020700018100d048000802028041800000000201000040600018680e0003800000001818000600800020000810000002800040000000061a0284400130100002010101002080000416050500c0202010200602288001c050182410120001c1205008040400068040605000040208000640001010081a000000412000a8200a030001c00080080004050283802000280840030000840070182c02080080002000100400090100c000c008003602008140009068180403008145a000000002000104030040200002030102024030581426001081c000001804000000800220202800000b00008340d0086404160281c1a05010000004028180025010000000018141c0d010000026000000007008b80801180000207048200e01000283206018000a02080a80c000080c2600008280a000000c0814030100800028002e000000002010180400020a00002000f0000201098000a030200006040200c54110000c2e080180000000000400051c800000b0c08c000e0383004040001c1c071400800000604c36060a83804040300000000000000000380810080000808020400c000000800040805000020b01048460900878020603010180b0100c120101000020001000041a19008340b018280a00010080e171d81402060700000080300008050101800000580802010002406000281c1200000200c000b86800010000c000000808000700820000600040040103004100103004060004828020101810000300000120011004080e028a00002028003a000e0000000010081001018040c010000c04000a800020e0080808140380422070002404000302406040180004030181c080000000000b028105a03088980a000180000020080400030001c0202018000208010080200088000003020345c0600810000f1103400000000006010703c02130a00806080600c020003824180e0001422000000c10020780c0c03010002a01000401200000000603000c8000005000000102800084c01804040001024080300000040f008080a00000042403088040c0e0880802060100c0a010080006000603406000001c0a05000300000098400001030100000020440c020006008020380400000602c00000000c0200028080a03000000201070001000008040005000001e020087000020401c0000000300c160080002000180002010483c02010180000000080400100006018000002c00090001c04000280804400100c0400028140a030300016000080402010000002020081000020080408010000406060186400020300006070000c0a05008000e01070040201d7d4e5390a7e6194e429f5865390a7e6094e429f5825390a7f6154e429f1855390a7f6054e429f1815390b5d5314e42b
  | 25 => 0x81109870000201120023500818083d0100c0800018108a0e248000203018240845000007826018040010000a80c0604000000600804060209000560400804320001038060102018004d018241c1e000580807028d80003010080000000140402020200001000180000058040002018340c00098001a070101022110680802000c0346401000001209028005a1201810480009814007004014060003814061101000020c010340a47000b40c332d00800000280000040205400050401404100288006020180802000300c2810008ac000b018580603038040400008000e000000006060306c1e040081002050082c00040201402060a02016010101004000200c1e060b0640220020000201038001a030a09010020700000070b8184602008341400058006001008b42026008183e0a010340c020c80014050c84c140000074380a000085401010045819018607609010000600000c412010182400012300000000400c001602804021f0380404000c9c00800040341027008bc04020082012000001002140000c0c0a02024000e06008042100800000100800000d0088c0601008206802090480c04008102402021140008040781c05010001638000284c01040300a01008040000070c404010101c142f000000e0a0081c06000002c0000058601e05018000410050900402148040604090301c0e040000005000000003008082000010000401000040205008740000000100a1c0000c120307020002e00800380a0080c0c01000104204018080e0000000160e008380800000000e040005c0c00008000607000300214000700006028580201000042c00000082204080101204000140603018000000068040007000040a02018380c01038000407000a00e030880800020004404040088c04090080000020201c000b01800020d000000a1b0301c0000040080a010100c083e020001400008140c00010000c0705020040e0e008020f0180016060c02432030c8080c0d00068062410000320a0000c020511010000900808100b05808100f00020420b1805c4c0002040000001804020709828000200020000104020103f00010020000000000b0402424000783000000083022040000002020080004020180004000081c06020481c08010080800090180000030d18800000c8080202000080c0000000120006800441f008d82603010401a040706c020007810000d03080000007020060e0208c20070000c28010000016010600000001200802020200050260400464020b01800030000000020703c0607018001e1d01804320200808020800800000d0102000060180014000e8000002008140000030083a02040480a0d0680c02000002408020380006000600000040280804020000404000000400020003810100180802050182c040c0102400080
  | 26 => 0x880c002d018800e010004c1a080280406000100062020701406010381804000d88c0a04008080e0a00010482e12164581002020680005094000100834060a04804161e090081652010645c0000838001802060000700a3804150302c121003808142f0c80000000c000020605870180b0b8082805008601e0500008543b2a004000c010600c23008440a22062b800020f81832000f0103a04000900207028100225019e002430c000a84400018540e0980018020180cb828008100e00040100008030002a4807000161f0280400000080c0c05010380c1404000022a060002e020001000053b8000a0701810003a040340000018040c1f1302ca000018000a0d00004480908800000c06020040707008002e088600e15008040002018000c4d0002c002207030200c08806140f0a0bc006a0184852050000c0210000040007010300030000040caf0b80010030600802010101800020800410050280c3a2e098000403040301a050502c54051380812070100c0c0501000162e008600023068a41e0a0a0800a02060481a050c86806320582428210e0000201068601a010082006010080c000b008002c041a0840c00008680a05008740018058000e070601c441f0000c0c25000280e040080800040086400130b0dc00090080044030300402030b0280c030f000900100010283239818060012014ce1316800080e00020cc040004c0490000000001018103a0503800263701820021a0084404006d8280411000580e00010141c06088041406000000600078442e05060000008010a80419000040c000780808090003c160002000220f000140a0d2b80c160002000ba290281400000181800190006804090000406000500008020000000230980c3c1300880660000808082e0300400000483404000702808020080c0e0b000003618048181400038581605008941c0303010000f068840001150280203050180002088140002010300a061200004090082000000082c0616010000a03000700001010ac0e000000422020280016020000c000705828020403078260007000060e0188c120a00814600e1400800190103c00300680c0a0d0585c121104034020b0200c1006178a812040000c14000180082120080c0000000000024070001e000001858000180402370102c001f000140433010383406088043a05008500e0001040000202814081e00800041d0d82c2e060c00408000180400000100830030481c0045080040003000240013008000003000000200018182006030f40e0600834120400838020005800041a0013c0a270201000010480002021d84c2a350c0006801000000e2501804020f000096a0008814100e00068083c010001e1402804020e018100c000101430000286c06010400414030d8281a0200010120405804000803040
  | 27 => 0x70e78b287034718bde7105c4e9f742d0284b555b563b8c140000e4e000000015e80000d8e13d7950a6975f8c3d34f52763190f5e41b931877fdaad991400002c4f8e59b966c5b69f4a8f2dddd2e881b260ad6641c9670584bc6d38cb00008f986cf14841880001bb14f60b771474c44243474548fcd76076dc4a40d1b5c0e04e0a7bc0000714822102f0ba060458302a1ce711c9e59e2fe5ccf036a3a00000000874c000838c0009e980003639c0b012c00d64401d047884cb07685513528849000000035924b47b7cf0b8fc0ea613cc5f31380c160c1a8480e071b85c1a060d81068a212800001f060405a0002808120007800461f0c00008010282c1823358045c0a030a00000138d83a0007880240100050002d028080c370b8003403008082010008000e0a0001002040000450080506800020001c08100400050247c80c000d00810140005800021b068140011000640a1a100084e160802c0800040180c170002802113e00c000000004180600014720400838040c1e804080001800002f07090ee130000c06010206c740d0018878130b83000004500c1c060100c1e0a0581c0e01000080007008ac5802012707600008005016010141a0101078000207804020a2501c20342100012010700806054b02000050003c0004080a40200020040e000b02862010180cac01000180e0a0e01c00010b8940e000a0041830022201401160501a160000408900b0140003018343a08010ac3424010041e0d038045e00010681a0f0b80cc208050404e0b0501002060400854170a058422e0081868000084410000902024152d000000107148065e0a9e8ba03090101a05028000e0c0c8143a000003c061200000141b0080c0009038ac1412180041c001180436000d8801015010082008010ec1800000842a080104c042d01818001001800000500850127909800920d041141c0b008040c020080024020480808020000810142d8100c00048190e2b01000281b0480004161f800140c0307c1e0901108320003820000e0c82c001b00064520a05828e60100024440c0d010c00009804020a010045602000005c00148184400000040a100080c0e100a81004150000c0c041300002050005008000a0ac6806082cc1e01048105e010a0a4220502830ba000400012000000c0064000400205038741a080d82420052d00c00101201c060106054020001044163b0280c241101828101d4a0083232060085e040188c2601000282008010a81808018a00c4205004000211030100d04838180f02808000116810000a0101020280280c180a0e804040a0080c080800008001503000c42a0180004020101c00080704c5401000110e03080340c0800000622b078043007008000005030000a220d06012080009426050280412000803800000104c2202000300402
  | 28 => 0x5062721f9477d9a351a3862145f9d8e5a3d8949991449048a045424d645297485b24c96135805b158fe251f99443bc2a3025710709fb86d5fef4dcd73e8ecc88b11806e0832e7e46d0079f49696cc412400043f873590fcd9266507ff0a29d760d4119543ba09c0000a482b6945d984ce8b1905be518edb2b96302cf7e7c0009a785371c492953058d545d49d275ff8b20000000000000001b6800062553c256807b18b44ace3c9dd4d752448e0000f360001ef42f0e3c10000bba764caa20000d533f040006ae90f21b2944883c4601934c0004f0c000a1a58d10d3022723613c749205966760bb3a0e4e3c589584d45b400081ece6f1d58a0b444c0009e892e30000d93a105bf097661bc6d9215e0001b2701f9f7829e80003bccb1d9ed567d3714c37659c0004d4c6800000000000000000021620000a1d00019da7fc23b40000000074a7ab156079d4c824e900000000d11e731a1d61a03c4000000065c6dee5b400005dc820a8649b9a0f89c4c3b70000000442c0002d780003de50e8000000051848cd068c0004980f394191f305c985649f488c6535a2bc01f40008ba40007474000637614e4898b8033a402022be1f61eb081a000211e8c440000001fe15e88dbe4cb07f95a7947776d5fcb23580004b34fa902966ed701e18d3ff9efe0329b052bc019598da5f8997470638bcaf41754920829972f7911a5733314026400c4c70e1d68238da394dfc1e66b9c3804059b896e89f6b840485a038842b3a604737a3dc40532000090de1868c09d5a662d9924458000000000000012ab0000b89000270e883098a39dccd21cc98e95fe628c000038f0000000413669132ec00030c9a1a5c32776716c0007064000787c00058e1e890e1c000898e639617d6d600019273930000203e6283ac535536554578aca0b26e067b745d0ac431e40bb1ef4bd800f86fc7ef1cbe0001f503c1513b00000006c188086c6e38e2f7c00041f4000000131f9c4878b261c431787831c3e8800097f88b66a489a65911009000000015fc0008a6c00059f09676d2cb44195c5322e20f9d7b0217017159be00028597cf486f18f8d382c31d2e279e6ce43f00008438c076c40000000000016513674c218ad978d1bf000000000014b90000000318dc746669af96689cfa4a1d51827400002e6c00408758494e70f716dd000016380005778d8a0520f0e0a9a4d9349645f3278504511515b1149faf00027890000e0d7fde7da09112b78bb93f90000000527597a64fc8e00001fa89cf585119e89020ea642841e40287ffc540559e2603eccc12778cd219f740c77831a30498d97f85127b63ae806332c018089d002936f13d78fc4ae135bdd9f0651a4f37a895c91b94ed5b28a6b9c255604cdd58b2485d147cc4fe575d1a48000105b9a321a000001ea00012f2418dd7b4
  | 29 => 0xa0fc1e488427500001da200016a97bcc70119f600619e45347d1cd7f77bd1df647cd3b1a84cbe944287d9bca49255a18f9000025f1a9400016fd75a20d02e37b747ba16ee6fa47441ba000108852395a286e8a29737c82a0001c1f1d01ddb0000000000255c00458fa524c7c20ee604f90e81f7112c2662694ac000015888ba285b00000000000000258ddbf000146001267900de8000226d38537ba84e1bb4e2e282255312ec2e227b233f788e53a7e1e1f126ac604685a68292ce3e414be376722915970e4dcd0c6de561409ea400021d200023453d5564f4d8075c8cda3dc76942dd31ddb6f5c89f923b906dc6ef909e8e9584843dc000a1fc00073d1fc90000f7e00013d1522800000025e24f10eab00000213fd400000011f10001705399280d9bf91281af85fd3db925d485c000580800052e8000409c0af00016a44aca4756c25503394653976347f65c5c2ac8b48ab52aa5f6e439849856367fa5ffe37d626c3082490a436f6e5597f365090c4c5f569566d20000246298917f4b582b714900e47af9604000059a22adfc39ae18290001e559cf86ce6dc06c3000133c04947574ba21fb22818a36008f92386486e2b4653b0ac027e0000c7a00023f300026700e7c00000004ea000241c654ccc900017760000000047808202dc000a0200000235103343928f7208ee955e633c2775d7740c27fd97a579a30f02747eb130975321679cd4ce29660f8067d4000000000000005fe000000000000000000cdc2eaa3a8688537e71702310000334000086a3f6c0009b45a9900000009101855973017c00000000a46576216400000022f360800000001b1700012fe2c2568c000193a80a8000000235662cda1d13196a5000119600025bc286800018a03b30000db416e00c54fec560550dec243d0a9037da6a101e82a26c617480994b7b1c285a675295b18eb9904026df4958b617d8dd438812adc2a10315fa2d70dd785d968e0af4e79483cbdc09d96ed7a60b8c8a0630c000021b91121810d18db00000d9d8a39ca144fa4026e60548130c4d4997dc7a8c1263762263b600500006fec00050be3de59ece7c073c0006c8e2382ca95c12ea43ec08299c701115be945439604362b082dc3f98631fbe0000bad6b4a4894a300002c5882849fd9a30000b60691ddea0000b086618fde000150e3f6274e0001b140d5c15159e635c40359df000104e928e00497bcf2800002ff651415e8ab0a176d1cd3400004dd7ad14a57881eac00000004bfd9686351c7357846156be16c143a80008d91af745e8fc80001a040000000190981000016217e89eed12a05f2661130a71d40007cac000385400093e81852f6cbee003930d30d056ea12c00050e12947f7455554b02fe10fdc68000107c93399d297ccf1031949e34e7e54045c4b146725aac7c8536e4b41
  | 30 => 0xd6337b462540f6a5023d74f3a9988b12362dc4f2dcc0006899a6b0acc3ca1628a8f5fd83d82fa8c7571c1a728050e834674db9075d30c0f1992a3ade16c5155d9b12527a80b5e5410719c3746e186700026f600000006aa59ee5cd598c14f1459117e5844b94ece94f8f8c3445af50aa40008e322ca560cacd000092f14247d62a8cc7d1d54000000097c1f914e8a1bd8dc000000072a67443fbc0008bf000018b1fe722dc1d638cc8aa2981480398c00037a1cd738dc00038a18e52c1996952984af12a98df9bce2c119790ad9df260e1c986f3326000000010059a9a072323defd96fe03b679173f6c70b00904d220662052d3c012a34a3a836836c0837e3c0000001b210aec0004e74133000151000009c600010f63408b300b800004680c8c000093102c22969a29cc83c0400000012320001f670f7d34a2784000000134b07380006ca8000982a3c575bceb04ccc8030000000842c00077087ed206da7600022683e5800093199e7672ce120001d330969bae093ca7e78904f800000009b65fd1000192946a880b04b8d866029efc5891f75053080c6a34eed3fb131200ce6f97ca439c285000689e4b451e5d2b19d28a4f9119cae65600008d3000000000004ca83c752a5fed78298fe5e8d77570d964001c07632f2a3f53215b32867106b3e20e501a262187415baa0fd8e9c4f7525b6245eaf7eee23d0001118000150b03fe56e77313be33e10946b2875f27a61ea1360a49000087d6580ee5433df888344a793ab1202000000032f40a19369cf6907da7a320cacc0000000064000000010ec00000009d00d1708f04fb916057506666f0575e5ec84598cd74240007e4da5f9a1dc5d1f328435a010651c59ab600006ec24a4a507d599f80cfd3f57ff1aaa9820ef418400006f4c0000001959991c38c00010c189ea67d821ce7a9cac4690001d2c0001cf000000cf6d78cca147800000000001abcb519eede130000c5e11b85df176dfa695944ae30a000023e158c6e810ce27c63128874000521cd580d9e58280b1b7f15c665927549690fac36586496f86731cc63a58058a1e40005fe1bad96b659d5111db40001cfc3a6c5998e5a5c5797583a72fe259074e0d94215ee0937ccc46e7800023b000048bdc2862fe4ec2d048ae0000517051d854059400053e9c584c88000560800061a44e5000072f00019ef816d07e843e6330001a0e8e3400089b22533b8e71e9e118ec38c556e000000000015f8000000047b02ca58c82094a2000070c07c422d065a0000ea30000000460e1000000b8f000131d9285cf700016470000000000101967fc00000017ca5f6400003b1f3f002c9756d7df1a7401c3202c97f1312079e30383415a69df10da90dc0001e6900000000001f981255a315af80000001ad80000b629d6025b5f4e2d466c16fa2264000
  | 31 => 0x982f01a67ea5b80052c0be87989047d3e7809aed9b915254008dd272c88a108f0a706405a8581500016b64660a7300000000d000002e4000023d524a22553df5b9c0893fed1110002138564c9e20a5592b85f1a4e8cddae839c90a904421f206f9e2285e63a94f485ee552269348717e591ad7ec6f9cb638f257c17bb9425000171a484c57c6a84a059ad637e044a7677e960f40000c5956706a430e8a9f1864a6d9ec08c9410265231743567c81b550b9661a2ce42f4948e85049edb7a692430e0f0856524a98c723b990e3ebc0004ac0fe17d2c4e13d213fc31a51c82ec212768a4b9d277c5ed8a440007dc40004260b408f7c5817e022fe4040a1393bd4a842a2310187586c26f800053ecede8a9243329f40006c889b858d8dc2480cabc215dd5976081d50ca458d72cd4fe21840008b01e95217413e513d0b430050d39215ef262b923e9c920401599cc118c058978d63fa3010000179cfb4891ca415b1d97331d222233b86697804ae56680e1644c5f86199a07498b23d64685bce656c84e0ed6644000112d510408416b4bfe1f7660d2300a8616a41b000024520a58000000000000023aa46ac4e800007468c3cfb802e8000446c000627dc0934415297acc5b400000001950cc532fe5479514000000000000021fd06fce3d000000095400008e152890000a275bbd4896759194000156a000000027e67b9000000000026d30000b6504080ed70940000000f878e2417560a94942a2c00036cda5a92748060001e5a2bed0a40000f7f000000044926ba90a8cd401e142e6b827ed0fa506c792cf23644998d4c50a452fa40001cc1be60001e2ea080e381d4a81d00022ef0001369000000000000003665d8f014de9d000228247ec00035c80000001e6800026f500000006af992427dd70b639c0003914000312c6bb00021a48e993ba5d28b9a00005e373880009ca80fe0000000000000000000004b78000000186a6d10d4f000181a98f0000000000057f400044a4000343523070900002d424497df0ab89f58f65801cf18467c8d10001ace2a762ff0000e0183744f7881945a7908700212e52c10b682162799165dcc8db4b24000000000000000d27f5dc3f6e325d1102144d80a0de67a0e2010000000a148000985dae500026db93561ef45992d810b11405f30c2c473a37c6e655d83eb62c681762bb688e7681ca8000835cf897b3c1774130000085400020b86f8000182c58adb2e95512ea6fad2731f7cbc51464ccb93f52922b81b7d0989ef19a053a079b0ef52671a7e000232f78f80009d980008994b6c0000d5a58a9e073be2715a111fb30000000729925c3fe814fa1cc9c580966048089db2027c6cb035c0006b047090000aaa32e110478d19e905295c624708fd5c18b9358de2e744f0d12902e7929e750e02da4000059d5246ef
  | 32 => 0x1c6b00024c8000252169a0d441d452ae01a042e000000067111842e622e53da1d9636095ff6fa2649271c4ff885a1e057bdb540955fd386b9baca0f1a9c22ed7b3019a2583785ba12a688e907d4e290dfa65a53664c00d20fd100007a53e613eb2fd560d23311da4638cd505b94ef9b147ad96ba27168659ed79edf834fc800071809a8751400070b8ded46c278e7dfde9b000000028ce17e20c426349966e5738479394102bf3259f7481515636ef5fa1000115680540009985c2d1b619404b280005851d5b2518000000265754023306d480007be963b0bc800000015d15b8c0002f5622f139049f53924293a00b5447c94ec7ce80f07d5400000015aa0000960000258e337e18b4dbc39b92e40b54c6565b0002113825ceae421a7324accbe642ddf4c00000001a6007b033448092301cb9a74da6002430b2db893a7b4125f64c024b3508d8723697f051ae82b2eb0b319abd9573dd57462ad887c00024aa40920be51280008be9496545a52b71b8ced794033b000008c9619b022d982264c41dde65402564a9a1379f319762829875768229709c01e348582ef883856700008bf5c59b347ca8d9ba08812839d58f0577206218d601618c52d390f27a488501571711bdd65766671c51ca56e50000520e5288109954424286e3c0e32114180000001fcc3c246ba6a061174d3d0695500b0473b8b5882f4000010107000000000a746b29a49d9c091c6cc1c900002090b342be1feb00005981eb92696db677b70d1b571ea01fc2e2e45c02f5f05000024273acd2a000199d5148000000165289b54ca025464f43356c000009a791c4dab72e23a200018f60000000462583f47152477555cd300028750000b18112a7630000776690c00094a98e30c7800000000000000000000108b0000000000024896281a96b5602f4584e176c1c9ad5e49bf955bc0ab0000f062ba8b3e064a6cb585a4a00dc978f7885dbda0c043b11e43e02b19c8d545607812f239495905a23cfa81671dc445965257e3a65f9e72f13d64e05ab992a4ea458e8b5b235c29a2574dd08fb43937491df46b528038e6a4bd22715e976e538664143975f710004e88708593414508a56658f5c6f18b1cb0b9fd4ad678c934c06f5e845f69eb841d420e9404eef67ccdd348f1bc99b4029275ca1658c9e7d45dc1de96d219c893ed9ac3658a1b7e5c9c264c4a9b4e79ad38a855744a2ddda8cee7724f94a161279a66a15e30e8968f4d73a0b9996ac44781597c20dc6442461c868658a1b370460764d6890754fc96f9d84e20493dcbd0381e7903f55893a480006cc5c9c13400e3022d3e10001e433a15fe571ed5815cd80005f49ae200020fe00026c324e0e2791954d452b00007ec4000000088400088ca00012a492602410001839000087072d8d1e30fdc9195225187d70dde7ab5cf
  | 33 => 0x78000038d17580007250d43955a6eb2f180000001f779d0596e00000008f1dd6b0f6e6ea5de23ec6df834d0000aa8000000070ac00000008fa6c040000000e58000259f0001de559c40001b9400000000000000ec0838898c000268b9e450256f026606a7c000000171e0399afa22f90e75d4c00047cd6fe793d86d5bdc00000000001c8255b0000027000284f7034b1a3c84000823c94424f4e9000017294dc00000001f731228ff61e1e13047fa2a8274416f88f816159761ac0000e94682c00077b5d3b00009708d813889c764054b75d2209656af9c1800076b552f9eb89ba4678973802c00039215ac0001cc94aa8000000000000000000000000836000079c2650040d7569995c151dc0ee260f40009e7a25e8f610ff7d4400087d570189b9afd14c611b67e9b0d39280007d6800066b8f952b8d6cd45aa832569cfa000047dc9f79c8332cc02e3e100002cccdba7bbc0007b713240001c6f021ddd600000003985b0f0ce9bef33ac00000000005da9a9400000000000000203800045bc000000000080e9f4012812bf7590000000068152b80000000000000000000015993de194a46e4c237ce5e6b0001e380002091590c00020b0e1e33d94a200021fc000050130f83d26d8e3d102180000001e852c400004dac92e000084c000000079fdea20001a866ec1406000000000015053dec0000000e400000bc88a8d0598e90dcf606658b8bd9f45889c000062530b40ba7ec0001cb26e68c5c7938b4e00006473c48000120c4973644d05190c000175c0007c3000090bc0009308674000000000002a15c504503738000000012f025cbf499f21d8561915a9b9d9392f4d8a505080004a81ce300002db172000000007f0000000006d80004e6600d37cd2111a09e960001d17142848c6a1ce730aa93ed56e933b8699325000176500f50b69721fc551e60a4000234e50cc00029a1f0700000002959b5100000000001948496137c384dd69000150a2d9c000000083e06b98fb3bb1d04132016000ac000679400027a1d3573cd3c87905e87000000000025353fba81200000005195bbb0416719000000093f80005d04f4b74d80000000000000012047585627265df018a99d47a70b0d0ae53b123400002fed9af3f9a0095678c8a00021850000db1805c9650cd8ba4000073f0001cde6ff4094a07c1a75fed1db8d18daa7eac36c3c7874f26b1fe6139e0b91f0cedb075098257dc0d83a45eb05ae42df7e325951210871430067521d4b923391ecda0c51500b722dd243dfa09f2123800020274cae6e1549510519b8aa61a7457d974c38380cd5f316dd5cf0001e7c27d67be8de88dd241831d00000aa2530000268a778645231a46ea83485e978e936c4653b81ca27b049938f518bb585684a331a8407278e22000000098058c2681c00014154d100
  | 34 => 0x6f120b000141a595e3d24ed42490ba1a52510242e4bb12015f996f20001ebb1d3800087fd9c29b8c000a02981892dc00040b4ccd3f640006f865031b64000308041b1b081214f826720d88da80000b9683d49ca7b10f4a538564c1bc10d175cc1df007c86085dc2f62d0a1c98d60f835bc282e3a20cea7f6188543ec7f84634c9b3f0232098accad994c0000000d1f32559f1166e4615ba59619ac673b74599951ca537462dc32f59546ae7b280003fc555a44d9dae6a9012c0001aa016140001769f12229d3b06270900167c21447ba1c260d1d19105da0900006ee3b540002c9170775840a76d585d170f89f07fa40000000f7057d56fc00022ce3d65611169406900884fd800135800000000000000294961f1dc400015d000000027295a4cac332d17b782113a493dc415537674609705cb3ae667e32b80000001475000062e00010137791b4d88d400042640000001d348a750140000df5799c0005dfc39e0c2400059a5fc20001d5817a260737716d927525ac9c0800065994c630c0000198210a59cc00069e129045c24c10000451511a331a0994080001e9213e92831bf95120000ad710944ef44e800029d4b2657923bd5e905ac2cb8b768a7902a97ba140730ce4b56915d5747d5e813091b11ccc0006238972a19400000e23da7578c8d42b974736007f416f91109bd0d0b3c4e75377b0000614d9212f5dabd129985c05b00000000ad2300054e00025e14f55bf27808261603114300000009f180000f6612b0002105245000000023b192fdf9c3cb400000010837c65ac2000026b00000005c8c0002a9538305cc95a04d14f882619d92404c152ef209f27b4f7a12fc4c73bb9b0045b9bc78dfd97952325d607ac4d178c55b60669eec8aac4e397f19e0915e0a92105002781437862123e34200bd0634dab29d1512f577d39877e021842710b243e19ce79206889e9c8518a9e4a20069fb468b55914b3014958f08d3237c9456035a6319b55b47f686074d4207396c968d5d4570e7c8a26619e0e2300646039c007e50a806c4771c9648bb5a7d616cf07719c47849dd5384151e5c4d365900f2c0000000000624dc3b000012300000005f1000056cc0009a680000001351000223600012493fe11c90000a0f000000069800000000000521a0e00169a519c311c41f480005e780002ed428e8c2800000000000000000674db6961f000000024b800000000000ff089219ea852168800000000001dc400009780354de515d86e600013a14b15aa61082600032cb477009dfa0eb195c376d8580000e9a00d5101724146d23495424521428000046c101036895f013a107dfe81f14a7b09e0000904a26b0000b748644b975b3ca354944c4f0000e2a8c25fe2488c7998be1f6d325000035706bf26d40001e1882b5ddd0a7a071c9598186c74fa65
  | 35 => 0x51e80009d945d466d0a18000133f676d32e8904c31777c60262be0d2979ca210e15f792b9e7f4410405900017dd40e44285dc40558319598136400000003bf5f1554d08ecd1d6b1604ea1686115f6e7fb7c940000a09c3100006394e3c1139aa95907cdca320d80cfa72215c21a9a66a556dd0c53421a302918010001b43000206f67d000096589bb5b48a462de54924771b1a5bd0ca17da42cc9a3e8623ba2514a0902545e40a859ca1ba672d46b300000007cbc91b000255800000003b842b25b153939c2c3752261c621b200000869200273a5dd9e28000000162311c00006f7000000008e7263c3d700010519cd9f36828d2c100000001d99fd20000000000000012a5c8b998c000000000065dccb7420806f1b0435c38383c497d8a646f5572d316989894004de9a8862d847637002a00002a46276000173d211e6b22bd8ec900011258f1008f9144fbe87dcd35939cf3500020411461bd265ee35a9e7c994000000042c27517fd896e2e5494891c9c8c50a820d0810000000070f0d080007db000028880001b1470b8008000000000074ac0000000000000061610c832e00022503b4c00046cc0002d3083d8219b281104e674aa25d426c0ec8000000035e4ae8000000000015049e4dc279cce37900019f73a5430c3fe64b034f958712d1cce46d40006bec8c75f519eb000183b0000790960e66b157c6560000dcc960550f32d627359e987201b906293ac00000016b8000193811683155899b0b5db00005f2e499000219000000001ea80003f8a05c143d1f8839e5b3142e16388b529e00009478e9d2429dfc000000000000000008d6c000000000000004b10ac58b00000e1c000062707d881144687b08a365a02a2666612d56f18785bf16d76520305caf569b0cce386269700011e855b26105b0800000024167e39e8b923853d5f3a6a73ad1f26380149ea14452e439633a99180001bfc9cc7a503b193c17493e3d2185cb14ff149800000000b81e980006188a5936b000007e481447e64e8791c75e2a7800080f192680405e500006db706ca8d660d8c13f7dcc500009e51dde55d253d52e4cb45790001d4076762b50000fd099d8e214df58500dad8866d6000053486599c69814a1188949fcc897a1b20f2a184cd68c0e5eb30981403d6c60b383c7a9883dbd42bfe66e2fe276483e4ddd4c4557a0002008000151d7cf11f51a30c105e9a49c0001d5151e0f7717ea67820800003154dcb9efc1b496a000000002940000000000071c00019bd438e4a46e7cc526f8d26136d4e300001c590b440004575a4b0001e1778d83e332700000001abf2bb80000555c4b9ed0bb40dfc0000000320833a0c76ee077b1ac517b000064a3aa499b0428000205d2da8561b5081300000f222c800010a30e9c0008280d7e0001afe7b665da3481f9d2
  | 36 => 0x3f8c87e00008b57e2c6511a3cf9c90ec000407c00021564794d74000015a5dc00016e862d9106109c000000086986ca2904a29e760001d1020d58ea000186e63809520074444113478e27cd7666232579355804c1d8a53c35462b602a562e80c4a3a99d550c7418b828821a5627ca11509ba6fd87e4eff0fb800054edf7263900f49a9134971925ca00016f908150420c455275ac256f23cdc2c87e1c05381dbd1223112200000009549a4c70007e000020b462206d62f461c480dd0724ece3868db00f35984ad58090076616518a590487a8a80f570001cc20fdc000632d3565ec09e46a2518500006d741a000074996ac0351bd65dbc0006535c8e57b00009621998000000000012850001a9b00028117fb00000000f9982fd57c7f5647d5cdc18f1a51708414800058e4000773a5db0b05b3c3954000000000010f800000000000002696296c00045f55709b522d32bbd6b50001b773a08000625cb526ff25fd98300000ef4f5c0001b730000dd20000aec2e3a866957cf2207b12212d0c88a18fe2d839651bd518c27c2a107a1632576b7c2e33428a13a524f0fa884809d33f1d1649528738926914d1ba60306e565aa054cbda6cd8bf614a454f4be189673ecfd305a06852df4000238454b04d8c7c000127c86f62f059dc22b6b858c358a60f0657e27d11705c63d7cea21bc97aa000120e2d198f563ddab13f18ecf2c7d7fc7454000297e347a0d451c00014db000146f53c4d2f00022eb5a649d7352554c0001baf2f04000675d10895c82f13f50d7863c4000573a38b32c8e362f900006099e3b765dc6c0000761000000082e82e700021327c514a00001be249e507361cc000000000074050784dda61ea181bb62eb91bb9f6c3f284455d37872577423a54c71e0be717c57134ec955c0e6497493600c864220ab860a25c07ca7af28453fe1f04b02339594f77f9f85970a16a8b0a4cd9bb8db22b2654d5ef61e500000006e2c12a29114711610000011cd2e8bec4166ad644b46f15286ffe2620001ca700000000180c872395adb15e12f96e95e9a26c472b90d166d1420986971e87a4fe1a4448418837e245366ee448b070620a7ee62e25fad1551828a748fe5416000000005d18db1fc8a9600023978d75d3a38b175d50fc074922c1bc34fe65c856a32e8d41a420f00de431a1a974734769380c71a298df7d3c225b74731f1b73d516c8ad06ef99a4c815ea603e5df910f3274dbb03e23ff79d198536956224e599bb2d744c4680da8b74f000065ae56020c90c85f8a21124b44e64d3940d93701266f2874153f0150871d5763da8000723d618755d58a000168103a25bd6fb160b3d1156479961f48c9202e5ae942445d42005e509de000055e0001f426d94780189a49b33cc0000b582200dbc7759c94e4d864da88451cedc73940005220
  | 37 => 0x621fa0b1a7f00025e59645d328cf9f3293d930206701ef206539522793bd40e09910f26580475e284485286b487579b8351fb5a18c000165d4f764b65b8000000000009fa37507c089c8d7a000230d551088e8d3c5f63b762b70ee822d0001824000038b0002382959c1dc40cd663690410420c02ba97c0f0f2c554045a1d4f63c9013c00000000000000129d1760001609000231d65d06b4000000000000000000000000000000022c90dee47782cca2c2b89d4745449964e395a60000000024400000000007ca0c7f6a7800051c000000025b986dd1b7000037c00027d9757400012882519b3400000000000000000000000000022c5167800010290c900000006934afc9a1a49165180003b5c17e4e2873c1b498d681465690299aef9f2c5d88420b32209cb7a37e5fb223f1551082dd305f909ae647a1aa3e78419496400000024ae55980002a5c0005cf143e6111a700000eea0000ca5000155f9be000095fd48403adc578dae68d7734b53a1d8000122400000023ef0000000a07911560e0a6608b08c40ec14ee00000006c3000076dd70d000172b6544fc400010e112e61340000000816234419cdedb7669c7f24798b58a25d440cb51b23b05f1175fc03a37067035cd1d4e7d508293611a501160eeb62827943365ac854e676c1b46493428a3320000d857c78cd05c700995e85d9544292668eb5e45256451f1ce4f601329a5c19c245561917a57f6e41a00d15ab0e808cf6355f6259426430974d06476408510005d3804870e4e449d83e3406b640810152c189058705fb196cbe252c8e8e5da55ee42fe5112f94b5f76f8e3e3141a453808abd3ec8d1a3f3d8315df5eb12765b464fb8954881562c93b832584496ea7af5a3482044f2966a2ea85c84f5686ce5419896ad56e573184d92d45041ff8173caeb5ebdec978698ba80314297725d3d8378d5500004c100000000cf000000014a44b9a5cb4c4e00f24ac000000057754e86f6115a8550000c3677a181200014583ae08f12da1c696edcc7627480008b0ccc70001fc7000000039b219d2498b35544c6f97a30a4a000208e4688a017a640008f5400015b53d0000000000025890001b5a99289a3744949821e45ea0002275009a64e8b2c00023d971900000007eb80000000000000082100006460694a8e6fcc00000000000ed800062751a6000155700000007e540003bc800063120691d51c9b8465ad700006766138ad38518000000058878a61b40001ff36db800023a80000000000977800000000000000000828800073b56862a907ef392541e24140000ddc000306a7ac97a8d627ac8f4e3f3453a35d270844ce83d3ce06003b2e2579e6d6126d995a88ff00106f690ba00011973ff033254048f200000000001ce900004d5211465580d53947bda48135ddd0a11de87ca065029
  | 38 => 0x17504000000253152d103b35f54328125b3769ee403378a30084880005aa1bcb11f109d7d05e0b8660000704800060844903f5606d00000000000398000011700000009d7e1a739c0000027141d75c5d6d72ed8573625e5846b16303d1a6e8063625d5d65d5f0d64958611d9032e340009ae400036dc0000a1c000309c7586b100002f111d30000000000042a000199917f01c822e9ade3df0f54311c3142cfdac000009f47ee89110f38000826c000000000054cdc0367f241e000230809be6b496d560e7b9800071348620000438215a5e81bae6a86b7659c8d2c7076eca10687b12085df0ca96199c815b4c02526cc6aa65d5f8a5675df20d559347ab80001c8570a0a622298a993617c265ce8b328299d74bed6e1647095885830a4de12a04d6757c9e01f245411b349a854514447d72add985e7c00046466ef37bdbf720720e81ae1d7d28f91415b18c6212185c03455521921deaa2a56371658e0634edcd22427d21a905e08058216486f3db93656984508ba2f5010d78c013c63c61fdddc087828d2f5a648942848885eddc18959aa21a8961b60150e95fa1e1d2d6607a1741a6f00e49683f705076ca59188c186ac156d4c109a0ebd6c95d370c680dc1cb80814670f2685a25a25ce815a12b4ea53f9e6a3299e0532ac66ff1cc5c559c1d6df48948890d3df9668ccd0c8718080722400097980659c8a1ad01ce85c900130f9d50efe6b1e49e63fda0a11202b42fc867148b80000001178355d41204e45ae19857b5913d9e2000079614ae55e31c824e391901e1d34000011667b8b8277d7ce0f1d98b40005a140001f6400007d19471540d3065051c79ec44621a56796000196f3ef5980a02de2a487e1be281228376514c04d215539a008ff2320f345b103fa888478374458046e404235d5ca5a2ef42e18460e8436799a58a1a4e11e2015d06e00000f952df1dfe6d8414dfc88e3e6b773c873d57ec47b2849d8679c8fe075c0d043868b3d254d92000003a19c8c8073ad94207fea6770f449418f184535d604ce9db5b11798c65200212a2973e1db887010c6aed3c06bb238322050a591b170931c5bee29c57607350918526e00e0be65f9925419b857cab763a21027bec56381d4de985a4be36349cdd77e46a837ee1b09e3401c7928c496108d683dbc0005399d3f1add67f00027889d789ea27f09a44b38cde87c1a6576a54012c3db39916907a993cbaf000162726dc00006789661640000000000000012fa831631c0000791786e19e9b1800038300000001b2d0000000304e3981a29ea949f9b383efd3bc94b4000511ddb349111c244e56a647a92e05bccf3f5781fb089124315c3c33118ac4a503125176330f1f071c9ff4bf40fc32381f34fea0ae76646e8553876d0b1c49b5d8c82f8d4e75b44c1710071000015051ad3d14ac5895
  | 39 => 0x4130b2d2d27afc9c92f260cc942dcd04b90fea84f88d910be5c64e100006a0089200008b966f258f000033333d67d844b07810001ed47bd643e9d1c8802f848b15d5446680680001bf4ec65d0e22550457043344dd500018ed000252600005dd9e940009a1479493891217d20f31989dca84349e5e13a50921d807ca5309d754580593118411d02791860a3c0003034d076f0ca8a0000ff3252c0003ec61886f34b481e687da4bee2b10000faa74340000000000292c0008706160301636663f406d52a99e69ef1286049049a897c9e60001d88829463469b615c02fe4623e9017800001e276bc00006aa72f03010b5000000077440006d6466a758d7819211509a05e85380299f92149a38363e74212f443035658d76840c290ebcc4d242cb940c8d62fa0407fa8dee7b336b9e2d2288c78334e421102dad65270d61151d0b9797d3f61fb9f087019f907d6015b609c7c82198159000010f4a61a0f376823634dc67292f96bc1a4e73120e4cec66dc000932a1ed8a4dd83537d82f517a2130bb63fe9da84e0592800033e4e2b0000925046000082327f719ed18f481487b54a919377158f888c8000a126823608e0434849284506562016f4a2387500005b78b9c1cb0e3b61ad23d00000001a8db3f71940000000ac1a0dce5f4c1000000000000000000760406a629d0d6000061800026ac553d02380e20d652b642527599a80000a5300024091138c467da85eb00014f250b22da0079e5b901c0009af656b5725fd41ed4eda3f755d6000155d35300002b78186249c7fd9fa8c900059e8a31ce15d6b404b6436822a59a88ce77ac289328d9aa91a43cf00018c560013af00026147c4dbf55bfc000913666d14690fd01883a69c7d8a13e8c2be6c655070000000000000000000008c52194000000000000007214bf78d340003dac1e700017e100000000000b281e25e6256953c64e41f593bec000495c0906961345317c0007cf9a4a10d800085300006d899dd75515a174b5b4e6ba916b70ccf0426380009f38000000000000007e9449cbe884a80000001e6e9d4a1bf0001933000203d5ca8f377b85a7561e41c56b715545028c025e164978f9c000000142202cc2c400000000e380000000000000185e00c000083100000a955b8000000031457ee70115ad00024f3754e3d3930e6347dbc69a990000013e4d0089edd0e9c5000013c4f8167c207e2cec00072b0fa74cd15118bb1f7b703e12d7a400009e691790de42977be542d5e194d77b200008fdc000000244759c996c064d4e548a005100002af346e4d70d907d7507118b0dda1397f6670111d5299324d26a2f35e3a34f00005eb094a0fc192e98bd0472df80008ec19d56bb61cc5c08d479c293a333a26c2711578a9038e6e20f139206c5907824de779881bd83e6a7ba1da97b93a3184
  | 40 => 0x3521fc05d0060c1c0000c6e00000004360dc4000229884c542b8934a1083b23b922c849d11911e73d415a363657cd5a101149ff000095f40002dc000008e28700d7583797264de4cf5bd717b0f6200020888d00000600e72078400008c2c1790000d280001a612b2000000000005d7c3215a9e2c4539e24920e99a93e9967449bd82283f23783e2dd65000245d85408222ff09bf47da7a35e0c6e400005724a75a0680791202e0413f00000008d287b62fcc74200020ca07e0000000248f8070000224d52b0e54319000000000021e20d4d59a03440003a8400029c000093b648800000000000bd2047000000000000001031000041d4d00d390000000088e4a6000000045f00000000c821b840000dd007100000000ad8000000028c000041a11f800000012227fa9dcf69193366548e0b00015025e74000770d7f486be516000158094300001c0c0003c54285000234300000003c6623a49488f40e88b7226e524045293b6841c7740000fce3d4a39f6950eca9a100001eee46d906529f56c895600000008fb839016c421f9b1c000212800000000000001537000158f00000000000a1e058ddb691e957e10f4000458800000013e69af80006e280001b19364103a593969d79c18e947e94c935f3a4ccc33a744df7478abf05b40f51de81381109877748254292ed10243c24bc248879568dd9fe1f984db2af86177eb54e21ba800000012c8184cfed79bdfee6e5a05956bde5228dd5322ac8d4597c6858526800028f26292e7c000977c0006e6c31f57acfc900020e41f9c00098900005c600000000000320000000000000000784371c0178394000293251c2b7ced9000000029a91ed46d03aa9af044987a1be400024382218000a1b505f25b236393c93f10001a83548c0006bc9e3d6f21e5117a65d8574078d00020468fd80005d90ec50c0974b9f440000001514531546a437a46700026e009787e181f11b64ae0d465ed99c62e9dc2600016054bb948f000091933080003ab669423be52e1f4443c6e0800005100007348dfe25555eda0ecf425b240002b760672635d1c37fe77a4de0d16870ca3b54f85252ffdba7448c0a30001f0f72e41061119b7866381a43f0d06620545914ed155e9b040007b8da13710cf3371441af70846f440dc4f60b65c018db577a2e101ff4d0c5b36c7e31b90c06d50548523022896204ddcad49b1c466e21a251d110dd8e55cef99ea4c521d064d9a0d7ae36b5c4257c52b424cd861505d7895e11fbd447a87477507b230e587443c4bfd71c8a303eedab33a81594581cb3a83bc0008d65af1949147333f19114cbc00063298f485b5a7396140006ab914592400006cb19130000ad9000000078f017d603c0004935bcc5ab98fc14e22405c86756161991b35394d315aa77427b8d6b44721fe64299236771d3e00
  | 41 => 0xb8a84d01b0000000000000022af1014b613f141e55dd27a9739c000426d0c598753c10888dbd0000e0800008dc89a80005d9d0af48d42f000001a24a00aba100a3993844fd7750c5ff67ee7373669434199061e941d5d20b98e68646a3339a560683da67734e9cd5e81b8e7d704d43a97b4b2c7311fe4222119b65c00fa69c618a5b815500000e047c8e18453612ba36d852a6b69d0210dc00084b0000000026d7b785732f0857b5f41ac92db65a47de8d735919e2b000000084257448cf4fc2224000050980009ab88789f9a40828f526415080a0397986f8a2a2305c44bbf82c00002274b49502d32798f83ed3ede12e3afc90925b40006a280008929fa400010df00000004835e0400024048060000000000000bd40e66449763d8c4fc2b1c8e61d21656501e09d1e6c8a637607be80800001c8e0a79eb4c9a00021b900009b61a65c239b3150d94750358efce86572c240705cf3c00000006e5de030631eb722e05f80001d8900016597f786845a60efd0c580888cb53ce4de840308a128223ec85e26220ea0eac6d4473c3e12c5dfa31d745a095d6367504c00000000008c8ca5e0001e5928b972770d4000219cd810001b451ad800083000000000bcc202400051c85c74f2672d1db830d160211000000007a00092a175d8b4318000000173b0cb28001e9003b00000005ce62e62ce00007ccc5cc0001aa5000000000002fa29e22317fc53fd51edb3d000050e7da00000000e5b4c0e7984dc46c918e0595000000064dd0fa4d1c94232816e254704b820280ea03ba7b80000000000205f0000000401e4369b3dfc10c60c180002096865a62518808428a66805444855400018e624d1aee60da52f00007100000eb228a920c0001ec50000000000000029b131611d0d315afc0006a41d4b85980006e38995432db9c352d69d6aaccb68ca4b9e5ac40e98a952070d7e1e900000008f0166b83059c06c0e42d0aae01b5db4c039fc5997217c000000113f79a8fbc0000ebc162e33800027cd46485aa80ac90c367d51970f59960001c9d52c42a3113213c5d312758ebc0000000dfa00019fd0000e4f39047d509a429e9b5965c16f1ef70000000402800072dd4cd000129a753e1744c6830416ac0001a5c1301fcc54c0001bde834d1c681ae0fa469269f0468930615a7303ca897e9b25f9972e8813457849168edaaf5f1a6a952ce0c31fede304c3a6745d3e5d0403978b00018921fd63b23bf25d500028680001e16133000035a85530000b360000ce077192e955186481334f85003e10366701c20000000000221e0000ba553a521588aa4c987e96a395d1f245e5de3982bd0067fd56706ae188a08c11e4302c000000263287ccd7165e2573861ca07000000010193460001e8d2e19e9e000000099fe3652ad0913000105d2fc093f445c95e00011
  | 42 => 0x1e50184a766b3639e79f42168f313e762f1a678370ec232890b15eedc97789dccc3181cda7a1a1c0426a6542d5c27f2095dcb4fbc2e9908cc2e7700cb993a8fa59b711900cad4b7449a319425d2701779bf8812d71d670d41b82552344bb63fd5ef943d779957804a650f2fe94cb581845b5dedd1a8e1df53499c23255a56c30b481e0655a09e71f18ab39fc0000000c6d0f410ac1c617c9364071e0ff14b64ae40001271ce633f56aa000246400019d0000000000000008bc438a379c6bd04b6804970181d08f676b4b5cfcb86e1a01265e62a7cd4fab40ae4af4a84f112c1d1425a492436f056d493fde6d927d5da4c7000022f0c1b1ae4749845060d4ee02fd62e5c109a2670f00007d821cd7b80000000987133a000104505d982d0000ecd1da0000690052753e45e262365ba3b1cc887158a939d24c254a6ccf79b2219a2eec260125912e2f399b14030d131d9102f45a04ec313a3917ada61fa0a26c0494e1dc5d5243d36fc211808557277ed6d5369c17f1044a0639e1b209e05382a03cdaf01093ad0ce18de43cdb6a316c41456122423b447679d6685e4750a99652dd6e51fdb4a20993422474d412c6e698685cf4017842c91d424e54dc95e3969904809413f08ed41848aa9ce49d6861b5fa53ae24ee82f000000022a43a8666d5580000000761c0005b6d003622c00000000007f8047f60f140c037800000009dc5d0206562f560a000282d000000000024dd4bdc00045387a700000000ab800082a00000000000065903c29dd03d0002362623c00000007cf00022776ba584a0000000580dd0f5e8014648e448d000251b1a6c4dc7ced0f90b546ad0c0641852f410e3ced3dc9c6000054d467c84a40000000c5300006dd811000086000005b41bc673fd3bf20ed50805042037c39dd528b40000821e406338f6639a400016c16ee2d905573160b0388f12469d3d2dc53f4a3458657d60bec47214510c7a06c05018500f6783c7c909925d7718636913b5b3e60b91d847bd0154b094de8f3cef044dc4402f2d7622ec830612f8f3d56fcd298a7dc98228d362356e7c241dca3112c94f4605d919000000019fdf3415706a70364af75ee97a83995fa78ab5a116df26a034d862347562de4b1d58e3c304e2918c3ae38245c1601ce3937e16f6189042291f830394151fa5b6212462e0d6618cd5c86820cfe61e00000000aae000000000000006d3000014e4bc0552c00000000000000ec3256d4c381fdf17638897d310c0009684dfc587400046f8ed67a2000057c800041290d700008a5986c000a054a5500015592df1fca4824290860d4eb000149f0000b0e00011ca4eac000000272151f00000000ccf327d7a743ae7e9652660b10e924c54d1cd900000005548198000000070f114f000148279184eb11b40004774cef9105f764bf19434
  | 43 => 0x77800007b88000000198f79f90718ce485800019e824dc000287dc768f88b4d8e8c863096145309ec8f06c7400097ddb4f96662bf5264c060a9174d000058f7ff8e4375f01fe5ed02249c9d0d033c986596bcfca198cad873b25063e84c7e1910000551e0927fe5e977b4869c140e4742a84605816991516bc0008cd5a8c64a1bf49749d8a5254c91443906d56483494eaa08320498160bb991d812a615110c2c30000ba80000ed82c8e0cf7899eb53684e8f00024546bfc00032980006d2468b01f000000011d2000000000001ad2eae1da386c0000000000000000000014a10104000415dd6c00ddf9a64326900000a2f058a557000000099b000000027044dd456c0591ecb3cca871000197e6e3c000566c00053113f30001b1e5fcc3b2000270d00019c57f3800066d5596516c00076ec0000135b045559eab00019178ae86363eb8c6b6a8e1df0002814607cecc7ae8000135e35565c834b280d1e919b033702da6217361d38183c8549545a5900c6294629989a8ee99933840e055e0980e307e3482a085f70000c1d94cc00098c45e423ad63e572864c2961a0c4245b3a221d9017178f9f00000004cc02de451148b120400083a6456257d5c74668c61599d81b000047a9539cc713c09830000caa509d7612ca5cea09d53655f5c0008fad177000125534c82eb48916585ff40009bc55629e0965a201584376c591c7d3653f18f575e8b902100a18a6e3a2a0663e41a2883244347f71cdc84994098e867f85eca2a99138c2d05a5132585c4120190ba198ed0bd49a14a792d480201fdb42394e7c49ce14f397d0c9241bc3513eb04095369c932cae3c209a878c22697726b8d9900b41c71968c24d4c1916793e12ac0e24aed9c5a06c9fc09840c024738e4800000023fb00019d10eb680c000000038762610f0c7ce1a590e44f910aa0c49f813a9e26f61fa16b0731ed8422599f4464515289a1ca7d7d6918a026da10047cb0b0994246a6757477800525fcebe643d4b85bf61ab812223764c952d2dbcc215ac969594386581a40f4c2a50d709b10db84c1ce14592d1af95e80c1070cefa128e6422951b240db664196da71723a214a7784fb6349d2c025e46b0612e3727648ff47079e788b404996ff894d346020686c4b01661dcca3ee95f438ca3e52ab1c1d5fd587b71aa03f901828167b20f307241826c4d35b6180d2451880ce0b6039d3304667517183594a43610150fff59da7c072684765ca27dc73588ed034007272bca384299f0488350bb1d0e5a9406902006cdf6084341831e704579434f1b78540988bf43ef63ad89961e9d2933c46458c9428b124d07f4d114af7e6c9aa013a27021946a9965ccba9ac0b25154952055cc66b82c5d7a36903cc413d0d50894e34809861f1f8c7db9a2193e5e46200417181c500ca0e5989
  | 44 => 0xc0000000000065d33e7d100000b01c5412cc0e19978000000102c3dcd14c4eede1909ea44c68794f5000000066c80000000213397547486552f306ada0063cd2f000000000534b754f503ff5700753706046a00004717d940008e7000078bc52800002c8579636a000000090e400031b00006dac989953cabb51d97bf0001c1c4c8cb4a0000e663cb000073545d2084a3932bf8c2f8c1dea1746d74500000000001a2b5d380007a8cc42011800000000006a4c6371d28e060002245634243530d664c56b800089e0923000000039b607d604d15280060eb8b34a819898cf405a800000000003aed0c20002094000065d30e16c83e18f200a7e3ac0000000565d4bf03598c60001f8443525381ecddac5eb644a0f9c6a04d05ee5150de6068354b50000170391c2072f64000533112a00014c926140006ed0feb50604679ab4a72a060a09a0180002b98a6500012eb60c800000000004e1e848855a2ae0000b5a9f7cd194e0156d1de4d6503312710000000452cfcc073593c0d6ddd288b814e32be49450c12bd5595d2a00000004518000000246a148086b144c0008470a00983c73638e82729f29fd00ef80f200013d91e8d6cb02e53ea578a3e9929c7a08e764014b6c77c37dcc97306402c7110cdb4ce1e0641788105aac9436881a2248e9dca38b400006b13db6ed64e368716788ae15a95e2251e50508642cb4d50594d2c4a1a80001ff04638a49a5308301357d4a5bb1248da257a932620b47d30002224199669b611922b24b00007800000814101147fdb125b44dc30000b7f00014bb000000000006501b4000000027bd16700009aac00068156fb0001e2c436e483000059d65543660002252000184048cc10000020323c360703acc15f8bc9c49000000000011f007f400004acfda411a1646c2936c00018700000a471e282c6507d3f77588000775c13139a9ad141a86cd5a080000000000669c51b43bddf352f000049500003ee536d264a3c3017c1a855ec00000012f6372927a966db60724996d42cc000423400049387e82c4d0264c8400000000008e417ea5a2897187ad6dd744e80e6e10000783800000000007ba4000000242708e91806a4512b000083600000006ecc00000018aa00017159f8c3a5552800081840932830dd9276e53d00000001c307ea0f14234580235298e010b000238800000008be5ac337252047d6c00093f0acb3b48237208d05058d071b2a626993e093f48da021969e435e9791a2f4f3c0000e18279266400000000000000d6d9ce40039ea9c4e54880001818c6f0000000000091283b910776846f59afd7ef56f460c35b9651438a6712ec40007ba1dd803740f77efc00094d92a550c642b000000000000007e340006b31f2c26699b375e400000000001314f7417080000000876519000000017de4ea4000
  | 45 => 0xa05e8e7e53c0d1c6368370833641b9345dfd9518cf03549b5b37d17c34d492cb7aa17c0949527471b687b489c181a1163e817bc0000bf25a55d70bb857f000000000006fd98c0454e549440020f00023172c280000000000000046f0d0da3d133c45548b43b8779c4290c986b56f4074c8e05a1854d8ef17d0e87e9704d8c2e1d95e73c4243359c2f55204cb115a5fc067d99a4034d7c84d508b04158e978e6dfdf2a0df464364fb046208b32d3c70567290ed0c9d9ab50e4e420baa77e99e5c8071f85b292e8c6a0ed1a9565a980803bc3588ae5f189e1e5f22441173533d5d42b6d2c683fd8d83fa23bc91bce3f9636453238838242556e63104843752185a20fdb61240c6494af1a022c8599e9ce97ed546884f214d9a1597c88d6f7da1f7104804134d3007698bde223c34e3d5a35e1d2d7420d14a3f74609c125454ab27107eb547d73266297ab068201974c401b7678013168e450008c30f0001b3b628a24680a40002ef8b4b88540000001ea505523be98b8ce630299811f34e8792a023984cd22c0001e25270e5688990a0d4d5cc843ca40000001a1200017e322a17d16fb4e8113f81e114b12a98e28418368c00042e274c946a3ca2f81b9d3cbc00051b21e37c58e5c447d1d0015c00001712369311ad9508d497653a4807130a407b303bb9859deea09e1a848780000684af962c53793159fc400007c7000132989f855a4fb00009fd9e1890b1ab025001094310dc89d20fd660943547f8c0c330cc0000000a362f500004cd4a803744d3a0000eaa939108741858ef478073a97fd9255ec49f80f701ed78fdf5e36a576e1be877e5a7e4861738036882ddfc205988269b8759000245e001d806697a354398059200005103d3c2ad21de83e8508a573129cc0315d871763135c8f85c0a1dccf1407ea21200000000000afd1ee418e4905a143b98000889800013008443421c638c60c67000201d6f15f5d61d96ec87b95c51b9d8e11b8d660192d45095b60349e70b1193594ce2e0c58c4f899b845254e30fd28770ae26033e6dc4710d52976dc9d5c7845272019dc9f9181ec7064565e408875b9bb1c7976a92629864132140169495b070d3aa1c2f460536a0af227f377e06a3d4602d32a02f8350247b6b7e668321a2a281908bd14f93a84f280009f864489955f6393312be4ffe55551a0c405d407af7be1250933c7b82b3c25365c4bec18704ba6d4e611769099d15ae0f67e45421849681a0f065191559cb1835619f768d780113c93e69922be9ec8f1676c236e71f46220b3802a27bc0b45a5923169a9e5700025634a71bbc9b9138d82b1d91524427d378dc5a3bddca03891dd035f045e2bcc50d8f6d6976e913050002755000000000001c09040cfb919800054c556100000004085bea6b2c000101c0007d5d84c3db1b79909000076a
  | 46 => 0xf219707a02a89e849f62244ef6343c0005a2cd2c00012f43b9c8f70d29f06875800a01e4afa272d0048134aa75a8a15284ee31f4a359b61ca140f45a50430df4f53714d35e24593cc39883fd5fc9faa213559540f8e762b912782ab4000057192200000000e120c81574b71158676280e433e3386089996d5cc75593320001e4c69a547d5f9e75c959952608d501c3759eb95da0c2b47981d940054ea182546621c80005c4846893c625ba1e197c000242082d45e03226432252645935a4ca461496ce3e446bc7610bb9428543582eca0274a21750b500968368dc05504545189504b3ad594c5de57036a163e08c89ed33f48ec40000d4800001d8519c7720464cc04ad65c488fe76f64b03e21cb630510e5df72e9891f1764722981453f9381b67000053b91fca88595193d6a10bcf5ad1a2427805440e8cc112258ca734ac71d5c967ee56c1b8d8bdddba5b904c92c9d46915f89b25d6c6773265c9662c80008688c7b00c80000c143de28ad5e7232dcb021b13660001e754ee5c1633680000000000169097750f00004c7927d486c11f340e8420000000194d1ae0000000170c0006f0a5302f757e025e9e8e54f223366fd61e16d893676f0ff741eca15893d5754180bb6689c18a5c0205e4b0cbeb7ff673c25ee3ce1519ccb49ad7991d6946e6204000055a0b609300484d8c00009c48f96f10d8d18c983e72183397c014852140aaf952cc2200005680001acf92b14430000000916e76e92296e5513800019a1aa857c00007852104706a08d00025b1621c0000e4413b00002e455ac76504462209dc25b029fc000000081d103cc8b203436e5a810174aee7f28f417954e2cef90002099365c998402c000000076f13b9b8756f032801dd1381a7dfc647aca9200026e230a8e253dc9e7a99349a07a045b913480008d5d08c123d2d9000045900300c29dc67fe335c71f06e56358faa0fd41684212c700c609ce3776dda079567ded502b08c20599ea7528caab67783f32bc400064bc81e78dcc0f1e480003b50f7d19f80009f88317517da6278a081f9de5df529347986bc183393d00008eec0004b864b200000001c4c0003fca1d17b681b76975b3097822db7b9137b7420000673414365f43d482aa6303c693170001ba873f68331078000000285f6a749bd3360d75733543607c06de197caf23114e7b99bc91784e854d0a9cf2b903070417c06c0358df0d7baa8091dad982728d7d88624cdd45c823f000184f02740001a0e32a9341f1c000000000000000000000000096a179a40a000000055fc0001736349759c5c972d1199000090e0cc168946091140f340006a3d7bc2b089505e359c191d888552f951b0a6e6b690988831efde0d3d9c32400000000000fb58a5405272100000000f5a9075c223c2800076a000000000005c7c00000002d
  | 47 => 0x4e00001fb8a1d43b8c589618808c0c8565cdb470608b32f0e747fec00056eca393e4c9818d08ce300003e43b7db83673c7e21fb0cab4205fb80b1569b00001729c9a6d534b40001d1c40d9bed11d4cc57df886915c6af116590564cb84313e82ac1af6497969c6854b37804c4a413d0e269da5f1d830800062f87119c416dc468c1f11ed0559678cb851cddff2970d57d02b96499e18f58794e7d02f1c8d582852371a1a7e569d0b054f2db2663215d94155c2095c64c757d9d219209f0a9235058302259288ad01251526de472c000012a38008081e9552403c3fa65fa21725f53780d6c754a7a04b462886698cff7d38f256da247c2734d88357dce0135a6b36bd13594b3c00085fc2833534cc84f8df7e03ec88229f26dd5b5dd393cc07a2290a8473719dd975180001f180004a4e29c1444e1f29440004c05a2a12b0b6b42280007f3cc5470e87340f581089c6c60e7345ea08f65be9000244312de6df7cb8a6f68b23265b85a3ea19e22c0000ad01aac45d935234163ca4688e104a181dc454430c19d482979850dc8de26a41de395869e86ed1579c4539a5381c50458cfe49849d423a24f7668f1d664329a3f37c9c5f4f79a2e09289a10c1c53065910cc0000935826808e0b340000001906000000000000000000280000167e000000076e131b6e48000000000026be1d000000000001a82000048500010a02fbc84800020e6145a80762b00007990c24469d9e10774b5683edc0e15bd7c70000a5c09b00008f21caa87913d35240f1c6e195dd584144c2285d2f10cd03216a218f5799d073424d6093d45f494d26236c582849cfe7e84a593cd547a0852a81571443211a944d5776ad05ba0da60b800020f707b800098080008eac42439100001528f4300024e662d260944d103619385f97af110d24208ac6b91ed66a58252421058200014c7893267300025be4c540008af674b2469bba5234394000217895108a47d98512772077d4ddd2e7000066f59a24ad0001e91000284c9c71bfa07443fe200249600004878ee0e9e0000c1e7540ffd84a166653715db099c3e66dc4e6b4da0b7854f682a62913a60dcc27723f8adc4ce51fd049cab921189da8c787789d349575f568027c7d6eb99593da9348eaf0fc418775e16b7782593b4f15ece9cba37397ee16e0e900006e8d2561a4a8382e45ac69f80a245939690419cf640048000a0e960f7120ae973f9c661e14000000190d00000001f500002c880004561ae690340ad34cd0f52e29f2d822800020063b78739eeb120a87200000006e45af30001c29782000000009905aee0719088928881c00000026a52678d5d1c080008b707bc16840000d680004bd63f2903e527262ce5a0e68bb78778000028841057f862905ad81e66256bd37f664b4bc402d7a7cf2e8a15f035a0de6679346e242
  | 48 => 0x48ec32a00011a8457c1bb26d23dd227dd8540fe6f78044b3c9f3de3370226221edd2063e525430cd55857fd0df194211a5892d01d50167347c5586832b129194de56a800c00034500004e5de496db099f017896b00010ab5cb94562600ad4911669c000223488124785c8255a7edc015885c7f13c0830a0001b0e3948d83402094e49167837dc06fb072a1b62fc500f00006f747d000000007ab948800035ee2b39b2a3281db11c00000000740c3ea0000000000000000000000fedcf886394d53650000062e2d60915628888c0000001ee700004da000000062a57f77ed8d238bd08e40fa1545273c7171e08f972429a77000046b8a6800000002177d90dec04f41b52c7a28b36600000bb18800000aca47dc3928938ed01489d60000000000900005c90c099b5c0006f6579692c5ec60cf40000000ba37c417876c21c879e3000018480008722561000000057e63510000000206215b1b7cd9ca15873b4e3104465940004a04000837c2f700000009a39d9040e93ac6dd518c12c20367a982b541d00001a3400000023f4000205295c03dd21b636f7985b330bcda7c0000f1789f20ad1a440007a08a9ca00400064d8a2031c000023518a8642d7933428d015ce1da727f8f618241fd68014837696e5cd339d80b28640000001ca420ce16127f4f8a00010960001642651009a5c6c719545c299406da9a47f0000000241100000006a61c1400009c00000b2f6f810be000000059bd15405ecdeb08f80000001aa75ccc2d315c1e9354c000061f60d085519ba5108c6660a1de22d5560c9d805ca00fc19f016d9f2633d5b727ac31014313890d499097b5db356bac0008775dd340603f86cbe0239050b6a00024b6512d5c45bd5f02000139b08cc0000001afc7e0800070317fa1ff8000000211f4ca000000007155cc0da00001a3249b493900014151fdc84020e122a000000005600004bbe63a98d5a8e83b40003a345871f425871f7926e18695c36ade512818155541d95cd0c8a65816d66fc8f367430871f6168e922937c26181e3ce574ada0477600288169e203602422f8385a362c6400000024f9442400004584260000a61182232b000000000000001cfa1e775aa301000124b0000a
  | _ => 0
def gbK4 : Nat → Nat
  | 0 => 0x84b67418f210421f3a6cb108210f5d365884108bce7b2c420845d73d96210426c39ac0108211d5d464084109e2e032042084757518c210425b3a4c410821695d262084108eeeca9042084e57690821042b2bac8410821995964208410ccacaa1042086a46450821042f03828410821595d432084108eeeab0042084b474580210426a39ac010821741cd600841087ee8b0ca00843c745865004237b92c3280211b1c96194010acce5a0ca00853674c865004272392c3200214d5d441900108eee3b2a800846e72d944004236b96ca20021179cc65100108bae6328800846e721944004236b90ca200218b9516210010c5aa8b108008535751044004352b1082200216c5c04110010ae2ebb0e60085b274d8730042f1396c3980211e5da51cc010bc4e5a0e60085d27310730043a8a9863980216c9d321cc010ba4e610e600846e72d963004236b96cb18021471d1538c010a98e4a9c600865553986300432bb2863180211ddc7654c0108dce4328600846d72194300425a3a2c218021391c9610c010caaca18860085d1700c4300423dbaac2180216c1d1610c010bc0e4b0860085d273d0430042f1396821802196596310c010ba4e31886008671650c430043a8b28621802194594310c010ba4e418860085b274c8430042e939e4218021741cc210c010f806410860084b47458620042b2ba843100211ddc7654801087ce9b28400843d74d94200421f3a0ca100210f5d065080108bce6328400845d731942004316b24a4100218b5915208010acaea10840086a56408420042f0b804210021399ca64c40108eaea32620084757518f100425b3a4c5880211d5d462c4010da4c798620086d0630c3100423abb4a3080211e5d463840108f2ed28c20085e272d06100436931e6308021b418c3184010b64e990c200863765d91100423abacc8880212d9d264440109ace732220084e672991100431bb28c88802195d976344010d28c9b1a20084757598d100425b3a4c688021359ce63440109cce531a20086576518d100434bb20c688021a51906344010da6e031a200866765d891004352326c488021b118f62440108eaeb31220084b674989100426b39cc488021399ca6244010cceca31220086a7641891004352320c488021b1d8c6244010d88c6312200863464941100432a31ca0880219918a5044010d60c998220086d063cc110043703166088021ac1903044010da0c618220086e0620c1100431db2ec8880218ed946444010cb6cbb1a20084797598d100426d39cc68802196d946344010d36c831a20086986418d1004369b88c6880219ad976244010d90c7b12200866b651891004354320c488021b218c6244010d60c9b0a20086d063d851004370316c2880211e9da5144010cb0c728a20086d063945100436831e6288021b418c3144010
  | 1 => 0x5404317322c42a0219398d6215010c9ac6b10a808655639845404237394c9298211b5ca6494c1087ce9314a60843d7498a530430eb98c8a98218bd936254c10c58c9b12a60862f641895304316320c4a98211bdc96154c108d8e4b0aa60863764185530431a320c2a982199d886154c10cc8c430aa60863b64181530431c320c0a98219ad886054c10cd0c4302a60867061181530422fbb2a629821875915314c10c9aa6b10a60862e649885304317322c4298218b5916214c10c6ac9308a608665629845304237396cba18211b5cb65d0c108dce432e860846d7219743043172a2c5a18218b55162d0c108eaeb30e860851d731524304296b90a921821471d15390c109c8e4b0c860843f745954304237b92caa18211b1c96550c108dce432a860846d72195430421f3b4a8a18211d5d46150c10caaa630a860843d76d50430421ebb0a821821475cc5410c10a5ae42a0860843f7458f520421e3a2c7a90210f9d3615481087ae9b0aa40843f74581520421e3a2c0a90211bdd95214810c5ac8a90a40864d63548520430f324c629021875926314810c3cc8b18a40861d6458c5204326392c6290218b5926214810c9ac7310a40865563984520422f398cba1021175cc65d08108eaeb30e840845e73196420422eb98cb210211d5d661908108bee6b2a840845c73595420422f398caa1021175cc6550810a58e4aa2840852c74549420423aba8c2a10218d5506150810ccaa430a840847975181420422f398ca21021175cc6510810c5ecaa10840862d6550842042d438284210210f9d065cc81087ae832e640854c7254f3204296ba0a599021535cc52cc810968e8b0e640843e74d96320421eba6cb190210f9d0658c81087ae832c640862d6494a3204316b22a5190211d5d6618c8108f2eb304640843f74595320421e3a2ca990211bdc9654c81087ce832a640843d7419532042373b4a4990211d5d4614c810caaa630a640847975181320421f3a0ca190210f5d0650c8108daeda90640846d761483204296ba0a419021535cc520c8108dce5324a20846d72992510421f3a4c5288210f5d262944108bce7b2c820845d73d964104237396cb208211b5cb65904109b0e6b0082085a572990410423bbb2a8208214d5d44310410a6aeba10820863565d08410431ab2a84208216c1c142104108eeeab0082084d4735804104272392c020821741cd60104108eaea32662084e67219331042b8baec1988210f9d3658c41087ae9b2c620846e72d963104236b96cb18821555c5530c4109cce532062084757519031042aabacc618821555d6530c4108eeeca9862085577654c310432bbb2a618821c5dd1530c410e28e8a9862087477254c31043a2392a618821d41c1530c41096ce9310620847775580310425a3a2c018821391c9600c4108eaea31e42
  | 2 => 0xc6a02218715063501108bceda9a808845c76d4d404422f3b0a6a02211b9d76250110c5ea9b12808862c54d894044327a9ec4a02219314f62501108dcea312808862f5418940443162a0c4a022193d4c6250110c98a6312808846e76d4940442363b6a4a022193d8f5250110c98c7a92808846e7614940442363b0a4a022193d8c5250110c98c6292808863454d85404432ba9ec2a02219514f6150110ccea5b0a808866452d85404431baa0c2a02218d1506150110caea630a8088654531854044333a90c2a0221991486150110c5ea9310808862c549884044327a9cc4202219314e6210110c5ea8b10808862c545884044327a9ac4202219314d62101108deeda90808846d76d484044237bb0a4202211b5d85210110c68a930e6088654539873044332294c3982218d15161cc110ca8a6b0e6088664525873044237b92ca982211b1c9654c1108dcebb12608862f54d8930442373a8c4982218bd50624c110c58a8312608846e76d4930442363b6a4982218bd93524c1108dcec292608846c761493044317b20a4982218b190524c110c6ea9b0a608863454d853044333a96c2982219914b614c110c6ea830a608863454185304432ba98c2982219514c614c110ccea430a608866452185304431a2a4c3902219514e61c8110cc8a530e408863454587204432a29ac3902219914961c811087ce9b2a408843d74d95204422eb9eca902210fdd16548110878e8b2a408845f73595204421f3aec8902210f9d4644811087cedaa2408843c76d51204421f3b0a8902210f1d854481108bcebb1a408861f54d8d204430e2a6c690221179d46348110c3ea831a408861c5418d204422f3b6a690221171db5348110c3ec9a9a408861c64d4d204422f3b0a69022187d905348110c38c829a408862f64d492044316326a49022193d8f5248110c98c7a92408862f641492044316320a49022193d8c5248110c98c6292408863754d85204431a2a6c29022195d4f6148110ca8a7b0a408866452d85204431baa0c2902218d1506148110caea630a4088654531852044333a90c29022199148614811087eedaa0408843d76d50204421fbb0a8102210f5d85408110c3cc9a98408861d64d4c204430f320a610221875905308110c5cc9a90408862d64d482044317320a4102218b5905208110e36a829e20887185414f10443a429ea588221ca15052c4110e90a629620885567395210442b3394a908221c51535384110a6ce929c20885667294e104438baa0a708221c51505384110e48a9a94208874453d4a104429b3a4a508221559ce5284110e4ea829420887245414a10443a3a98a508221d114c52841108dee4b1ea80846c7258f5404237396c2aa0211b5cb615501087eecaa0a80861d5458c5404316aa2c42a021879916315010c9cc7310a80864d63988
  | 3 => 0xcf65909108eae3b2c848845f73596424422e39acb21221179cf65509108bae7b2a848845f73595424422e39acaa12211ddc565509108f6e0b2a848852e72d5142442973a6a4a1221179cf65109108bae7b28848845f73594424422e39aca212211ddc56510910a5ae42a0848852d7414842442973aa84212214b1d54210910c5ccaa10848862c655084244387a9a8421221c314d421091087ce9b2e648843d74d97324421fba2cb992210f1d165cc91087ce9b2c648843d74d96324423cb86cb192210fdd1658c910878e8b2c648843e74196324421eba0cb192210f9d6648c910878eab24648843f76d52324421ebb6a9192210fdd8548c91087aec2a4648861e64d4e324430eb26a71922187990538c910c3ac829c648862e64d4a3244316b26a5192218b990528c910c5ac8294648843e74d95324421eba6ca992210fdd1654c910878e8b2a648847b70595324421f3a6ca192210f5d3650c91087ee8b28648843c74594324423b3acc2192218d152610c910ca8a7308648866452984324431a2a2c2192219514d610c910cc8a4b08648846e7598b4144317aa4c5a0a218b15262d0510c9ea7316828864c5398b41442363aac5a0a218bd5162d0510c58a8b16828864f5358b414432629ac5a0a211bddb52d05108daeda96828846f7614b4144236bb0a5a0a218e15260d0510cb0a7306828865853583414432c29ec0a0a219a14b6050510c76a83028288658531814144334290c0a0a219614e60cc510cb0a6b06628843e75d91314421f3a8c898a210f9db544c51087cec2a2628861f64d4d314430e326a698a2187d90534c510c38c829a628846e75d893144317aa6c498a218b153624c510c9ea7b12628864c53d8931442373a8c498a218bd50624c510c58a8312628864f531893144326298c498a211b9db524c510c5ec9a92628862c64d4931442373b0a498a218bd90524c510c58c8292628863b54d81314431c2a6c098a219614f604c510cd6a5b02628866852d81314431daa0c098a218e150604c510cb6a6302628866b521813144334290c098a21c5d51310c510e28a89886288747524c431443a22926218a21741c1310c51087ceb326428843c75593214421fbb6a990a210f5db54c851087eec2a6428843d76153214430f326a790a218759353c8510c3cc829e428861d6414f2144317326a590a218b59352c8510c5cc8296428862d6414b214432c29cc190a219a14a60c8510cb0a6b06428863854d81214432c29ec090a218e1506048510cb0a6302428866b52181214431a2a4c3a02219514e61d0110cc8a530e808863454587404432a29ac3a02219914961d01108bae7b2a808846e72d954044236b96caa022117dcd65501108dee4b2a808846c72595404422f3aec6a022187d536350110c38a9b1a808845e7518d404430faa0
  | 4 => 0x3cca2a0a68854e7299053442a6b94c829a21555c46414d10a3ce9310a68851d7498853442aab88c429a2147dd16014d10a38e8b00a68854f7258053442a6392c029a2147dd11014d10a38e8880a68846f725974344236392cba1a211b9c865d0d108dae432e868846e7598b4344317aa4c5a1a218b15262d0d10c9ea7316868864c5398b43442363aac5a1a218bd5162d0d10c58a8b16868864f5358b434432629ac5a1a211b9cb6590d108dae5b2c868846f725964344236392cb21a211b9cb6550d108dae5b2a868846e72d944344236b96ca21a211bdc96510d108d8e4b28868847675984434431a2a4c221a219514e6110d10c68a8b08868865453584434421fba2c7a92210f1d163d4910a9ce72a6a48854d7395352442a7b9aa9a9221531cd54d4910e1ea9a9ea48870c54d4f52442973a4a7a92214b5d253d4910a5ee8a9ea48852c7454f5244387aa0a7a9221c315053d4910c5ec9326a48852f7458f52442963a2c7a92211b9db43d49108daeda1ea48852f7458752442963a2c3a92214b9d360d4910a5ae9b06a48854e73d8352442a6b9ec1a922187d526394910c38a931ca48861f5458e524430e2a2c729221879935394910c3ac9a9ca48861e6414e524430eb20a7292218b9935294910c5ac9a94a48864e63d4a5244326b1ea529221879926394910c3ac931ca48861e6458e524430eb22c7292218d9916194910cacc6b0ca48865a63582524421f3b6a8a92210f9d85454910c3ea9b1aa48861c54d8d524430faa0c6a92218715063549108bceda9aa48861f64d4d524430e326a6a9221179d85354910c3ec829aa48861c6414d524430fb26c6a9221871936354910c3ec831aa48861c6418d5244317b26c4a92218b1936254910c9ec7b12a48864c63d89524431bb26c2a92218d1936154910caec7b0aa48865463d85524431c326c0a92219618f60549108deeca90a48852f7454852442963a2a42922153dcd5214910a98e6a90a48852e749885244296ba4c429221539ce6214910a9ae7310a48843e74180524421eba0c0292218b99754149108daed2a0a48854e7395052442a6b9ca8292211bdd95414910a9ee6aa0a48854c735505244317328a829221939975314910e1ea9a98a48870c54d4c5244236bb4a6292214b9d25314910a5ae9298a48846f7654c5244297ba2a6292214b1d15314910c9cca298a48870f5414c52443862a0a6292218b5906414910a5ce9b18a48852d74d8c52442b2b88c6292211b9db43149108daeda18a4885667110c52442b2b8886292214b9d36114910a5ae9b08a48852f7458052442963a2c02922153dcd6014910a98e6b00a48852f7444052442963a2202922153dcd1014910a98e6880a48845e73d97424422eb9ecba12211d5c765d09108bee6b2e848845c73597424422f39ecb21221175
  | 5 => 0x84e672193318432d298c098c219654c604c6109cce5320630847576d4c318426abb6a618c21749c3530c610aaaeda98630865576d4c31843a3396a618c21d15cb530c610ea4e1a9863085d27014c318425b3a4c418c212d1d1600c6109c8e4b00630862d6494b2184316b22a590c218d59664c8610c6acab2643084b67418f2184359324c190c214b5d052886108dced292430846d76d482184296ba0a410c21695d262086108eaeda9043084e576d4821842f1386a410c21695d05208610bc4e029043085667590821843523228410c21599d43208610968e8b0043084d4735802184272392c3204218b9516210210c5aa8b1081086a562104408425a3a2c3104218b5925208210c5ac8a9041086a5640842084273394c9884212d9d262c42108dee4b1ea88846c7258f5444297b92c7aa2214b1c963d5110c5ec5316a88852f725875444296392c3aa221479cf60d5110a3ae7b06a88852e72d835444296b96c1aa22187d526395110c3ea8b1ca88862f5498a5444317aa2c52a2219398e6295110c9ac7314a88864e6358a5444326b1ac52a2219598d6195110cccc4b0ca88865a63582544430fb26c6aa22187d906355110c5ec9b12a88864f63d89544432631ec4aa2218bd906255110c9ec6312a88864c63189544432bb1ec2aa2219518f6155110ccec5b0aa88866462d85544432c31ec0aa2219a18b605511087eecaa0a88851f73550544428e39aa82a2214bdc95415110a58e4aa0a88851e73990544428eb9cc82a2214b9ca6415110a5ae5320a88852e72d8c5444296b96c62a2214d5c46315110c5ac4310a88852e72d845444296b96c22a22147dcd6015110a38e6b00a88852f725805444296392c02a221539ca54d4d10a9ae52a6a68854f7255353442a6392a9a9a21539c864d4d10a9ae4326a68851e7418b534428eba0c5a9a21479d361d4d10a3ae9b0ea68854e72d8753442a6b96c3a9a21479d360d4d10a3ae9b06a68854e72d8353442a6b96c1a9a21879935394d10c3ac9a9ca68862f5498a53443162a4c529a2193d4e6294d10c5ea8b14a68862c5458a5344327a9ac529a218b9926294d10c5ac9314a68862e6458a5344316b22c529a218d9916194d10cccc4b0ca68843e76d51534421f3b0a8a9a218bd536254d10c58a9b12a68862f5418953443162a0c4a9a218bd936254d10c5ec8312a68862c64189534431bb26c2a9a218d1936154d10ccec5b0aa68866462d855344335b16c0a9a219a18b6054d108beeca98a68851f7454c534428e3a2a629a2153dc95314d10a98e4a98a68846e729905344236b94c829a21479d26314d10a3ae9318a68854e7298c53442a6b94c629a210f9d26214d1087ae9310a68861e65d50534422ebb4a829a21539ca5414d10a9ae52a0a68845f7655053442a7b92a829a21531c95414d10c
  | 6 => 0x2c430f322c7a96218759163d4b10c6cc930ea5886356498752c432b31cc3a96219558e61d4b10a5ce9a94a58862d64d4a52c42a739ea5296218b1c96494b1087ce9b1aa58843d74d8d52c42973a6c4a9621539cf6254b108deeca90a58852d7498852c422f398cba1621175cc65d0b10a3ce7aa6858852e72d5342c4296ba4a5a1621179cc6590b108bae632c858852d7295242c42973a6a521621539cf5290b108bce732a858845d7399542c428f39ea8a16214b9cb5450b1087cec2a2858852e74d4942c42a739ea4a16211b9d85250b108bce7328858845d7399442c4296b94a8216210fdd95410b10a5ae9290858846f7654842c4297baa84216214b5d54210b10c5ccaa10858862c6550842c42d438284216210f9d065ccb1087ae832e658852d7494b32c421f3a6cb196210f5d3658cb10c3cc929c658861e6454e32c421f3a6ca196210f5d3650cb1087ce9328658843d7499432c4296ba4a4196214b5ca5490710a5ae52a083884d87358041c42e83826218e214b5d25288710a5ae929043884d87358021c4296b94a9a0621479cf5490310a5ce5aa4818843e7695140c4296b94a8a0621879506350310c3aa831a818862e5418940c4316aa0c4a06218d9506150310c6aa830a818843d76d5040c428f39ea8206214b9cb5410310c5ea8b10818862c5458840c4296ba4a5906214b9d35288310a9ce7a94418846e7694920c4296ba4a4906218b1925248310c98c7292418862c6454920c432631aa490621999486148310ccaa430a418846d76d4820c42973a6a4106218b5935208310a9ce7a90418862d6414820c4237396c6aa4211b5cb635521087eecaa0a90862d545885484317322c42a4218b99262d4e10c5cc8b16a70862d6458b5384335314c1a9c219a58a60d4e108dce5324a70846d72992538421f3a4c529c210f5d26294e108beeca98a70846e72d974384236b96cba1c211b9cb6590e108dae5b2c870846e729964384236b94cb21c21391c96190e10a3ae72a0870843e74d8d528421eba6c6a94211bdd95214a10c5ac8a90a50862d64988528422f39ecba1421175cf65d0a10c6ca8b0e850845e73d96428422eb9ecb21421999496190a108bce732a850845d739954284296392a8a14214b1d15250a10c5ecaa10850862d65508428421f3a6cb994210f5d365cca1087ce932e650843d74997328425a3a2c3994210f9d3658ca1087ae9b2c650843e74196328421eba0cb194210f9d2654ca1087ae932a650854d7394832843172a2c5a0c218b55162d0610ccacb31683086656558b4184371314c1a0c214b5c8549061087ced2a2830843d76d504184296b90a820c21695ca64106108eaedaa083084b576d5041842d9386a820c21695c85410610b64e02a083085367510c418429b3ae8420c21351cd60106109c8e4b00830
  | 7 => 0x8108414b5d65408420c5cc8aa0421062c645502108317bb2a8108418b1d95408420c5aa9318421062d5418c2108316aa4c210841c95526108420e4aa928842107265454421082563a2c0108418b5516008420998e6b00421046d7610a5008296bae85a00418b59742d0020c5aa9314801046f7558a4008316aa2c5200418bd944290020c3ca9b1a801061d54d8d400830f2a0c6a0041875506350020c5ca9b12801062d54d8940083172a0c4a00418b550625002095ceda12801052d75d094008317b2e84a0041a318f4250020c6ca9b0a801063554d85400831b2a0c2a00418d5506150020d4e8430a801062e545884008316aa2c4200418b5944210020b52e0210801046f765532008317322a9900418bdd954c8020c58ecaa6401062d5498f2008316aa4c3900411b5da52880208f2ed294401043e76951200821e3b4a8900410f9d95448020c3ca9b1a401061d54d8d200830f2a0c690041875506348020c6ca9b0a401063554d85200831b2a0c2900418d5506148020c5ee9b2a401062c74d952008317b2ec8900411b5d6644802095ce932240104ce73991200827338cc8900418bd946448020c5aea322401046e76d512008316326a8900412b1da5448020a5aeb2a2401062f6595120082363b2a8900418b1915448020958ecaa2401062f655512008317bb2a8900414b9d95448020a58ecaa2401062c7655120082163b2a89004193d976348020d18c9b1a401070d54d8d2008316aa0c69004193d946348020d1ec831a401068c6418d2008386aa0c69004193d506348020d1ca831a401064d5418d2008346aa0c690041835506348020ccecbb0a40106a464d852008392aa6c290041b118f6148020c5aa830a4010667651852008353b20c290041a91906148020e4aa830a40106c7631852008362318c29004199d506148020d4ca830a4010665541852008352aa0c290041895506148020c5aa9b02401062c64941200831dba6ca900418e1d36548020c76cbb22401063b65191200831db2ca8900418ed955448020cb6cbb1a401065b6518d200834c320c690041aa1936248020d90c7b124010729549492008339b2ec2900419cd946148020d60c830a40106d0631852008371b10c2900419398e62d5310c9ac7316a98864e6358b54c4326b1ac5aa6219598e61d5310caac730ea9886666298754c4332b14c3aa621479cf5495310a5ce5aa4a98862f5458a54c428f39ec8aa6214b9cb64553108dce5b1aa98846d72d8d54c421fbb2a82a6214b5ca6415310a3ce9a9ca78854e72d4e53c422fbb2a629e210f9d26214f1087ae9310a78846e72d9743c4236b96cba1e219394e62d0f10c9aa7316878852d7295243c4237396ca21e211b5cb6510f108dce5328878846d7299443c4296b94a821e218b5ca64d4b10c3cc931ea58861d6498f5
  | 8 => 0x9541502087ee8b0ca61043c74586530821ebb4a8298410fdd95414c208beeca98a61063654984530831aaa4c2298418d9516114c20c6aa8b08a610655535845308316aa4c5a18418b95162d0c20c5aa8b16861062d5498a4308316aa2c5218411ddc56550c208e8e2b2a861051c735514308316aa6c4a18418b5506250c20c72a9b02861051d7395043083173a2cba10418b59654d0820c5aa931e841062d6590f4208296ba887a10418b59443d0820c5aa930e841062d54583420831caa2c1210414b5c95410820c5ecaa10841062d65508420831d2a2c0210414b5d66410820c5acb320841052d759504208237bb2a8210418b9915410820a5eecaa0841062f765504208316aa4c6210418b55261108208deeab00841062d54580420826639ac021041391c56010820d54c8b00841046d751933208273388c9990411bdd954cc820c5cc8aa6641062d655533208317bb2a9990418b1d954cc820e1ee6aa6641070c735533208316aa4c3990418b55160cc82087aeb324641043f75592320821ebb4a9190410fdd9548c820e1ca8990641046d7599032082a6b9ea8190414b5d6540c820c5cc8aa0641062c645503208317bb2a8190418b1d9540c820c5aa9318641070d5498c3208386aa4a619041c3951530c820c5aa930864104ac745803208316aa2c019041391c5600c82087ee8b1ca21043c7458e510821ebb4a8288410fdd95414420c3ca9318a21061d5498c510830f2a2c6288418755163144208eeeca88a210655635445108316aa4c5a08418b95162d0420c5aa8b16821062d5498a4108316aa2c5208414b5d742904208bee6b2a821045c73595410829a38aa8a08418b5536250420c5aa8312821063954d81410829ab8ca8208414b5d74210420c5acba10821043e74997310821eba4cb988418b55262cc420c5aa8b16621043e74996310821eba4cb188418b552628c420c5aa8b14621043f74595310821e3a2ca988410f9d0654c42087ae832a621043d75d91310821eba8c8988410f9da544c420878ed2a2621043e76551310821e3b2a898841551c5534c420c5ca9b12621062d54d8931083172a0c4988418b550624c420c9ca631262106646294531082aa39aa2988418e953604c420c72a9b02621063a54181310831caa0c0988419694c604c420cb2a63026210672511813108338a88c0988410f9d2650c42087ae93286210657654c4310832ab2a6218841c5951310c420e2aa898862105d0704c4310821ebacc9908410fdd564c842087aed2a6421043f765532108236ba8c910841339cc64884208deecaa4421062e645522108316b2aa9108418bdd95488420c58ecaa4421072771552210839238aa9108418b55263884208daea31c42104ae7418e2108316aa0c7108418b5516088420e4ca8908421046d7599021082b2b8ea
  | 9 => 0x8a6b10829062c65508414838629a8420a41999885110520ccac4288829072542144414821fba2cb98a410f1d165cc52087ee8b2c629043c74596314821f3a6ca98a410f5d3654c52087ce932a629043d74995314821f3aec898a410f9d4644c52087cedaa2629043c76d51314821f3b0a898a410f1d8544c520c3ec9a9a629061c64d4d31482ab38ea698a4187d90534c520c38c829a629062f54d8931483162a6c498a4193d4f624c520c98a7b12629062f5418931483162a0c498a4193d4c624c520c98a6312629063764d45314831a326a298a41559cf514c520ccec5a8a629066462d45314831bb20a298a418d190514c520ccec428a629066462145314831daa6c098a418e153604c520cb0a7b02629067051d81314831daa0c098a418e150604c520cb6a63026290658531813148339a88c098a419c144604c52087ee8b28629043c7459431482aab88a618a411b9d6620c52095ae9310629062c54988314832629cc418a418b151620c520c98a6b106290555731443148333310a218a4199588510c520aacea9886290554754c4314832b32a6218a4195195310c520e2ea89886290714544c431482e83826218a410fddb54c852087aedaa6429043f76153214830f326a790a418759353c8520c3cc829e429061d6414f214831b320a390a418d59051c8520ce0a3304429063854d81214832c29ec090a418e1506048520cb0a630242906735118121483162a4c5a02419314e62d0120c58a8b16809064c5358b404838629a85a02419998851d0120ccac428e80907254214740482973ac8520241c314e4290120e4c8428c809062f5418940483162a0c4a02418b1954250120b50e0a12809047675d85404831baa6c2a02418d1536150120caea7b0a809047675185404831baa0c2a02418d1506150120caea630a8090654531854048352a10c2a02411d9db5150120caec7a8a809066762d454048332316a2a02411d9d85150120caec628a8090654631454048333b10a2a0241991885150120e4a8428a80907185414f20483982a0a390241d414c51c8120a9ce72a44090566719522048316b20a9102418b5d85488120e18a9a9c409070f5414e20483862a0a71024193d905388120c9ac829c409072454d4620483a229ea310241c9d505188120e48a828c40907475314620483a2298a31024199d905188120ccac828c409052e72d8e540830eb18c72a0414b9cb6195020c6ac230ca81052e72d8d5408297394c6aa0414b1c96355020a6ee2b1aa8105347158d540829c382c6aa0418758c6355020a3ce7312a81051d73989540829b38cc4aa0414d5c66255020a5ce6312a81052e711895408297396c2aa0414b9ca6155020a3ee6b0aa81051c735855408296392c2aa0414e1c16155020c6ac230aa81062c629815408316310c0aa0410fdd
  | 10 => 0x70c53508424832c29cc1992410fddb548c92087aedaa4649043f76152324830f320a71924187590538c920c70a9b02649063854181324832da98c099241559ce54d4520aaae72a6a2905577355351482aa39aa9a8a41c95c854d4520e2ea9a9ea29071454d4f514829b3a4a7a8a414d5d253d4520a6ee8a9ea2905347454f514838baa0a7a8a41c515053d4520acceb216a2907245490b51483a229c85a8a41c915142d4520e88a6a16a29056572193514829b3a6c7a8a414d5d363d4520acae5b1ea29057170d8f514832bb1cc7a8a41599cb43d4520acae5a1ea2907254210b514829b3a465a8a414d5d232d4520a6ce9b06a29053574d8351482ab39ec1a8a41555cf60d4520c3ea931ca29061c5498e514830faa2c728a41871516394520c3cc9a9ca29061d64d4e514830f320a728a41875905394520c6cc9a8ca29063564d46514832b31ea328a419558f519452087cedaa2a29043e76151514830faa6c6a8a41871536354520c3ea831aa29061c5418d514822f3b6a6a8a4187d935354520c38c9a9aa29045e7614d514830fb20a6a8a418719053545208eeeca88a29053774544514829a3a2a228a4155dcd5114520aa8e6a88a29043f7458c514821e3a2c628a418d9975414520e4ee5aa0a2904757695051482ab39ca828a41555ce54145208eeecaa0a2905577355051482aa39aa828a418d9945414520e4ae42a0a29065665d4c514838baa6a628a41c515353145208eaed298a2905367494c514829aba4a628a411ddd95314520a6ee8a98a2905347454c514832b328a628a41c5d505314520e28a8298a290566759085148393aa48428a41c91524214520e8ea7210a290744539085148393aa28428a41c91514214520e8ea6a10a2907445350851482b2b94c828a41595c86414520a6ee8b18a2905347458c51482b3b92c628a415cdc16314520caac6318a2905657218c51482b33968628a41595cb4314520acce4218a2905657210c51482b33848428a415cdc14214520ae0e0a10a290727745085148393b228428a41c91914214520e4c86a10a2907244350851483b1b828428a41591c14214520ec0e0a10a29072542108514829b3a46428a414d5d23214520ae6e0990a290570704c8514829bba2c028a414d1d16014520aaee6b00a29055473580514829bba24028a414d1d12014520aaee6900a29055473480514822fb9acba0a41171cd65d0520c5ea9316829062c5498b4148327a9cc5a0a419314e62d0520c5ea8b16829062c5458b4148327a9ac5a0a419314d62d0520cccc5a8e8290666621474148332b10a3a0a4117dcd65905208b8e6b2c829062e6550a414838629a8520a41c950851905208bce7b2a829045d73d95414822fb9aca20a41171cd65105208dceb310829062c54988414832629cc420a418b1516210520c9
  | 11 => 0x88297ba2a210c41789c05108620958e8b0043104cc7358021882563a2cb904414bdd165c8220c58c9aa6411062e645532088297b92c7aa2414bdc961d5120a3ce7b06a89051d73d83544829b38ec1aa2414d5c760d5120c3ea931ca89061f5458e544831baa4c32a2418dd516195120c9cc6b14a89065663986544832ab1cc32a2419958a6195120cacc6b0ca89065563586544831bb26c2aa24195d8f6155120ccec5b0aa89063764185544832bb18c2aa2419518c6155120ccec430aa89067061d81544821fbb2a82a24147dcd5415120a38e6aa0a89053771550544829a38aa82a241479ce6415120a3ae7320a89053671990544829ab8cc82a2414b5cb6315120a5ae4318a89052d72d845448296b90c22a24147dcd6015120a38e6b00a89053771580544829a38ac02a241559c654d4d20aaae32a6a6905577155353482aa38aa9a9a41c35c854d4d20a9ae4326a69051e74d87534828eba6c3a9a41535cb61d4d20ab2e1b0ea69065761987534828f3a6c1a9a41475d360d4d20aace3b06a69055571d83534830f326a729a41875935394d20c6ea930ca69063454986534832ba9cc329a418dd516194d20c68a8b0ca69065753586534821f3b6a8a9a410f9d85454d20c6ea9b0aa69063454d85534831baa0c2a9a418d1506154d208beeca98a69051f7454c534828e3a2a629a4155dc55314d20aa8e2a98a69043f74584534821e3a2c229a41879975414d20e1ee5aa0a69045d7695053482ab38ca829a41555c65414d208beecaa0a6905577155053482aa38aa829a41879945414d20e1ae42a0a69054d7299053482a6b90c829a4147dd16114d20a38e8b08a69054f7258453482adb82c229a41535c86114d20caac2308a69051f74580534828e3a2c029a4155dc56014d20aa8e2b00a69051f74480534828e3a24029a411ddc565d0d208e8e2b2e869062f5498b43483162a4c5a1a4193d4e62d0d20c98a7316869062f5458b43483162a2c5a1a419314d62d0d208eee2b2c869047471596434823b38ecaa1a411d5c76550d208eee2b2886904747159443482373acc421a418b1526210d20c98a7310869062c54588434832629ac421a418e15260d0920c5ee932c849062e65d5242482a739ca921241599c65490920c9ccba9c849070c54d4e4248327328a721241c3d505390920e18a829c849062c54982424832629cc1212419614f6050920c76a830284906585318142482973aec8a1241539ce5450920acce32a2849046e7615142482973b0a8a12418b9d85450920a5ce62a2849052e7115142483862a6a6a1241c3d505350920e18a829a849070f7414d42483863a0a6a1241c3d905350920a5ceb21a849070c5390d42482963a886a1241c314c4350920e90a7b02849064c531814248355b20c0a1241d214c6050920e1ea6a108490
  | 12 => 0x190431bdd5610c8219ceeab086410e67755843208672382c2190430fdd16394421878e8b1ca210e2e6450a5108716aa4c520843179cf65104218bae7b288210c5e73994410862eb9cca208438b1954210421c9aa73146210c3e74d94310861eba6ca188430f9d2650c42187ae93286210cad7498831086e838262188432b5d063c84218daed2944210d2d7494a210863abb4a510843695d252884218deeab224210ccc735912108674382c8908431b5d6634842195ae9b0a4210ce676d052108752b208290843391d93148421b48e898a4210ec4634c521086f03826290843699d252484219ccec2124210ce6768c921086d33a4649084317dcd64940218b8e6b24a010c3f7458e500861e3a2c7280438b9c86454021c5ae4322a010e1f64d8d500870e326c6a804387d906354021c38c831aa010c6e76909500871632484a80439318e4254021c58c8a12a010e4c63509500863dbb2a028043479cf5495320a6ce3aa4a99043f7655054c828f3a6a729e41559c75394f2087ee8b0ca79043c7458653c822fbb2a629e419394e62d0f20c9aa7316879047671d9443c823ab8eca21e411d9c66510f208eae3328879058e73d5142c82d338ea8a16416a5c35450b208dcec2a285904ae7615142c82973b0a8a16418b9d85450b20a5ce22a285907297015142c82973a4a6a16414b9d64350b20e1ca621a859062c5418142c8354a12c02164187992538cb20c3cc8a9c659053674d4651c82ab39ea328e410fdd16394720878e8b1ca39062e6450a51c823bbb2a228e419998a51d0720cccc4a8e839062e6550a41c822f39eca20e41175cf65107208bce7328839045d7399441c8392a14a220e410fdd1654c720878e8b2a639043e74d9431c821eba6ca18e410f9d2650c72087ae932863905557194c31c8256ba4c418e41555ce510c720aaeea9886390555754c431c82e83826218e418d99251c8720c6cc8a8e439043f76550548822fbb2a629c411d9c76590e208eae3b2c871046d76d504288256bb6a8214416a9c35410a20a5aedaa0851062d76d504288395386a8214416a9c05410a20c5ea9308851062f54580428826639ac021441391c56010a208daeb32665104e6711933288297ba2a7994412b1d1650ca20a5ee8b28651054f735503288266bb6a619441729c3530ca20a5ee8a9865105ca7014c32882563a2c019441391c5600ca20c9ac6194a31047776544518822f39ecb20c41175cf6590620c5ea9314831043e74d97318821eba6cb98c410f9d3658c62087ae9b2c631043f74595318821e3a2ca98c410fdd1650c620878e8b2863105d0704c43188236bacc910c41339cc6488620c5cc9aa443104ae7418e2188297ba2a310c412b1d16508620a5ee8b28431062c64d5021882b3b8aa810c41595c653086209caeda8843105e270d4421
  | 13 => 0x53cca2195ee8b0e6510e55531853288672b8ec8194431b5db540ca21a9ee6aa06510c6d76d4c3288697ba2a6194438b951621062195ae93106310e4e5358831886e83826218c438b59664c8621c5acab264310cad7418f218871ab2cc990c438d59564c86218d8eca12a110c7b76540508870fb20c6aa2439318f6255121ca8c7b0aa890e5b63d81544872c31ec0aa2438ed906055121cb6c6302a890e58631815448735b10c0aa2439cd84605512187eecaa0a890d1c73550544869c382a82a24317dcd60151218b8e6b00a890c3f74586534870e326c6a9a438bd936254d21c58c9b12a690e3464d85534871db26c0a9a438e1936054d21cd6c5b02a690e3b64181534871c320c0a9a4396d8c6054d21cd6c4302a690e7361181534862fbb2a629a43471d15314d21ab0e0a98a690c3f74580534861e3a2c029a431e9c365d0d218f2e1b2e8690e4c5358b434867238ac5a1a431e9c36590d218f2e1b2c8690c6e7598a434863db82caa1a431e1c16550d21c68a8b0e8490e2e65508424872a29ac3992438bd5162d0521c58a8b168290d2d72952414868e39aa920a434e1c154905218bee6b2a8290c3e761514148696b94a820a434d5c6541052187eecaa08290d1c73550414869c382a820a430fdd1654c521c38c9a9a6290e1c6414d314872629ec498a4396d4c604c521cb0a63026290dd0704c431486a639aa910a435a1c154885218f6eca80a090d387454050486ac39aa02824317dcd64141218b8e6b20a090c3f7458c504861e3a2c628243931c963d5021c9ac7316a810e5563987540868f39ea92a043479cf645502187eecaa0a810c5f73580540862e39ac02a0438b59262d4c21a3ce9a9ca610d1e74d8d530862fbb2a6298430f5d26214c21a5ae9310a610c3f74580530861e3a2c0298439394e62d0c21c9aa73168610ce57198b430863db82caa18431e1c16550c218daea3128610c7575185430863d380ca218431e5c06510c21a3ce7aa68410c6d7614e4208637baac32104339dd56190821cceeab0c8410ce470586420868f39ea8a10434b9cb545082187cec2a28410d8e73d5142086d338ea8a10431b9d8545082195cec2a28410d2e7615142087173b0a8a10434b9cc5450821a5ce22a28410f26711514208696b80a8a1043395c46350821a5ce929a8410c6e7614d42086973ac86a10434b1d44350821b4ce221a8410e2c54181420861fbb2a821043a950a61108218daebb266410ce7715933208636bb6a999043535cf54cc821a5ae9a9e6410caf74587320861f3a6cb190430f5d3658c821c3cc929c6410e1e6454e320872aa9cc3190430f9d3650c82187ae9b286410ce571d903208636bb6a819043535cf540c821a9aeb3186410d2d74d4c32086a6baca6190431bdd9530c821a9eeca986410e4f7654c32086a6382a6
  | 14 => 0xe43026218ed272181310c768b90c098863b41c8604c431da6a43026218ed252181310c768a90c098863b4148604c431da4843026218ed142181310c768210c09886335dd931d4031ba0e098ea018cd4764c6500c6e838263280630fdd16294031878e8b14a018cd4764c5500c763b1262a8063b11893154031ba0e098aa018e2f64d89500c717b20c4a80638b19062540319aeec988a018ec6624c4500c762b126228063741c131140318f6eca80a018e666258754c862fb9ac12a643171cd6095321a5ce5b1ca990e1d6318e54c869ab88c72a6434d5c76095321a3ee6b04a990d1c7358254c8696392c12a6434ddc56095321a5ce4304a990d2e72d8d54c8697394c6aa6434ddc56355321c3ac631aa990d1e7398954c868eb9cc4aa64347dcd6155321a38e6b0aa990d3b7058554c869c382c2aa64347dcd6055321a38e6b02a990d2c7258154c869bb8ac0aa6434b9c8605532187eecaa0a990e3a5498353c871caa4c1a9e438e95160d4f21c72a8b06a790e2e6498b53c8716b24c5a9e438e99260d4f21c72c9306a790e6a6298353c8738b0cc1a9e438e99160d4f21c72c8b06a790e6a6258353c86ad386a729e430fdd16094f21878e8b04a790d5a70d8d53c861ebb4a829e430fdd95414f218beeca98a790e2d6498853c871b322c229e43999896114f218f4e032e8790c797019743c87172a4c5a1e438b95162d0f21c5aa8b168790e355498642c871b2a4c2216430f5d6648cb2187eeab246590c3d7695232c861fbb2a919643c3951320cb21c6ca93086590e365458432c872b29ac2196438b55262d0721c5ca8b168390e2d5458b41c8716aa6c4a0e438b5506250721c5aa93166390e2d5458b31c861ebaec898e430f5d4644c72187ced2a26390c3c7655131c87172a6c498e438b553624c721c5ca83126390e2d5418931c8727298c498e438e953604c721c72a9b026390e3a5418131c871caa0c098e439694c604c721cb2a63026390f16544c431c878aaa26218e43741c1310c721c3ca931ea190e1d5498f50c870f2a2c7a86438755163d4321ab4e7a84a190c3f7458e50c861e3a2c7286430f5da541432187eecaa0a190c7b7654050c8732b14c3aa44317dcd60952218b8e6b04a910c3f76550548870eaa2c62a443879916315221c9cc6b10a910e5563984548861fba2c129c430f1d16094e21c3ae6322a710e2f64d895388716326c4a9c4317dd95314e21c3ac8a98a710e2d72990538870eb24c629c438b9916214e21c6ac9308a710e656298453887172a2c5a1c438b55162d0e219c8e4b0c8710d4e731524288636bb0a7214434b9d05390a21c6aa830a8510c6e7695142886973b4a8a14438b9da5450a21a5ce72a28510d2d7095142886a7398a8a14434b9d05350a21a5aeb21a8510da67190d42887172a0c0a14434bdd1
  | 15 => 0x7171d8b504c69d3a4c5a82634e5d262d4131e5284216a098d3a74d87504c69cba6c3a82635a9cb61d4131ad2e5b0ea098d6a72d07504c6b4b9683a82638b9935294131c5ac9a94a098e2e6414a504c716b20a5282639a98b5094131cd2c5a84a098c6e76d49504c717b26a4a82638b19352541318dcec292a098e2f64149504c716320a4a82631edd95014131ad6e4a80a098d6872540504c61fba2c4282630f1d16214131cd4cba90a098f2b54d48504c63cbb4a4282634e9d25214131a72e9290a098c7b76548504c69dba2a4282634e1d15214131cd4ca290a098f2b54148504c7942a0a428263c6d523114131e30a9188a098f4b528c4504c7a429462282634edd16214131a70e8b10a098d5b73588504c6b9b8ac4282634e9d06214131a72e8310a098d5973188504c6b8b88c428263569ce4214131ab2e7210a098d7271908504c6b8b8c8428263ca5084214131ab4e7a08a098d5973d04504c6b539682282635a5cb4114131ab6e6a08a098d5873504504c798a0882282635adc93114131ad0e4988a098d2e74d4a520c716b26a5290630f9d0605483187ae8302a418c6f76548520c696b94a9210631edc165508318f0e0b2a8418cd573185420c696ba4a4210634bdd54210831a5aeaa108418e2e65508420c696b94a9208634b5ca54104318eaed29c6218e3765d91310c71bb28c89886399d97624c431cceca3126218ea464189310c6cb3a46498863655d2324c431ce6cbb026218e7365181310c759b20c098863ac190604c431dc6c43026218ee062181310c769b98c098863b494c604c431da6643026218ed232181310c768990c098863b40c8604c431caaebb2a6218cd670d95310c72b3b6ca98863b1d97624c431e8ecbb126218f8764d89310c6aabacc498863659d2624c431b2ae93126218dc672989310c6e9384c498863745c2624c431aaeeab126218d9774589310c6ca3a2c49886374dc1624c431ba0e0b126218dc676189310c7633b0c498863b1d94624c431e8eca3126218f8764189310c763320c498863b1190624c431f08c83126218e8464189310c66b3b6a498863659d3524c431b2ae9a926218d9674949310c6caba4a498863359d8524c431e8aa42926218d5675909310c6aabac849886335dd9424c4319a8eca126218f8542109310c769b2ec098863d4d97604c431f86c5b026218fc062d81310c6aabacc098863719ca604c431b8ae53026218ec762981310c762314c098863749c2604c431aaeeab026218dc772581310c6e2392c098863b1d88604c431d88c43026218ed160181310c6e93b0c098863b49d8604c431da6ca3026218f5365181310c769b10c098863f0d88604c431d86c43026218ed262181310c768b10c098863b4188604c431f80c43026218ec062181310c769ba8c098863b45d4604c431da6
  | 16 => 0x70eb20a7192831edd95014141ab0e6a80a0a0d68725405050637b92c6282831b1c963141418bee6b10a0a0c5c7358850506a7396a72988317dd95314c41a9ce7a94a420c6f76548521065bbaac3a10838ddd561d0841968e0b0e8420cb57118d4210697394a6a1083639cf5250841b4ce3a928420cae761494210752a14c2210838b99542cc84196ae33246420e1e6494e321070f322a7190831edc1654c8418f0e0b2a6420ea542984321061ebb4a9208831d5da5490441b4ae52a48220da672951411065b3b084a08831bdc963940418d8e4b1ca020c5f7358a501062e39ac52808393d8f6254041c98c7b12a020e4f631895010726318c4a80838b9d06254041c5ae8312a020c3e76d09501070e31e84a80838b18b4254041c38c6a12a020e2c62509501063dbb2a0280831bdc960952318d8e4b04a918c3f76550548c716aa2c42a4630fdd16094a31878e8b04a518c6f76548528c716b22a4294634b1c95450a31a58e8a928518e2f65508428c716b2a84214638b592528ca31c5ac8a946518c6e72191508c636b90c8a84630f9d0625423187ae8312a118c7b76540508c61f3a4c1a92630f5d260d4931c5ec9326a498d4d73193524c6b2b88c9a92634bdd161d4931a58e8b0ea498d2e74d83524c696ba6c1a9263535cf60d4931acae3b06a498d2e74983524c696ba4c1a92638b9935294931c5ac9a94a498e3b54982524c735a94c1292638ed516094931cd6a4b04a498e3b54d81524c71daa0c0a92631bdd95214931a5ee8a90a498d2c74548524c6b5b82a4292635a1c1521493187ee8b00a498c3c74580524c71732ea8292631b5da5414931ad4e12a0a498d6970950524c637bb2a8292635adc15414931ad0e0aa0a498d4d73d90524c6b2b8ec8292638b5906414931a5ce9b18a498d2d74d8c524c6973a6c2292634b5d36114931a5ee8988a498d2c744c4524c697ba2c0292634b1d16014931a9ee6b00a498d6771580524c6973a0c0292634b5d06014931a9ae6300a498d6571180524c63db82cb212631e1c16590931c3ea931c8498cd47158e424c727318a5212639358c5290931c6ea930c8498e6452986424c66a39ac3212639914961909318f4e1b2a8498c7970d95424c6973a6a4a12631edc165109318f0e0b288498d2d74148424c6973aa84212634b1d54210931c5ccaa108498e2c65508424c70e2a4c7a0a631b9d662d0531c5ea93168298e2c5498b414c6363aac5a0a638bd5162d0531c58a8b168298c6d76d4b414c636bb0a5a0a6387d506350531c9ec62928298e4c63149414c6ca39a8220a63c91494110531e18a82946298c3e7498b504c61eba4c5a8263cad5352d4131a74e9296a098d397494b504c69dba2a5a82634e1d152d4131e56a8296a098f285414b504c69d3a6c5a82634e5d362d4131ab2e7b16a098d
  | 17 => 0x12291ddc56094e428e8e2b04a72145f7654c5390b2aa9ac229c8517dcd60946428b8e6b04a321477765445190b2ab1aa228c854e9c342542428f6eca80a121477765445150aaa39aa228a855c1c151145428f6e0b18a2a14787058c5150a2fb9ac028a85171cd60145428f6eca80a0a1570715405050a9cb84842828517dcd61141428b8e6b08a0a146d769524210b16baecaa10852b9c36550842c5cedb2a842152e71d954210a96b86caa10854b5d66150842a5eeab0a842158f735854210ac639ac2a10856adc16150842b50e0b0a84216a5611854210a96bacc0a10854bdd56050842b4ee2b0284215a4715814210b16ba8c0a10852bdd942d4442c5eeca14a22162c7650a5110b1731a8528885c9dc54294442e48e2a14a22152c7050a5110b16a12c1288852bdd942144428eeeca88a2214af7650b5010a563b285280856a1c14294042958eca12a0215a8705095010b52a16c2a8085a95086154042ad4e1212a021568705095010b17bb284a80854b1d94254042c58eca12a02172b705095010a9638284a8085ca1c14254042a50e0a12a02165763d855010b92a16c2a80858b5086154042caec630aa021654631855010b92a10c2a80858dd086154042ccc8430aa021635421855010b32a10c2a808589508615404295eeca10a02147b765405010aad386a729e831bdc96094f418d8e4b04a7a0c5f7654c53d062fb9ac129683171cd6094b41ad4e1a9ca5a0d6970d4e52d06973a6c7296839358c6394b41acae231ca5a0d6571d8252d06963a2c12968353dcd6094b41a98e6b04a5a0d677158252d06973a0c1296831b9db5354b41ad4e1a9aa5a0d6970d4d52d06373b0a6a9683539ce6454b41a9ae7322a5a0d2e74d8d52d06973a4c6a968359dc56354b41c9ac631aa5a0d4f7358552d06a639ac2a96835adc16154b41ad0e0b0aa5a0d2c7458152d06a7b9ac0a9683531cd6054b41acee2b02a5a0d2e7418152d0637bb2a4296839954a61d0b41ccca530885a0e2e6494a32d0717322a5196838b591528cb41c9cc7296a1a0e4d6394b50d072731aa5a86839358d52d4341ab4e7a84a1a0c6f7258e50d0636392c7286831b5da52143418deeca90a1a0c7b7654050d0637b92c129c831b1c96094e418beeca98a720e4d53588539062fb9ac129483171cd6094a418deeca90a520e4d6354852906973b4a4a14838b9da5250a41a5ce72928520d2d709494290717290c0a14838b59542cca41d4a8530e6520cb4745873290716b24a5194838b591528ca41c5acb3168320e2d6558b4190732b2cc5a0c839959562d0641878eca12a120c7b76540509062fbb2a629a83531c95314d41ab0e0a98a6a0c6f725805350636392c029a831bdd95214941a98e6a90a4a0d6870548525062fb9ac029283171cd6014941c5ccaa1084a0cb471592325
  | 18 => 0x1a640000344a604004080802020a000e1e0000000802020000220202067216340202060406000292000064001e060206060404060008461c0c1032043a000606220c02101a1c063e00061e26020418240e260032000a001c2a140a0200440a120a04061c020a0262200206002c3c080c1208040e0202021e4c06000006040004000c060404480002020014260624046c440010180276004824000e1c14001e14340e0c02040c002c1e0c5a0404140220144a180e060004240e002816420a0692481e0a003c00000e08022000003202160e02180214000618040200006c0a0e00040000081c0214141c0a02221204000e0216001e0008144c3000001e00020006002e00041200180c36040602ac0e080e00220014100000000c4412000c2e1826260e1a080a000a14261000022a0646001e1002082004143a000010021002000c0c04020002340a0e060000120000004c0010120400540a101e0002020a000014060c320c04040a0e2600062404000400021a000c04161c2c004c0002020002000c0c04000218122600000000020020242a089a441a0a002604060a000204360208182c38040608005c00080c081e2602020604003c0002002200000a02020806160206300202020804002400020c1400040e02000806003a000000000404240a0028220412260000140002160606100002000428000404000a0002080006000a020206081a1400260e0c0a001e000a100c001e16040e06022032000216000002044200160000023e5e40160c100000000c061000021a06020632001e003600001a086c00000206521408381810000206082002100400021c0204140806040e0e00020a0a04040000220004000200002e4e12081a02420c2a0804000200000002380c080200440e0200263236060a04040002082404080a000232040202080a120606140006040610000e0a1402000200001004000e1e081400285a1a46181c020a000000080428000a0000420e004c04120200160600023c1600000e0610041808220002441c00180422020600081a000010020204001004060c060214020a0c0e60000000002a000004020c1e1c2e08003214020a001e140404140200040030120602140c0404140e1c00001a003008000602262a04120604020c0428003a36000000000c0402041802062c10021800100202460004361c0406321a1a221a0e0a34001802082c00100000020000000600220e0002100a0a001a1206000c0c020202141c000c000010002c0602000e0a101a00022812000e0202001200000c04042a0a00000a00080400260600061a04041e0e02000600000400020202020004021a02000206041400060e1802000006040000000000020a020c201e100216200404000006060a0000260e000400561400000820160006142e0200180606007c
  | 19 => 0x381f120716e614a0664c52ab46613872722190000b25911444c338e2b101d515d30000950ac14d7000030280001f60002748586ae2d0306a8001ee8000000577654af1800006e829126c000514ad160005ea0001ae161a57a9faca820624fe200200040210000800001a700212060200027c0e58480038000a1a06262e18000a041e02310e0c0e040004401614026a009000002232000e0830161a02020000260a9d100c08120c163e243e0006020222484af644080c3c0616060200141e0016005e343a26002c1a0002ba001066289044201e92000405280a2a002412a40000002e2010042000160625302612b01400061e045102008e381c0808145e0298001e0a2c0a080800380816a42a42004804000200000600120a020c00040804001087cc00460646000010b23e2a0a0006200a08045e005648083c00080200ce0068ae0e0c16083c502a583662020ec000001a020000220a023a022424b00204a6281e3802085c30100604023800129e3606000814041c3e00040e0208020e06360000086c1204001a0c48001a0204020e061a000c38c4182e1202062e0000060606042002122c34001010160e500002081e262a0206020404020a00081e6a8c0a2218023a00020e062a160600010e020048325a16000c18005c020a1e06020000001e042050002022501202460004221c060e043a043c26041a4c12081000140e16041c00000000000804000a065c06320a0208062c06281a0e1e0c0400040c9e2c02040e360400000e0e042c00007918360816001200000232060c0400240200005c000402040c06001c0e0a18000008223e0c0242000202001e08161804040604065e080e0800302a0216007e000a1226000002101a040208305a0212000000260404600208000e001c021e081a001a30160006063e5a0608001a02060002c01c020618220e4a2aee0e0e00000010120000020a00181a0400261a3a0000060828160c082a42220206007a02020e0c0004300a180a0c0204120016903c1408000a0046001e0038000a3004000a027202080008101200003a081c00049010000a460e0c8a3c181a002a7802203e1e3a080808002a00004800040008223602020e022e00020e02000204203e2620261a0a14480e1c0c001e0c041c02003400040a586e00000006180002082610004c1c0400280c0c060008242a02021a0a6a0e2e3a040002100828000200000c0424060006720c1c1c542e080e040006004c1c0808000a023c081c04021c4c001804040806041c021e0006020e0c062a0400261804300826141a040800980a2a0e000200006c0002360a0c02000e0c060816360c0432227a3a040202ae00041826000a080e00160208080010162c12000c04040c282a18540e0a080206040a00047614020218300004120200001200222e5c081026
  | 20 => 0x3fb309e680eb15e21c472290102b45fcca29cd6a145d1200cdb56693797ace6b31448e5c823ff2f18f0e19af3c77a803c9aeae902d38a934aca556e56d18613f21fdc96907d296a7a984d8d45e77925162a832c574bbd42d6f77400024243400003ffb66c0000000002a308be35274f35a8ccc00063203f000000016f00000000004d4316e6993191fd53f5cea3e15df0eed0acbea42698a861c5ea3f2cfa483e26ba159548c5d5913bf46090204671c992a400000087f13f88eee8a552cf7a7180004bd80026d0e7ab361990c9a79b1222050890c383c9aa9a3b670d5ab13f447ed5302059fd602b82951ca9c54f03f133ad11acce204e2da512e652c6db14cda9d246bb8a27de248faac011b8e92ec1b003af919a9eb4c31f5941075d753d8566d91d60400b4108632b2ac27dd28cb2f0e8b35cafa0498e0bfdeb3015f28b3920368b23056c1b10e8ed6833b8bcf3c4cf6101710f0e05b58bc4b623262c43e0a6d2b14c71b15d5254505f68340adcda5033b2d3c2bbf4c196f43454ced37a4c1f5ee35524998b9182a424d09a5bec09738694ba7f8f2e5c6279bbd818cb72611a6cd8ed4c6000463ea540023ee803168636317dd27c000000a663822b0b56530a8000e623f08b790693b40af03f945c000da2632af4e288a9c0a7b98cdcd2eb6d7cac0400000000011c0016a60000639788000ae2b9a872e52030d566c00000085c8000000eba3282cf1e9b3577115b2039000000052b1ff40007c82698000bf70000e359e429db071fcea7caf700029a800136000016d9c5103b0000a9456800000000002560006c71cec000000717212cd487f200038541c6d140c78002d12c053b10000000cf500009de12522332f800000000044d8000000000b8800019060001d484fa906ad2769d90a2ceab36a5c9060b00005ea8000000038a4f34e9bd200000026852d00002bd80022920000712c014b486e453950000177c1de0e38a04e8800000004b2000a8b905910375793b2981f342862011d5cf287a613fa41ac5e2792514bc1fa4000a22be622ac07405b50e51a94005cd44bdd58f8d6b438b46e634684b302471e5e292cd2929cae16000000014200000000000009220005d0c3d4000230800000152260719ade060005b18000de2a2b10f24f069e18b5e2b4da9c91bf5b5517666b1429408078eed18ab5716b9eba65c9568439f8a392424300ca9200000016ec8cc92f16680024ab45a00023cc4d147132dcb8c04a4b66158000a2248a00016f0001417000479e74d06f6408000b6a1a466386bac700000001571c2f3a400029dde9416f2df43c065000021ba66e0964945d2d8ac0000009e92dfac46ecc964346178000040c00005188c45febd0d7ba00020e8242eda8a4684482800146113f5422e08b8bae7ab04001657a1946901dc0001738f2e8
  | 21 => 0xca40d29b93a36be429f4424fac00047d75bca387bb23f0acdcb1bbca98097a06d5608adb9800004f0de0457c78eda8ab2851481800291aadd8c65f7d53a1498080690b4c4cc48b0000704049b87c00000046e56996d70eb00047606defd10005409c4221b000297ae6e8990001f2800011397f2db19fc841718958c5b216a1e35880f5259e7332d52d524ff52b80e50927a717338400005aa76735fdfae0003c1c4413993f71f043200000000004b1087c8279fd914000000000049b80013b28e116060846eb508ae821bcf9b161a929ada135a7996e998b13a6d8d2857b4aec0001f4edd65b814b8001dd69f60f60ae4f0169a00037ee2e1160836c31e63c234afbd0c1de8000b4eaec400000053780009e4094ac40a84d1f67728f4f72b20b8560c05501cefce943a5ca9fc000210800210a000726b2e800071b2468001f49057b9045d80080004c2800000074162a36d518e858824a3bd630e3aa51120070c455000449a1771f40570000cdaa1d0a9aa39ed09d66fd0d3805f147b1a34ca326d1579f35ed2aaeef2bc800000000008119140000008b6c5758222043f7a92d6bd70e584a8c584e908b220b5e74a66c3d24fd8b0b20863187b466d2166b0898d997273972c97e24e9f54ac89f0c3e3358dad4f5e5208d0e2a7548850d3011a0a5fccfd82d805c2cf64bf1bcccfa3636c0764562400148e4369c2ce476e487381d8ca871f0001f42a0942cb66d999a3c0000e69d1c07e5b244631a5b302fa5f192ad39f15061e4b8967141300032ec7a80000005b7c00026c0000000a5c000abed8d4000aa200023054cd4bc4d02995ca42240f2c4354582600c95daa9332807a106d400097d315a2ac000000aec8000000000ac580029906d4178afc419211fa70c200000000aa78976cbc83d689972125203135da39c98d7554b1472a4548e915639c1ab800055f130485ca1958c808450800074da9d8000000af73186828a790002d062429db3e91f6ca7c4dd00049a0d5c3dc0002b02cec00059212bc00078514b01b9b988d23b8bdbc000000429865000000047a293db7850e41500005a40433e7af255c50410005df6c5afff4fd912524af3a3c926c4fa8c7f60b83918cef6596b09b844a3980b75c4dcb12fb1a60700b9a86c00008be68e7ed54f87baa4020a0005671d01095549800076481c7e8538e0ee5d0b3ea7bdc78c4f10752fe1a95a85ee0034818a78333c6c80000bd8bd0001a324560000002f02f5cbb010065b30e12ce1b10000efe4131bb9a434a550300a495cdf7a7d80025e4c33844000110ea3da1e42f000089a45a3a8c000688080302ec501856a41d8e074463308b8621aac011233975f5238a8418ed18950fcb312bbcb96f75392a558aaed105a957f4ceb6c52cdb1c10b871e38d5bb54a2b3011cd0e1d876a715055f8926b498
  | 22 => 0x621e2c3aeec0449000188a661195576d7500001f7cd8a952a122a3d12ea6734060cbb94351670b29800089c77421add31616a6c0660001ec20003f5454c2a2831941845d76ccd92cd43e0872b659ded9e985a6ac5c20000000000847dca2abc05310e8001511215b71bfe060a000b15000000000000000000001f656c2c8082800008780019a564600025e0000cee2b800000000000000000001001838ab5ec38fe80c248f195a0000000000000be295e5d918f8000ae700000002e3a5a2028000c5d531d51928a24cab748e0b047b9aab3b782bcce90000b800000006dea964000a9e29a1a9d9e08680001835d70b160c4d1acb9405c364c519da04290fe952e67eb2a3ae1731980b680005841b515978fb00000013520002abd73c00071a0469e1d2b83b6821d9a66430d13409aad29e00052cde3cb4f7e048957825ef6e480d805cfde40697ec00088e000371e64565c4d6a01eb560002c700000000003132a90bfe0008240002b180007841ddc00127e0000e7d9f8000158cd0db18b6fb8f8002e8d4033e1da8213af8126d9ad800017fa400001310d8077896744a02027ccd71ac0a000980ad1a63a5647e485940000002ba0001916937361bca283214209e47cc00086b00028b64294040004081a70000b4700029b0000964a362ce754e5e3979569a835082923a22b046181079db42b31abb15a9a384234f917a5c6c0009b2d759a5b09a00000021c85257c2b2f089a28f00000000010db00001e0001068000477c0002084f208a0a2800051e482615696a63f000172ea85120b33dd06d50000302856b7006dfbe19194b8c6ea97714269a92520b3d91f4967fa2a7442833737282a0b4e8363714020c4af1f2a34f9a97711c36738129c4dcf04dcc2ca4e7e248e374c8747b2a8085e93207de3fada31dce1d072d9b6cedc4e585320cc148ab9b4f572055a99e000157dfd8cec0005980c2d31f0003d6c00055300034586b000032f49c533b13c31f8000000c5c00035ba140000358a4ee1189e291839a400017900033dd2eb3c9b322d9e5b630c44ab359c851aa9d8201158c0000002539f900007341ce6378210b52246e758000483c8bc46200000023181f53a29d5c9f50787d9a4ec13a2661194f8481d20b18b0003cc800097e66f8f64000000655c8785a2fc302a8000000c9100010bdf6e000b930e9000092a19480028d84d3000180ec16000ba480000000003388000000343795070966a4dab5d4e8c0012510003d25838bab127257921d63f9494ce8ad36f77709b7a888000a49070c000e387ab8000b2b5a3bbfd6829f8a4500010fc1b558e0000d7571e34400ed89576f235a5bd6a5b088f88b73926abe53b0003be4c0e79016318f2e8e0005fd59bc8715090674faad2528d8b11851b400000cb000070368233a00000003ab7dd99ba
  | 23 => 0x18250285f2230a0f2390683a96009072e6ff98dd0eee3e9058bd0abd1c6638c0d43b3256033c37d8286a29440f399ba53916e2720574e19a73321585c00097cab440a8000b3a912ac960000000001f149c10003ccd20976ea1780014c4ac957219de9a312b3a80669dd06394793d05610d046c5171434c0aa062b5dc9632ed74cb52ab60d402e8c21a6f285f08dcf5a71f563874b989a6168a5dada4dbc8c4c0a19b54206000a2145e210e3eb4c7b75879a1732e03ff800172932d21a800057700000000005c2410d04511a00092003fca74000a3c051103400000b4838d0c3348843930000000487a1e8458e232ff2c88fb487f3659e390044e37630c22c76b6412a0001aec21a0000002c672704f38002aa0000526304e8ee93f2fbce4c000d86ae9414a69400017eaf942d036e6300605dc4000b10be5c001640319836436000090da7f2d111cf1d657eecac712b9d131216263b779358c45cd82725893e5d173c4bfab38e980000004a750f01bf1dcb8244eb0c34d3b088168924a2db11a90b1409dd2fd8b526a694e2781c169b629400011e2ed80000000e000002652f5cace2b663344b950093eb6149e1ab7159a1f2b55874b2c40ac342ac901974fa7fc00000016ed905ed642b289d356606000b1f5ac8000f26658228421432749958890c07fc5469334bae56bb750c6800139892ba11a15e8132d5d0dd6ea9d0462a75d3db5000a51da68d27429e50001384000959055c000000b6626b96528638ad06ce0d564378cd5b433c8e09d429480f8dce0003dcc6ad484000000000000027524846f4000603ab66a235828d10ef406572757d8000000772ab800028c5317ac780005301e30005c5250a1227185b2df2c9e65f79e60000d5477680025d874400034a400000024f800000000083480028c60000000002a6d6de000000000039a14cbb5400049d6c28826248c1b0000d05bd7745a238e589a89a3512983137a81644c1900f680a320f5ae67e10a85014b1e4a4a0a155d8eaca0c0f8524db8000000009188d35f0472a891a0000e5f7dd00000001388c451380d2870aba8bf00e156a00000000016bc4660000000000000185c00137a0000002a8e735000000070a0001651c084700003b30000cbb3159860cbc3d3619b03bfd43aa6293fc4494aad14b7ad317c3a85327a288559867015f580024eb3910002d281c200074d032c000de23f25955d3a0007c580006d863e0004c841d4ba36544f60000000827cd929dc05128c09723b84e2658b9cd7613f50002de067ec822041bb299f4600a395647460187ab393a4630172039c3da50fa1839d5657ccd89298d4dc17100a5944b4ed017731d780000003680000bceab751b8af5b69b5a000aa059a0924205a9fdded790000b851271cec00039ba3b80000009be0a44000c40000000000064a
  | 24 => 0x352a50f529ea2931c457000000000000003d6f2200059520b8ee3000448c27e000629d3d9466c720c54800cacecb0005198dba2e482b56687fc8c8b50d9d01b0bdb782b9022ee08442a000260d36b00044dc12314a35948f6cf8a3b0342be4b92a7e083beaaaf0fd95ccc415b071286ac80002583aa0be00000000005bedcfa1deba9031c4895a6e87338000000129b0facf156575345ec819583e7c8a141751c660004b2532cbc2c2a85ead7158f5935e11b611b6b1e5122c300014ab697a2188814ecadc4bf1ff8c3100000000010dc4adc60044e73f90cbcec0daf5972d00018e673c0e940000004840003ce6d31425b06cd25fa633c0001b186f8000a8c96cdb76db323c80000013b90000001ce37632eccd36aee05059dc115186fef1b542667c66992d6c01a84e7bda6b8000a100008a400cc3ef2499d750219901ff88d2a59dd82a69f0bec8aed05e39f5352e7f7586689bc0f76987abe228ec9c93aa650efeb5b0360000c2cade57a1c115f0166f7fb74d081fbe3deb7147e67a85540000000000a170002ed22000003a2bfc00005b158d00010646cd0003b1c37c0000000000000000ba40b9550752e752d6e40000002a4000266449a6f9827a79e69a7282a1e474fc1958dd981a252b9a0b99513d5540003a1abf12e08e622f55ac12a00041da9a091200022e5f3919c25800000000005218000d469192cc0000000a350000fe49f600007f04b800000000058c1b4e27d0004429cdcfcf54514000006809d0468de0d107aff440d3042a45c83d49786defa7519115d436d7e348a4000ca61ad0aa9eee64698980000002480000001046193ab7a4d52f83ec672960c43ed910bb49943050cf060c6940000000003225f9518147e27d060f490898257559631600012944e691d5f451fd9081bc614ae92254f1d95516855b6000b138001484bbf0002e388486e900054ca0620000005ad52040003fe80027fa00034c11e0000505965add00000002b8cfe5a01201a059a596842bd000263117600045e4d1a5aaf4768d18d68680006cd568a95c0000005bb0ba4b922f8c80d5cb23473040dc9d75a50001c240015ba00021e479015a00000000000001eaa68a8940001b28000c2000000011c0df0a038f5a729bb00004f480020a6f7b4cb80023183ed000196659acfa6ed23addef1ef606a738000dcb680c0f0001199239c141140aa98519f9ca0e0726c6a63a72c2bf81c9e1a57644f502202dd6083762893600013149845844000e3d3ad1edd94113b34900009546bca6d010991546a83904ed0d32fd3500bdd6bf4249d0ccb4000d2309b2d3804c00057f2878c9861e9fc56f248ed609f88b4db108feb06425000050464b1f12ba84ad84c00028a831b0d51774000631626ae7d5ed25d49e8000500000856971df68ec57d6a1bd0c4d73a9cdce
  | 25 => 0x40cf11b391208dc00000016d13e26e60007c4286e0f459600000000006d330e961a5b8ced16216307192174553d3060d05148f08d459713f916d92ac04f8f3e30000000590845800000055a00057a211b4be7e214422e23b8b0c55e5c266e16b4d6cc7420005e880020fd3dd277bc94ccb765234c9aea780009bbcd20b1f2b900007ec75aa0900000000010b500000004bd3a7865000094c04d947800000000021981ad8842369895a0c0009f973c0eb8000b143da800168a00092286b400000000000015a11d9ae48d14000cd500013f08080000a7558aed60003f88000940ca223123894e428a7d30d80b146126ad503065a6b9b33d7ccafe71d2b135ac1de88f5f4bf0a99abf2b59ab861422a80700781b2d3637cabbc1a7a0a528601894a133dbad998038264e78229d50af3278dca0d0998a6d13a31e06080056290d4474ae7f6d2cc1203eea25851ece3fb6fab38caa59a89177163bfeeac56c1d89485339566b56339a85ad6c1f9083ceaaaf00003335f6c8b828aa581fdcde53d6502a3302d4990271c000229000410e1fac6c695a2a64409b4bbc0ab884ab5580952e282d42970e435c000dbe00000013590242d0027d30612578094925a09eca53a4288205e091f148a3a4bf4b9289580011c52358c48c9eabb5385381ea2f940610f1451d4e776780028ca18da9c2cfdc288b7aee45b223c6e433f93c400ce0564d0001d1cf200f94c1e8f81dbab09081f8eebf5a80d4cc420003e6000244c000a940a516b742eba0b5048bc7673439760deb0ccb123a2c00114e85603f5a44fbfacac73542cd390002ae1b8c0000000f940000009c4b912a3cf0a356b07abea68c7a43266862ddb7a00926c6f6fc0f233c5f0e5c3907b2d9491358994a111ee04c27c49a41e42aae5f758c5cb2497a6157fd3a52fa71da2c8272c9316022c1946ba23ce4130e552e439441351dab0d807d3d1a8c27b54919a57e654f67a1064f543a65e74cf18825f90fc4a7c4a36a82d3349eba2ccc8382144e494b13dd4f7d52808308a8fd828b4a0341c8ade634672602c55b710c939600e9bb337e3750328c44201747a4c15891f22e097ea9f41b94ba46118192279ab2142ba65da5be0c90f5c69b5458002c7274f1a59c0cce6f0c6e0a16a4c0a6b90c5be298b03300018da847464a8594dc0001b630c8bc89c2e82b483ecda3b56743f43fdfce000047a9feb8f29a7d89f2d92e0000a4cc6dc0ca6e2ca00009700000000dec1e80001a10b254f8da9534c301d502af1fc00024b800099dc2b8392bd0468b91400161b00046eacb57184868f5c00000025bb3da8be0008a6895e4080b1657cadd0fa00086200006c800061b446000000096b8000d6e4963968000f0448624c8406da67220f33b45fb60002465d8400000094a9f8d5b41e2842584ce0a34d0000000000b1
  | 26 => 0x5e35a390df7b154218a374f7c9034e22ad402a6684398d2accb19f027dae1554d0f70f5de80103d8216096894ef1c89c0000ff60c873f31d5d260000002d4c174bcb6bf52d49d85a46c593b9994c87b4235d57a53ec34a1b6956ed120000bd4b448096140884c0000048aa49d60906203ca0ea4d36c973e80012734767071b4a79082b11f002800148a2892ea80d80ab66d181ab030bf47b34b2d9e4183909ed8eea72b89a43e5d2114c86749862faec90f9babc1a027a646802c000fd5548a54602addc50638982172330b1a2210c2000240a744000bfe28500000b32c00004c45dc070e44e8f328555e7399049d41755280e2ba2ae4df1ac6a67e3d2de31ce48740000008f2b1f505a76871ba796594e293c7baa8f14000996000057cf3f604100ec9e7c0921d37637d38b68684c507f7364d94af9ff300e5f6d34d93c483bb78be4f82df546a90b63f494759951d548cf8024884f5228cc41754205e373b48764b9de7a199afcbde00f4e676f3164e72a1066223f8a2128fd0f42522ed088375b2b80fc08e53931c4000068e00024d95e4c56865acf400107c1299cf461249e4cac5150773c30c45974504f6ab1e800172875f00000022a3221561a0bd129474571b5923a8889729cc92e193763ad90c06a176c286a179be800024797cc800e002932fd52f4f640004aa16e6b3418e26a83207a15398f9149cb9c0000fd010c000000501df3c70c957329ed556ef26f8000dce0004454edc00042800031be0640009c2466c0bf078000389edaa4579521e6821245b427000099647c503c44997c26d87a10169460009e032d58347781548ce43ac0001808000a7ed05aa118100000009954ff80010ea7eebb980007431e53d514d04f00000002c2f0d6a0785d089751aaf6909ecf0a000d39ef1b1e2ce5b1346e33b6c7121a07ade20005c3a35c0005610003545f96cb28c6c8de7840458223ac878eebd5d786e279a1bb1f41ebe1bb1f7189c55d37e6fd7d71aeab7b34e1fea4b24391de3192242518be08be475e138f530000000ed4ce85074e4a9746fc50e00015a800019c000211d7678c3443842e000000000000022d287800051101437435480c36bbafd066e76caa3bbf000183b71292531413b8c023b800009920006b1582666e02b5b68a55c6451badad829428aeea3f0e6e5ec684670a70243e71140637c975c52d7c92726d632729934f1c6ea0a24b620b822808977e395c5609183a9d4ac71774a298003a36ee9c1960bdacc755aa8916104e03d0573c652804332bad1d86bcd4d2b28d0891cd359659976c418000583d5ac2833c67b4834d5e2b57a06a990ef6f3629b357d2564c380ed5fe92833e5d308c938d3cc02ea5715f047e6470d008ece5e7490b1e5d25f49062148d8016770eace461f03073a45f90ce4bc2dbcf6a8823e7038a3
  | 27 => 0x36683054a93a1cc00001627c19758000642000250c30cb1f2aabf5a6040000000ba02f03f30000f8946e4881aabb4a36139a95010eebc86efaa5835c8c80b22428e10582a2228090559f0b91af15c71ececef4cb0002c0699a2da5a8c3f8fab65231d162506eb2c004ec0d2053643c8c0fb63200000000011170003381820a7a766c394034824728a03e6201c4804c0f400068b6b8a2c4afc35c176888036300c2f930c800132b88105996e30b4998116823101b7c257d014e54da86a4a21b4c2c35524807416abab41c9d5428309a7d21e910caeb3952c2170fa0229cd751506a5a64be9e7f543f3d1a002aa256080b2f29b026411ca0f458ee0009dd80022cb0a70004d50cab06412d8000bfaafc00000001180000000000000000af1800000124d300800147f49ca3d8b540000004a01b30000bb2b409e05b8400030491bdf040000003804000000000000039c0000003bb861ad3b6710002e42aba788d31216d02d93d8b140004b26ab8ddab6e00076149bdbc25ac076dd480017756e028ea1204324fd5244d8aefa817c24c09936a0001ca46fc00000022168240002224bb8416d440003cb8000fb59ce80010331926f44c8d5788cf0004b058737069801de93be0ec969295898b5a400045543f498078a8002880e890000002a1551500039b1c8e00050c0001b569420000001a1c000115ce080001ac08ed70c1ca7160001c22b6c2c83bfbeb032e0006efce40ddb443014593620303800045ac4742b78f200000015a78f057080005427d1d9fa0309343cc8001b397775aebee695458ba818dcab5f1c35b3189de714c37a32a05fe47fa3d28000000000b7a1208f84af333d9b645c2e7752046bc9ecf079bc5b5c0fc6d101db391b276c4245bc342495491a38ae1fa95187f0c84203c452811cad164ce850002cb863a0000003c5000000023500027c80006c84068000afa32380015577726f694be73970d65533fe80b74d51556524344b50000002b963886fc8001d4c0000004d101bd5314b5db497b0c3e5acb836c3f61dac3c9e9e128c023904cab3cc3426b438da783f54b0a1d6b3e92668880b5af048707854943f20440b69dbc000e9500038468a0a74aed575567d2eaae680f627ad4f04aca465b08be389917097a85b108a665ed95166435a6d4685f0982d61936edd04f9db5a3ea4a343933246310a9a4aab2881a007000000053400000000006ff72eb744ffd081082350c2f8f6354a1afaf1ae64a4d66811040006910000eda368000221dd40c960000000002b5c0003b2141803e00008e0001dd365f000000000000091938fd0592e6198a984f3aeb100015100000000000fdc0011872738000000931984856c9eeb7b4211256526dfc2c685769f05432b2ca296743df5180aeec254538e05700f2c3bea9616226a0b0638e072a3c2c
  | 28 => 0x6f45e65ad17f76f01cc8000bbc5ee0000f8da180004880000000ef36bc8000000a0d6f71b3c0004a8174cc7000024a3b5a2442ac0007d1359c0587e60002d8400000054d02c2520a8f422881cc38cfd3e700416f31a165fbf8ea296dd67c800237b4938e70002174f3710b3af28d067203019f49666c79b800002aa0000003c9ec521d800047b9ab03235f822fdc1e0006caabaee7b2625e699881ea0007f493985de0f856eb4d47827e876baf84eb16eeb26404238f5d7a8322cc2505d33c48b329b60f70000bba630a0104c04127a07f6bbb3bf5e9cd873f84a263e2b604dc1fb94a6c984c9884c88a6feaa40e769de28592658f0210965ab61c194b82d6aec00000013db00000000000000000e1ec5c2304b6891c4aae0c34ea5c02c0a9b0d280021a400087043640000005a40000158000538800122200069f8a260d6354000291c000b965d6d1e80015f6ba736b249d2635cac8a012404e8253b65e160000000001bcec3d485c680ead49700cc9124ce53d0002db95120000ac4fd0814266b4349900000000002338d676ca470b2743df00d6125cd173a62f145965ee3c950b8b53382471fe1f71118a54838204d740fbeadf2b68359a92618698800103aa902ccb169a68f58ae6357817c000000000000053576ebdb6aae685805a458824172bb82e341762c289f1471e0172fa0f3dc87132d4371a081ba8dd276523d4000ab6ac240b9d536f316dd236d7c746a88582000029c3a42289c0efb854bbf9144e0a94265a357f2b517af983976617b00000023ba0000000001a8656e0000000878000000324235614005e0002cd22420004ea80007ab00045ee72e00000008626ab2f100000000000d4000318800022a7a58c9a64b5bf18a06617420009618e0cbf877d2bab39e484c9b3a5102dd2c4f587d1d801baf6284fd9b8e156995c449f02fb4f1a75d226c020008b257bc0d40004b4c978068b8a7ed49e58860c300059658d0c803c44b3800132e00035149aa2762fc12840013e76e8d470c149bca7444b28926f68af9468cdf2dd38bc3a2c096d114685920cabec4a932841b94ff1889dce9b2f0298716483bd4f25dd2ab202214d1593cae728dc400a2d68060e5c8b9ae18de43c20413f802d777933cbb7c2d3679000235884c75e4034ab28e70fbb6300008f526d00e2529b60d2a6ca0d98001074b2280000000007128bf8000966000000213705a3dc56283be9fda1a84862e44132682368f925e834bb86d29200000017d602600008b1176397724abd8002d1e00000024300000e90000000a9c69c5f3ac39ec044cacb0ee9b9117552fc59a68a84f8d4c5a852002245d35e9e589dd67dbfda1650897725665c6a6637984640cb03f14415c22898451190b929420c587af54c0a176e14649a2400001100009001165a80002dc153376223aa
  | 29 => 0xcf3adf217763d80000015c1886000000145c51344740005294095c88bcc00048f97d8750000a5300007d2000000000000157a0000ccc73c0009940000000000000000000026a5bb0002e6a1da073211d02f46d00000000000004ca0914d6ae129b302750031ad75a00024a800085980010720000002854396eab000000000055b0003a80000000b2380012aee3900000000000004ec800c0011e8b36b9ca1b11439c6b22000004122380000497446db80019252d17f51aac2601108585208444aedad631b4274c9400053724040004f53df991825f4a0ba04620226000443e516523000000000170f04b3df13760000000000e800004f0cdd08d80003c6cff11c81c701f409e222fe51409bee2d0da469046b15052f43412910f0809c9a8c1d64b0b0281f000000032e0005cc5a3e822959c6b80000009412bd196912019d809c3e85d57b33499a98191a5b32e4b4b24b6245d649e91c9368467864a18c510254ea98ef8671b7359b8d550f839ecf3efeb2f25d00b3eb21af4905cdf4b3360aac44e6c05e39c13499bc3574b890f6b0626400000029500001034a1245d6490ee31e96973e25d65af402e00005b9a7945c000553db985f0b2d000074ddd41374da9576890c6b684dd7114b13967546262a4d9da7bb00161e00036bc742c909386fed6f8de63d20ba968db4c0df863015c0001a399c1f540000006da0a0ea0a73a00000021eac59797b0ddbba69358e28e68dc0006e29645636000aef14f232e8ff750800030e3204aa1bdc4796af000526adb800000009880000005d386853230020f0c100000ac5232d22ed3f486357b95514cb279351d39298088445dc8c000287000088ea27592b4b8000000b1d56132dc7d47ad8db00000007cd4bb342c00000066707748fe406a39253531731a5dc8002866422987ab3c000e840000002bd60000cabb70c7a0002304cd0000000276b808d6031e00000007812af00019240003b556f1a7de5a79195e8002e56f0f00046582fc4904ea5ada8020000d4a014ef83670ae0c563f6dba5ffc46def4000aa9ab991a65196ae9e55a9af6353e922436eb039c437e10940e82640ec00002ff85b8000000fdc4dd54993607a8106800029918e70d1de4ae4073b0b000275345e67586bc0015b299cacdda4b6874afd83d7bf69626731e55fb4e9a0300004d2e8c75d800110135b36111ee62ca2faa2000297b6e09a9ad00c90568788472168f5ca963000000000000000000000007fd8001b54000000023930836b3549475b3233d56657c2532a41401825cf6134294c244c00148c4d5a0398aaf55491dc087b40004658b62f00bbd000067c000933b9501180000001c05c440000c0316947c1e400097c00003991328301db098e4e047bcb84000deca1d0001cc302600058500003034b7800261a058610c615eec
  | 30 => 0x105b5fe3ace0451e23aca2d881ee563a6c7116200001391a286bd6f26d900015febf81db80028fab3600000016b00000000000000000000161c00166b0001c5673e78c0003db9cc8000000000000148139a30998096a25540b8a1e730a0ff0ce897d46f88a5d0982c8966dc8600001253bae81d5b86f8e5501afe7e68114f41e8869272f8f547fdaf8fb0997a3a00001bd84f3d3dc9f03420dc7b01344d950d36ba23f1bb4b75674a130547c64998c687fea07409618368504cc4126b56ad9a593a2d867a0748cb31f4b5fc39006ac140d336e5000286c14b8552af46e114f00000f06f05df096a09400011120883e400135caf89f840007338154848614b831d38ecdda907d685188000120d4b1b67edb0a5d13780027cb35e000000232a0000005bdaa1f45691b22b86b69f812585182536c1558bd10c483fca3833cd730a36810d5715088f99cf23b0b7e0b574a56861cd574701af3ccf4f9303252c846719a51c32f658418390880a91585afaf03c4cfd827187888f650d116af53a91b46cc63e8d09853ceae47dc24493041c31d4ad67d166a15149fdbfc3c48165795f232df22c1d44ca45ec30116026664ba4328f3cb7a6538fe25e47b61338d38e558762a375c8bb2a6ab6929c28f90512ff6373cd503e92d1e4ccdae5b2ab6a3d4edd896363f4c646db6f17a23313ad7ed6534aa56aab10f64e1bf302a115b236c5061c48ea22a252e26b380af624b8d02c06a83a690000000354000000000000000000000007e680011bc7dc25a0001f791d500011d00014101910001a48a0fb1304481e75c40001af8af00009f02afe3073bc00000024904596cf3c6916a0002b31822a8769c25c9fdd12671400033053c60001eb0002bc30f243d8baccae9d35140434fb025876db7aa18a3d324db9e54aa000000000000000000000029bc2520004e28854d721f32a18000d7d00013e53b031f9534165f5f2da7378c0000055000000000009446f81b59db4967346a8ca59f1f823884321853c437fb8292ef5aa10e4fb9a2f08a38cb75e9ac85d0001b28c162f009345a5c4950e000084acb71064c4c96e6e310b307da968126f97f6986e1dcd6fbb480029805eb0002ddc0ee67664e2f7a25356944e047800007b2f680d436575e4041d523db6d0564425c9b8f7d46fb255b24e7c9dc073d3dc4bbb7f46a10ed179a1dc6980a406f756ae2495831711dcef85be37437040102404fa0003c59ca8fa80000001970df67f880000012bf4c080023cc9b91b0d23ce9616cb581b721da00089b4a52d9c7f40002de81ec98da2a800000008a0000000e0e58900010d91c6000ad8ae0173643400047c0000bbc55a19f00004d169f3ad57272b63180e88ff31da5dc32b2db266a52d9b7cea555d10cd87aac071883dc6e006f23b33f508695e000b160000a8a00044b
  | 31 => 0x63bbec00000047843dc000c9f4df336257429293b80024a01c62b9a7780009f16cbc5628340002a641997760007ce8000000ca9502829833a0000000000b9ed746973fcc036a9543329ec00121302500000005ce00054318ae2b38148002a9a0009c7264800
  | _ => 0
def gbK3 : Nat → Nat
  | 0 => 0x8604c431a5385588604c431a9384588604c431a9084588604c431ac286188604c431e4365188604c431e8364188604c431e8064188604c431ac3825d4604c431ac0825d4604c431a53855c8604c431a93845c8604c431a90845c8604c431a51851c8604c431a92841c8604c431a91841c8604c431a9284d48604c431a9184d48604c431a9284948604c431a9184948604c431e4152148604c431a5285908604c431a5185908604c431e8142108604c431cc3621c13154031cc0621c13154031cc2621c13114031cc1621c13114031d12541c1310c721d11541c1310c72190c835c25450a21a29809506050a2190c835c054508218e0805c46350821929801d44350821a29801506050821a84835904148421aa0805904148421c847418d3148421cc0631c13148421c2a765c05450b20c29769c35410a20c27541c56010a20a2a85d906050920e0b6414c6050920d23741c14214520a5281d4c604c520a5283d44604c520c0d7414e620c520a2584988510c520c52651c1310c520c50651c1310c520d13541c1310c520d10541c1310c520e04535086150120aa0805086150120e04635085150120b20805085150120a148158c6355020a188058c6355020a14835846155020a30805846155020c0d541cd6010820c25541c56010820a29859916010820a26811d954cc820c25541c5600c820a508154c604c420a5083544604c42091487551310c420c53651c1310c420c51651c1310c420d12541c1310c420d11541c1310c420a0e831d9548842082f87550638842082c875516008420c0d541cd600842082f87d974250020c0d7518f4250020a2585d086150020c29655c042100209a0815c04210020a0e83dd95448020a2681dd9544802082e869d95448020a0c865536348020a0e865506348020a0c865506348020a24865536148020e055418f6148020a26865506148020a24865506148020e0554d8c6148020e055418c6148020a0e83d516295310c0d649cf5294b1082e879954210b10a0e839954210b10c2a651c14210b10a0d829506350310a25829506150310a0e83d51621031082d871925248310c0d7418e5248310a2584948614831082f875935208310c0d649cf5208310d06749cb530c610c51769c3530c610d42729c3530c610d41729c3530c610d13541c1310c510d10541c1310c510d43521c1310c510d40521c1310c510c29651c14210810d04741c9530c410d13741c1530c410d10741c1530c410d43721c1530c410d40721c1530c4108d0835c06408410a25851914208410aa1801914208410ca0641c14208410c25755884110010990835c041100109a0825c04110010ca1625c041100109c0825c0310c010992849c8310c010c257559021080109a0845c02108010ca1645c021080109c0835c02108010a518518c3184010
  | 1 => 0x42ecef8a61c2735a000e288ae00012b27d6d548c6918d0508c6e5213d091224869250063499176567800b8629db56b8aa1a415970e00001764e0c1ae32000434c943200000000025a24000010c4400002a9d28e7a28b51e43f6fd9800e60010294500fba80000add7a9e9b000882d50610004c0000584cc00208021400002cc00006f001aee250158007e3546c012d99000580000269e03d004b8000055b8000000050a900056419f425001c5ea00188c086000000000ed003a25000b0164c9555aa3800007293400ca2d00100bd84254a60e0000000c30000150dd07c766ec9a9cce70542621e440030bec000d003dc783e02a655a0083cd0bd3f000080e9d0032000002b9156400000027c006ca7c00be823c400000008c000c002e968003b800da2b000a4001c303ae4a0062002c8004b0000146a5d8dc31809d1544ec628021e730035a265d0000000784153801680025016425c06e8200005a4013a100000000004f4000000000000008431a0000040604000049c00001a801a21d74d59a4a39a80c5c8d8a29c3c657fabc22c7584aca54d7211000fe53000fed8125508e00002c63d58002a57920199e4509c2fd01e68c3b240d03a7c8482a584c4d80006453b9032c000000000603f05b2a000a800dc9e50d98b73d801b749000282e838e33a2c2700001fab600122607c393d91f5700024d25b363bc32b942c910d091b24de8880039e2a971dc421a9eb10bd20160da01e504286e806010071001811080000410cd34611018100758200014600930800310000114338a2c204018b38438308201104028404400000b0420800050051031440010414800420020000831c61400c7a84835846150842aa0805846150842a0e831d94294442aa0805086154042a2681dd9425404292a861c14254042c2a861c14254042a248650b6154042b208050b6154042a28805086154042a24865086154042e07635086154042e04635086154042b20805086154042a30805086154042a60805086154042e23805086154042a24805086154042e20805086154042a2080508615404290c835c25250a41a29809486050a418b0805c46350841d04731494110531950815ce4214131950835c64214131b108350441141318d0805cc6150831928805d5421083182e879954210831a92848c8604c431a91848c8604c431a8684990624c431ac280990624c431894865d2524c4318d280dd9424c431a8486508424c431e806418b604c431c867418a604c431ac382580604c431ac082580604c431e8364d88604c431a9284988604c431a9184988604c431ac28298
  | _ => 0
def gbK2 : Nat → Nat
  | 0 => 0x8300000005400002016271cc38a800006400640005ab8a012004c0961e80d8c805086154042d0031900a10c2a808520893602521814290641126c04a83028510c8224d801506050821d0029900a10c2a0241a0063201421454048281527328e0a1085884a024d801914208410a10ca8c8382841082188083589701044004214130b22e01084008620590835c02108010
  | _ => 0
def gbN (k : Nat) : Nat :=
  match k with
  | 8 => 1
  | 7 => 22
  | 6 => 969
  | 5 => 5184
  | 4 => 3009
  | 3 => 181
  | 2 => 13
  | _ => 0
def gbR (k i : Nat) : Nat :=
  match k with
  | 8 => packedAt gbK8 (i*5) 5
  | 7 => packedAt gbK7 (i*16) 16
  | 6 => packedAt gbK6 (i*27) 27
  | 5 => packedAt gbK5 (i*38) 38
  | 4 => packedAt gbK4 (i*49) 49
  | 3 => packedAt gbK3 (i*60) 60
  | 2 => packedAt gbK2 (i*71) 71
  | _ => 0
def gbI (k h : Nat) : Nat :=
  match k with
  | 8 => packedAt gbK8 (6+((h/1+packedAt gbK8 (5+(h % 1)*1) 1) % 2)*1) 1
  | 7 => packedAt gbK7 (404+((h/13+packedAt gbK7 (352+(h % 13)*4) 4) % 66)*6) 6
  | 6 => packedAt gbK6 (29901+((h/623+packedAt gbK6 (26163+(h % 623)*6) 6) % 2582)*11) 11
  | 5 => packedAt gbK5 (227700+((h/3412+packedAt gbK5 (196992+(h % 3412)*9) 9) % 12284)*14) 14
  | 4 => packedAt gbK4 (163105+((h/1958+packedAt gbK4 (147441+(h % 1958)*8) 8) % 7052)*13) 13
  | 3 => packedAt gbK3 (11538+((h/113+packedAt gbK3 (10860+(h % 113)*6) 6) % 469)*9) 9
  | 2 => packedAt gbK2 (937+((h/7+packedAt gbK2 (923+(h % 7)*2) 2) % 44)*5) 5
  | _ => 0
def gbPos : Nat → Bits
  | 0 => 0xfffffffffffffffff03ffffffffffffe1fffff
  | 1 => 0x7f80fffffc07fffffc0fc0ffffc0fffe47e3f
  | 2 => 0xf8000fe03fff80ffffff000fc0fff07ff863c7
  | 3 => 0xfffff0003fffff01fffffff000ffff81ff83f8
  | 4 => 0xffffffffc0000001ffffffffff000001fffc00
  | _ => 0
def gbNeg : Nat → Bits
  | 0 => 0x908602284491224200b2c92c92d10a209acdb
  | 1 => 0x4252a54518872448d2c0550572548d54e4562d
  | 2 => 0x57454989ad120e9175550289989ba479786346
  | 3 => 0x64618d163224481d99a69b2020e2ce11b683b0
  | 4 => 0x87860e183c3870e1ee38e3ce3c030861df7800
  | _ => 0
def gbAtlas : Atlas := ⟨8,rawDecor 31 gbPos gbNeg, 0xea88a880ea88a880ea88a880ea88a880ea88a880ea88a880ea88a880ea88a880ea88a880ea88a880ea88a880ea88a880ea88a880ea88a880ea88a880ea88a880, gbN, gbR, (fun _ _ => 0), gbI⟩
end PEqualNP.Outside.L_meta_85251
namespace PEqualNP.Outside.L_meta_85251
open PEqualNP.Outside.L_meta_85251.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_8_0 : Interval gbAtlas 8 0 1 := block_range (n:=1) (by decide +kernel)
theorem allgb_8 : Interval gbAtlas 8 0 1 := bgb_8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_7_0 : Interval gbAtlas 7 0 22 := block_range (n:=22) (by decide +kernel)
theorem allgb_7 : Interval gbAtlas 7 0 22 := bgb_7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_0 : Interval gbAtlas 6 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_32 : Interval gbAtlas 6 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_64 : Interval gbAtlas 6 64 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_96 : Interval gbAtlas 6 96 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_128 : Interval gbAtlas 6 128 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_160 : Interval gbAtlas 6 160 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_192 : Interval gbAtlas 6 192 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_224 : Interval gbAtlas 6 224 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_256 : Interval gbAtlas 6 256 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_288 : Interval gbAtlas 6 288 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_320 : Interval gbAtlas 6 320 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_352 : Interval gbAtlas 6 352 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_384 : Interval gbAtlas 6 384 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_416 : Interval gbAtlas 6 416 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_448 : Interval gbAtlas 6 448 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_480 : Interval gbAtlas 6 480 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_512 : Interval gbAtlas 6 512 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_544 : Interval gbAtlas 6 544 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_576 : Interval gbAtlas 6 576 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_608 : Interval gbAtlas 6 608 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_640 : Interval gbAtlas 6 640 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_672 : Interval gbAtlas 6 672 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_704 : Interval gbAtlas 6 704 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_736 : Interval gbAtlas 6 736 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_768 : Interval gbAtlas 6 768 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_800 : Interval gbAtlas 6 800 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_832 : Interval gbAtlas 6 832 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_864 : Interval gbAtlas 6 864 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_896 : Interval gbAtlas 6 896 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_928 : Interval gbAtlas 6 928 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_960 : Interval gbAtlas 6 960 9 := block_range (n:=9) (by decide +kernel)
theorem allgb_6 : Interval gbAtlas 6 0 969 := (concat (concat (concat (concat bgb_6_0 (concat bgb_6_32 bgb_6_64)) (concat (concat bgb_6_96 bgb_6_128) (concat bgb_6_160 bgb_6_192))) (concat (concat (concat bgb_6_224 bgb_6_256) (concat bgb_6_288 bgb_6_320)) (concat (concat bgb_6_352 bgb_6_384) (concat bgb_6_416 bgb_6_448)))) (concat (concat (concat (concat bgb_6_480 bgb_6_512) (concat bgb_6_544 bgb_6_576)) (concat (concat bgb_6_608 bgb_6_640) (concat bgb_6_672 bgb_6_704))) (concat (concat (concat bgb_6_736 bgb_6_768) (concat bgb_6_800 bgb_6_832)) (concat (concat bgb_6_864 bgb_6_896) (concat bgb_6_928 bgb_6_960)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_0 : Interval gbAtlas 5 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_32 : Interval gbAtlas 5 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_64 : Interval gbAtlas 5 64 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_96 : Interval gbAtlas 5 96 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_128 : Interval gbAtlas 5 128 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_160 : Interval gbAtlas 5 160 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_192 : Interval gbAtlas 5 192 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_224 : Interval gbAtlas 5 224 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_256 : Interval gbAtlas 5 256 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_288 : Interval gbAtlas 5 288 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_320 : Interval gbAtlas 5 320 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_352 : Interval gbAtlas 5 352 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_384 : Interval gbAtlas 5 384 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_416 : Interval gbAtlas 5 416 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_448 : Interval gbAtlas 5 448 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_480 : Interval gbAtlas 5 480 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_512 : Interval gbAtlas 5 512 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_544 : Interval gbAtlas 5 544 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_576 : Interval gbAtlas 5 576 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_608 : Interval gbAtlas 5 608 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_640 : Interval gbAtlas 5 640 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_672 : Interval gbAtlas 5 672 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_704 : Interval gbAtlas 5 704 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_736 : Interval gbAtlas 5 736 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_768 : Interval gbAtlas 5 768 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_800 : Interval gbAtlas 5 800 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_832 : Interval gbAtlas 5 832 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_864 : Interval gbAtlas 5 864 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_896 : Interval gbAtlas 5 896 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_928 : Interval gbAtlas 5 928 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_960 : Interval gbAtlas 5 960 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_992 : Interval gbAtlas 5 992 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1024 : Interval gbAtlas 5 1024 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1056 : Interval gbAtlas 5 1056 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1088 : Interval gbAtlas 5 1088 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1120 : Interval gbAtlas 5 1120 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1152 : Interval gbAtlas 5 1152 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1184 : Interval gbAtlas 5 1184 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1216 : Interval gbAtlas 5 1216 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1248 : Interval gbAtlas 5 1248 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1280 : Interval gbAtlas 5 1280 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1312 : Interval gbAtlas 5 1312 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1344 : Interval gbAtlas 5 1344 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1376 : Interval gbAtlas 5 1376 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1408 : Interval gbAtlas 5 1408 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1440 : Interval gbAtlas 5 1440 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1472 : Interval gbAtlas 5 1472 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1504 : Interval gbAtlas 5 1504 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1536 : Interval gbAtlas 5 1536 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1568 : Interval gbAtlas 5 1568 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1600 : Interval gbAtlas 5 1600 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1632 : Interval gbAtlas 5 1632 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1664 : Interval gbAtlas 5 1664 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1696 : Interval gbAtlas 5 1696 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1728 : Interval gbAtlas 5 1728 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1760 : Interval gbAtlas 5 1760 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1792 : Interval gbAtlas 5 1792 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1824 : Interval gbAtlas 5 1824 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1856 : Interval gbAtlas 5 1856 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1888 : Interval gbAtlas 5 1888 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1920 : Interval gbAtlas 5 1920 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1952 : Interval gbAtlas 5 1952 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1984 : Interval gbAtlas 5 1984 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2016 : Interval gbAtlas 5 2016 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2048 : Interval gbAtlas 5 2048 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2080 : Interval gbAtlas 5 2080 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2112 : Interval gbAtlas 5 2112 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2144 : Interval gbAtlas 5 2144 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2176 : Interval gbAtlas 5 2176 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2208 : Interval gbAtlas 5 2208 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2240 : Interval gbAtlas 5 2240 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2272 : Interval gbAtlas 5 2272 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2304 : Interval gbAtlas 5 2304 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2336 : Interval gbAtlas 5 2336 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2368 : Interval gbAtlas 5 2368 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2400 : Interval gbAtlas 5 2400 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2432 : Interval gbAtlas 5 2432 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2464 : Interval gbAtlas 5 2464 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2496 : Interval gbAtlas 5 2496 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2528 : Interval gbAtlas 5 2528 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2560 : Interval gbAtlas 5 2560 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2592 : Interval gbAtlas 5 2592 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2624 : Interval gbAtlas 5 2624 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2656 : Interval gbAtlas 5 2656 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2688 : Interval gbAtlas 5 2688 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2720 : Interval gbAtlas 5 2720 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2752 : Interval gbAtlas 5 2752 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2784 : Interval gbAtlas 5 2784 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2816 : Interval gbAtlas 5 2816 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2848 : Interval gbAtlas 5 2848 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2880 : Interval gbAtlas 5 2880 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2912 : Interval gbAtlas 5 2912 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2944 : Interval gbAtlas 5 2944 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2976 : Interval gbAtlas 5 2976 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3008 : Interval gbAtlas 5 3008 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3040 : Interval gbAtlas 5 3040 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3072 : Interval gbAtlas 5 3072 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3104 : Interval gbAtlas 5 3104 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3136 : Interval gbAtlas 5 3136 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3168 : Interval gbAtlas 5 3168 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3200 : Interval gbAtlas 5 3200 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3232 : Interval gbAtlas 5 3232 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3264 : Interval gbAtlas 5 3264 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3296 : Interval gbAtlas 5 3296 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3328 : Interval gbAtlas 5 3328 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3360 : Interval gbAtlas 5 3360 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3392 : Interval gbAtlas 5 3392 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3424 : Interval gbAtlas 5 3424 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3456 : Interval gbAtlas 5 3456 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3488 : Interval gbAtlas 5 3488 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3520 : Interval gbAtlas 5 3520 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3552 : Interval gbAtlas 5 3552 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3584 : Interval gbAtlas 5 3584 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3616 : Interval gbAtlas 5 3616 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3648 : Interval gbAtlas 5 3648 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3680 : Interval gbAtlas 5 3680 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3712 : Interval gbAtlas 5 3712 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3744 : Interval gbAtlas 5 3744 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3776 : Interval gbAtlas 5 3776 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3808 : Interval gbAtlas 5 3808 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3840 : Interval gbAtlas 5 3840 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3872 : Interval gbAtlas 5 3872 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3904 : Interval gbAtlas 5 3904 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3936 : Interval gbAtlas 5 3936 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3968 : Interval gbAtlas 5 3968 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4000 : Interval gbAtlas 5 4000 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4032 : Interval gbAtlas 5 4032 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4064 : Interval gbAtlas 5 4064 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4096 : Interval gbAtlas 5 4096 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4128 : Interval gbAtlas 5 4128 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4160 : Interval gbAtlas 5 4160 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4192 : Interval gbAtlas 5 4192 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4224 : Interval gbAtlas 5 4224 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4256 : Interval gbAtlas 5 4256 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4288 : Interval gbAtlas 5 4288 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4320 : Interval gbAtlas 5 4320 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4352 : Interval gbAtlas 5 4352 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4384 : Interval gbAtlas 5 4384 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4416 : Interval gbAtlas 5 4416 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4448 : Interval gbAtlas 5 4448 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4480 : Interval gbAtlas 5 4480 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4512 : Interval gbAtlas 5 4512 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4544 : Interval gbAtlas 5 4544 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4576 : Interval gbAtlas 5 4576 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4608 : Interval gbAtlas 5 4608 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4640 : Interval gbAtlas 5 4640 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4672 : Interval gbAtlas 5 4672 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4704 : Interval gbAtlas 5 4704 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4736 : Interval gbAtlas 5 4736 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4768 : Interval gbAtlas 5 4768 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4800 : Interval gbAtlas 5 4800 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4832 : Interval gbAtlas 5 4832 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4864 : Interval gbAtlas 5 4864 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4896 : Interval gbAtlas 5 4896 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4928 : Interval gbAtlas 5 4928 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4960 : Interval gbAtlas 5 4960 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4992 : Interval gbAtlas 5 4992 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_5024 : Interval gbAtlas 5 5024 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_5056 : Interval gbAtlas 5 5056 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_5088 : Interval gbAtlas 5 5088 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_5120 : Interval gbAtlas 5 5120 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_5152 : Interval gbAtlas 5 5152 32 := block_range (n:=32) (by decide +kernel)
theorem allgb_5 : Interval gbAtlas 5 0 5184 := (concat (concat (concat (concat (concat (concat (concat bgb_5_0 bgb_5_32) (concat bgb_5_64 (concat bgb_5_96 bgb_5_128))) (concat (concat bgb_5_160 bgb_5_192) (concat bgb_5_224 (concat bgb_5_256 bgb_5_288)))) (concat (concat (concat bgb_5_320 bgb_5_352) (concat bgb_5_384 (concat bgb_5_416 bgb_5_448))) (concat (concat bgb_5_480 bgb_5_512) (concat bgb_5_544 (concat bgb_5_576 bgb_5_608))))) (concat (concat (concat (concat bgb_5_640 bgb_5_672) (concat bgb_5_704 (concat bgb_5_736 bgb_5_768))) (concat (concat bgb_5_800 bgb_5_832) (concat bgb_5_864 (concat bgb_5_896 bgb_5_928)))) (concat (concat (concat bgb_5_960 bgb_5_992) (concat bgb_5_1024 (concat bgb_5_1056 bgb_5_1088))) (concat (concat bgb_5_1120 bgb_5_1152) (concat bgb_5_1184 (concat bgb_5_1216 bgb_5_1248)))))) (concat (concat (concat (concat (concat bgb_5_1280 bgb_5_1312) (concat bgb_5_1344 (concat bgb_5_1376 bgb_5_1408))) (concat (concat bgb_5_1440 bgb_5_1472) (concat bgb_5_1504 (concat bgb_5_1536 bgb_5_1568)))) (concat (concat (concat bgb_5_1600 bgb_5_1632) (concat bgb_5_1664 (concat bgb_5_1696 bgb_5_1728))) (concat (concat bgb_5_1760 bgb_5_1792) (concat bgb_5_1824 (concat bgb_5_1856 bgb_5_1888))))) (concat (concat (concat (concat bgb_5_1920 bgb_5_1952) (concat bgb_5_1984 (concat bgb_5_2016 bgb_5_2048))) (concat (concat bgb_5_2080 bgb_5_2112) (concat bgb_5_2144 (concat bgb_5_2176 bgb_5_2208)))) (concat (concat (concat bgb_5_2240 bgb_5_2272) (concat bgb_5_2304 (concat bgb_5_2336 bgb_5_2368))) (concat (concat bgb_5_2400 (concat bgb_5_2432 bgb_5_2464)) (concat bgb_5_2496 (concat bgb_5_2528 bgb_5_2560))))))) (concat (concat (concat (concat (concat (concat bgb_5_2592 bgb_5_2624) (concat bgb_5_2656 (concat bgb_5_2688 bgb_5_2720))) (concat (concat bgb_5_2752 bgb_5_2784) (concat bgb_5_2816 (concat bgb_5_2848 bgb_5_2880)))) (concat (concat (concat bgb_5_2912 bgb_5_2944) (concat bgb_5_2976 (concat bgb_5_3008 bgb_5_3040))) (concat (concat bgb_5_3072 bgb_5_3104) (concat bgb_5_3136 (concat bgb_5_3168 bgb_5_3200))))) (concat (concat (concat (concat bgb_5_3232 bgb_5_3264) (concat bgb_5_3296 (concat bgb_5_3328 bgb_5_3360))) (concat (concat bgb_5_3392 bgb_5_3424) (concat bgb_5_3456 (concat bgb_5_3488 bgb_5_3520)))) (concat (concat (concat bgb_5_3552 bgb_5_3584) (concat bgb_5_3616 (concat bgb_5_3648 bgb_5_3680))) (concat (concat bgb_5_3712 bgb_5_3744) (concat bgb_5_3776 (concat bgb_5_3808 bgb_5_3840)))))) (concat (concat (concat (concat (concat bgb_5_3872 bgb_5_3904) (concat bgb_5_3936 (concat bgb_5_3968 bgb_5_4000))) (concat (concat bgb_5_4032 bgb_5_4064) (concat bgb_5_4096 (concat bgb_5_4128 bgb_5_4160)))) (concat (concat (concat bgb_5_4192 bgb_5_4224) (concat bgb_5_4256 (concat bgb_5_4288 bgb_5_4320))) (concat (concat bgb_5_4352 bgb_5_4384) (concat bgb_5_4416 (concat bgb_5_4448 bgb_5_4480))))) (concat (concat (concat (concat bgb_5_4512 bgb_5_4544) (concat bgb_5_4576 (concat bgb_5_4608 bgb_5_4640))) (concat (concat bgb_5_4672 bgb_5_4704) (concat bgb_5_4736 (concat bgb_5_4768 bgb_5_4800)))) (concat (concat (concat bgb_5_4832 bgb_5_4864) (concat bgb_5_4896 (concat bgb_5_4928 bgb_5_4960))) (concat (concat bgb_5_4992 (concat bgb_5_5024 bgb_5_5056)) (concat bgb_5_5088 (concat bgb_5_5120 bgb_5_5152))))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_0 : Interval gbAtlas 4 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_32 : Interval gbAtlas 4 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_64 : Interval gbAtlas 4 64 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_96 : Interval gbAtlas 4 96 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_128 : Interval gbAtlas 4 128 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_160 : Interval gbAtlas 4 160 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_192 : Interval gbAtlas 4 192 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_224 : Interval gbAtlas 4 224 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_256 : Interval gbAtlas 4 256 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_288 : Interval gbAtlas 4 288 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_320 : Interval gbAtlas 4 320 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_352 : Interval gbAtlas 4 352 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_384 : Interval gbAtlas 4 384 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_416 : Interval gbAtlas 4 416 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_448 : Interval gbAtlas 4 448 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_480 : Interval gbAtlas 4 480 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_512 : Interval gbAtlas 4 512 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_544 : Interval gbAtlas 4 544 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_576 : Interval gbAtlas 4 576 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_608 : Interval gbAtlas 4 608 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_640 : Interval gbAtlas 4 640 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_672 : Interval gbAtlas 4 672 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_704 : Interval gbAtlas 4 704 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_736 : Interval gbAtlas 4 736 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_768 : Interval gbAtlas 4 768 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_800 : Interval gbAtlas 4 800 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_832 : Interval gbAtlas 4 832 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_864 : Interval gbAtlas 4 864 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_896 : Interval gbAtlas 4 896 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_928 : Interval gbAtlas 4 928 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_960 : Interval gbAtlas 4 960 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_992 : Interval gbAtlas 4 992 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1024 : Interval gbAtlas 4 1024 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1056 : Interval gbAtlas 4 1056 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1088 : Interval gbAtlas 4 1088 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1120 : Interval gbAtlas 4 1120 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1152 : Interval gbAtlas 4 1152 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1184 : Interval gbAtlas 4 1184 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1216 : Interval gbAtlas 4 1216 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1248 : Interval gbAtlas 4 1248 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1280 : Interval gbAtlas 4 1280 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1312 : Interval gbAtlas 4 1312 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1344 : Interval gbAtlas 4 1344 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1376 : Interval gbAtlas 4 1376 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1408 : Interval gbAtlas 4 1408 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1440 : Interval gbAtlas 4 1440 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1472 : Interval gbAtlas 4 1472 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1504 : Interval gbAtlas 4 1504 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1536 : Interval gbAtlas 4 1536 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1568 : Interval gbAtlas 4 1568 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1600 : Interval gbAtlas 4 1600 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1632 : Interval gbAtlas 4 1632 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1664 : Interval gbAtlas 4 1664 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1696 : Interval gbAtlas 4 1696 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1728 : Interval gbAtlas 4 1728 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1760 : Interval gbAtlas 4 1760 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1792 : Interval gbAtlas 4 1792 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1824 : Interval gbAtlas 4 1824 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1856 : Interval gbAtlas 4 1856 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1888 : Interval gbAtlas 4 1888 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1920 : Interval gbAtlas 4 1920 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1952 : Interval gbAtlas 4 1952 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1984 : Interval gbAtlas 4 1984 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2016 : Interval gbAtlas 4 2016 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2048 : Interval gbAtlas 4 2048 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2080 : Interval gbAtlas 4 2080 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2112 : Interval gbAtlas 4 2112 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2144 : Interval gbAtlas 4 2144 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2176 : Interval gbAtlas 4 2176 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2208 : Interval gbAtlas 4 2208 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2240 : Interval gbAtlas 4 2240 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2272 : Interval gbAtlas 4 2272 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2304 : Interval gbAtlas 4 2304 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2336 : Interval gbAtlas 4 2336 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2368 : Interval gbAtlas 4 2368 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2400 : Interval gbAtlas 4 2400 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2432 : Interval gbAtlas 4 2432 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2464 : Interval gbAtlas 4 2464 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2496 : Interval gbAtlas 4 2496 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2528 : Interval gbAtlas 4 2528 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2560 : Interval gbAtlas 4 2560 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2592 : Interval gbAtlas 4 2592 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2624 : Interval gbAtlas 4 2624 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2656 : Interval gbAtlas 4 2656 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2688 : Interval gbAtlas 4 2688 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2720 : Interval gbAtlas 4 2720 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2752 : Interval gbAtlas 4 2752 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2784 : Interval gbAtlas 4 2784 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2816 : Interval gbAtlas 4 2816 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2848 : Interval gbAtlas 4 2848 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2880 : Interval gbAtlas 4 2880 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2912 : Interval gbAtlas 4 2912 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2944 : Interval gbAtlas 4 2944 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_2976 : Interval gbAtlas 4 2976 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_3008 : Interval gbAtlas 4 3008 1 := block_range (n:=1) (by decide +kernel)
theorem allgb_4 : Interval gbAtlas 4 0 3009 := (concat (concat (concat (concat (concat (concat bgb_4_0 bgb_4_32) (concat bgb_4_64 (concat bgb_4_96 bgb_4_128))) (concat (concat bgb_4_160 (concat bgb_4_192 bgb_4_224)) (concat bgb_4_256 (concat bgb_4_288 bgb_4_320)))) (concat (concat (concat bgb_4_352 (concat bgb_4_384 bgb_4_416)) (concat bgb_4_448 (concat bgb_4_480 bgb_4_512))) (concat (concat bgb_4_544 (concat bgb_4_576 bgb_4_608)) (concat bgb_4_640 (concat bgb_4_672 bgb_4_704))))) (concat (concat (concat (concat bgb_4_736 (concat bgb_4_768 bgb_4_800)) (concat bgb_4_832 (concat bgb_4_864 bgb_4_896))) (concat (concat bgb_4_928 (concat bgb_4_960 bgb_4_992)) (concat bgb_4_1024 (concat bgb_4_1056 bgb_4_1088)))) (concat (concat (concat bgb_4_1120 (concat bgb_4_1152 bgb_4_1184)) (concat bgb_4_1216 (concat bgb_4_1248 bgb_4_1280))) (concat (concat bgb_4_1312 (concat bgb_4_1344 bgb_4_1376)) (concat bgb_4_1408 (concat bgb_4_1440 bgb_4_1472)))))) (concat (concat (concat (concat (concat bgb_4_1504 (concat bgb_4_1536 bgb_4_1568)) (concat bgb_4_1600 (concat bgb_4_1632 bgb_4_1664))) (concat (concat bgb_4_1696 (concat bgb_4_1728 bgb_4_1760)) (concat bgb_4_1792 (concat bgb_4_1824 bgb_4_1856)))) (concat (concat (concat bgb_4_1888 (concat bgb_4_1920 bgb_4_1952)) (concat bgb_4_1984 (concat bgb_4_2016 bgb_4_2048))) (concat (concat bgb_4_2080 (concat bgb_4_2112 bgb_4_2144)) (concat bgb_4_2176 (concat bgb_4_2208 bgb_4_2240))))) (concat (concat (concat (concat bgb_4_2272 (concat bgb_4_2304 bgb_4_2336)) (concat bgb_4_2368 (concat bgb_4_2400 bgb_4_2432))) (concat (concat bgb_4_2464 (concat bgb_4_2496 bgb_4_2528)) (concat bgb_4_2560 (concat bgb_4_2592 bgb_4_2624)))) (concat (concat (concat bgb_4_2656 (concat bgb_4_2688 bgb_4_2720)) (concat bgb_4_2752 (concat bgb_4_2784 bgb_4_2816))) (concat (concat bgb_4_2848 (concat bgb_4_2880 bgb_4_2912)) (concat bgb_4_2944 (concat bgb_4_2976 bgb_4_3008)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_0 : Interval gbAtlas 3 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_32 : Interval gbAtlas 3 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_64 : Interval gbAtlas 3 64 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_96 : Interval gbAtlas 3 96 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_128 : Interval gbAtlas 3 128 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_160 : Interval gbAtlas 3 160 21 := block_range (n:=21) (by decide +kernel)
theorem allgb_3 : Interval gbAtlas 3 0 181 := (concat (concat bgb_3_0 (concat bgb_3_32 bgb_3_64)) (concat bgb_3_96 (concat bgb_3_128 bgb_3_160)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_2_0 : Interval gbAtlas 2 0 13 := block_range (n:=13) (by decide +kernel)
theorem allgb_2 : Interval gbAtlas 2 0 13 := bgb_2_0
theorem allgb : ∀ k ≤ 8, ∀ i < count gbAtlas k, checkRow gbAtlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact allgb_2 i (by omega) hi
  · exact allgb_3 i (by omega) hi
  · exact allgb_4 i (by omega) hi
  · exact allgb_5 i (by omega) hi
  · exact allgb_6 i (by omega) hi
  · exact allgb_7 i (by omega) hi
  · exact allgb_8 i (by omega) hi
def Complete (g : Atlas) := ∀ k ≤ top g, ∀ i < count g k, checkRow g k i = true
theorem frozen {g : Atlas} {p n} (ready : Ready g p n) (complete : Complete g)
    (atRoot : vals g (top g) 0 = roots g) (row : 0 < count g (top g))
    (xs : List (Sig × Row × Row)) (pr : proper (target g))
    (test : checkEssential (target g) (roots g) xs=true) (names : xs.map Prod.fst=roots g) :
    Lower true (roots g) (target g) (top g+1) := by
  apply lower_impossible pr (essential_plain test).1 (essential_plain test).2
  · intro a ha
    exact essential_ok test a (List.mem_toFinset.mpr (names ▸ ha))
  · rw [←atRoot]
    exact checked ready _ complete 0 row

theorem boundgb (cert : Complete gbAtlas) : Lower true (roots gbAtlas) (target gbAtlas) 9 := by
  have ready : Ready gbAtlas (asRow gbPos) (asRow gbNeg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 6, 7),(inputs.getD 1 zero, 5, 7),(inputs.getD 2 zero, 3, 7),(inputs.getD 3 zero, 3, 11),(inputs.getD 4 zero, 3, 19)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
def fullRoots : List Sig := [inputs.getD 0 zero,inputs.getD 1 zero,inputs.getD 2 zero,inputs.getD 5 zero,inputs.getD 3 zero,inputs.getD 4 zero]
def fullWord : Sig := 0xeaeaeae0ea88a880eaeaeae0ea88a880eaeaeae0ea88a880eaeaeae0ea88a880eaeaeae0ea88a880eaeaeae0ea88a880eaeaeae0ea88a880eaeaeae0ea88a880
theorem fullBound (certgb : Complete gbAtlas) : Lower true fullRoots fullWord 10 := by
  have low := boundgb certgb
  have lift := lift_ok (u:=true) (ms:=fixRows 32 0) (raw:=fullRoots) (T:=fullWord) (xs:=[(inputs.getD 5 zero,5,37)]) (by decide +kernel) (proper_of _ (by decide +kernel)) (proper_of _ (by decide +kernel)) low
  have hc : ((([(inputs.getD 5 zero,5,37)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card) = 1 := by decide +kernel
  rw [hc] at lift
  exact lift
def posted (x : Fin 6 → Bool) : Bool := Nat.testBit (3941264008 * 2 ^ 32 + 3936936064) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def sample6 (r : Row) (i : Fin 6) := bit r (fullRoots.getD i.val zero)
theorem table6 : ∀ r, posted (sample6 r) = bit r fullWord := by decide +kernel
theorem raw6 : List.ofFn (fun i : Fin 6 => fullRoots.getD i.val zero) = fullRoots := by decide +kernel
theorem eval6 (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = posted x) : (execute gs fullRoots).getD o zero=fullWord := by
  apply bit_ext
  intro r
  have e : List.ofFn (sample6 r) = fullRoots.map (bit r) := by rw [←raw6,List.map_ofFn]; rfl
  rw [←bRead,exeBits gs r fullRoots (fun g hg => (legal g hg).1),←e]
  exact (h (sample6 r)).trans (table6 r)
theorem binaryLower (low : Lower true fullRoots fullWord 10)
    (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x)=posted x) : 10 ≤ gs.countP (fun g => !isNot g) := by
  have pg : proper fullWord := proper_of _ (by decide +kernel)
  have out := getRep (u:=true) (execute gs fullRoots) o
  rw [eval6 gs o legal h] at out
  unfold PEqualNP.Outside.L_meta_85251.Model.Repr at out
  rw [nrm_id (by decide +kernel : bit 0 fullWord=false)] at out
  obtain ⟨k,S,hk,run,sub⟩ := extractPlan gs fullRoots legal (by simp) pg (out.resolve_right (fun h => h pg))
  rw [nrm_map (by decide +kernel : fullRoots.all plainWord=true)] at sub
  have rr := list_run run S.toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  have supplied : supply true (fullRoots.map observe) (S.toList.map observe) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q,B,hr,hit,hq⟩ := contraction (observe_proper pg) rr _ Reach.start supplied
  have bound := low q B hr hit
  omega

def mono : List Gate := [⟨.and,[0,1]⟩,⟨.or,[6,3]⟩,⟨.and,[0,2]⟩,⟨.or,[8,5]⟩,⟨.and,[1,2]⟩,⟨.and,[4,9]⟩,⟨.or,[7,11]⟩,⟨.or,[4,9]⟩,⟨.and,[0,13]⟩,⟨.or,[14,10]⟩,⟨.and,[15,12]⟩]
theorem monoShape : ∀ g ∈ mono, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [mono, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem monoEval : ∀ x, Circuit.eval ⟨mono,16⟩ (List.ofFn x) = posted x := by decide +kernel
theorem solve (low : Lower true fullRoots fullWord 10) : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264008 * 2 ^ 32 + 3936936064) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264008 * 2 ^ 32 + 3936936064) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  obtain ⟨⟨gs, o⟩, legal, hsize, correct⟩ := hs
  by_cases clean : ∀ g ∈ gs, g.op ≠ GateOp.not
  · refine ⟨⟨gs, o⟩, ?_, hsize, correct⟩
    intro g hg
    obtain ⟨op, len⟩ := legal g hg
    refine ⟨?_, len⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op ⊢
    exact op.elim Or.inl (fun h => Or.inr (h.resolve_right (clean g hg)))
  · push Not at clean
    obtain ⟨a, ha, hop⟩ := clean
    have lo := binaryLower low gs o legal (fun x => correct x)
    have less : gs.countP (fun g => !isNot g) < gs.length := by
      by_contra! bad
      have e := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length bad) a ha
      simp [isNot, hop] at e
    refine ⟨⟨mono, 16⟩, monoShape, ?_, fun x => monoEval x⟩
    change mono.length ≤ s
    have hm : mono.length = 11 := rfl
    change gs.length ≤ s at hsize
    omega
end PEqualNP.Outside.L_meta_85251

open PEqualNP.Outside.L_meta_85251 in
theorem PEqualNP.Outside.L_meta_85251 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264008 * 2 ^ 32 + 3936936064) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264008 * 2 ^ 32 + 3936936064) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  solve (fullBound allgb)

