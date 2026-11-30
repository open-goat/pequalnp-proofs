import Mathlib
import PEqualNP.Defs

-- The signed live-wire search, its checker and the input-fixing lift are copied from the merged
-- L_meta_15281 and L_meta_10856 (same repository, Apache-2.0), which follow L_meta_8453 and L_meta_1667.
-- New here: the search tables for this six-input function, the lift and the AND/OR circuit.

namespace PEqualNP.Outside.L_meta_89754.Model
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


end PEqualNP.Outside.L_meta_89754.Model

namespace PEqualNP.Outside.L_meta_89754
open PEqualNP.Outside.L_meta_89754.Model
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

def mirrorSteps : List Move := [swapRows 33,swapRows 67]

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

end PEqualNP.Outside.L_meta_89754

namespace PEqualNP.Outside.L_meta_89754
open PEqualNP.Outside.L_meta_89754.Model
def gbK8 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def gbK7 : Nat → Nat
  | 0 => 0x2283c001701679411f022000ac0024a8000000000300080e2c05490013662800186854198c600c7006e500702108074001262000c10010b7fe43fd43fc43ff41fe41fd41fc41ff31fe31fd31fc31fe21fd21fc21ff30fe30fd30fc30ff10fe10fd10fc10
  | _ => 0
def gbK6 : Nat → Nat
  | 0 => 0x61fe320c3bc64187f4c830fe19061dc320c3fea2187f94430bf28861fd510c2faa2187f14430ffa0861fe410c3fa82187f10430ff98861fe310c3bc62187f4c430fe18861dc310c3fe42187f88430fe90861fc210c2fca0187fd0030ff20061fd400c3f880187fcc030ef98061fe300c3f460187f4c030ee98061f9300c3fea9885fd5310ff2a6217e54c43faa9885f55310fe2a6217c54c43fea7885fd4f10ff29e217e53c43faa7885f54f10fe29e217c53c43fe87887f90f10fea1e21fc43c43fea5887f94b10bf29621fd52c42faa5887f14b10be29621ff42c43fc85887f50b10fe21621ff32c43fc65887f4cb10fe19621ff41c43fc83887f50710fe20e21ff31c43fc63887f4c710fe18e21ff21c43fc43887f48710fe10e21ff40c43fc81887f50310fe20621ff30c43fc61887f4c310fe18621ff20c43fea9085fd5210ff2a4217e54843faa9085f55210fe2a4217c54843fea7085fd4e10ff29c217e53843faa7085f54e10fe29c217c53843fe87087f90e10fea1c21fc43843fea5085fd4a10ff294217e52843faa5085f54a10fe29421ff42843fc85087f50a10fe21421ff32843fc65087f4ca10fe194217d51843fe83087f90610fea0c21fc41843fe63087f8c610fe98c21fc31843fe43087dc8610ff10c21fd21843f843087d08610bf28421ff40843fc81087f50210fe20421ff30843fc61087f4c210fe18421ff20843fc41087fc4210fb88421fb10843fea8885fd5110dfaa2213f54443fca8885f95110feaa2217d54443f8a8885f15110de2a2213c54443fea6885fd4d10efa9a215f53443fca6885f94d10fea9a217d53443f8a6885f14d10ee29a215c53443fe86887f90d10fea1a21fc43443fea4885fd4910f7a92216f52443fca4885f94910fea92217d52443f8a4885f14910f6292216c52443fe84887f90910fea1221fc42443fe64887f8c910fe99221fc32443fe82887f90510fea0a21fc41443fe62887f8c510fe98a21fc31443fe42887f88510fe90a21fc21443fe80887f90110fea0221fc40443fe60887f8c110fe98221fc30443fe40887f88110fe90221ff10443f620887f84110fb08221ff54042fea8087f95010bf2a021fd54042faa8087f15010be2a021ff53042fea6087f94c10bf29821fd53042faa6087f14c10be29821ff43043fc86087f50c10fe21821ff52042fea4087f94810bf29021fd52042faa4087f14810be29021ff42043fc84087f50810fe21021ff32043fc64087f4c810fe190217e51043fe82087f90410fea0821fc41043fe62087f8c410fe98821fc31043fe42087dc8410ff10821fd21043f842087d08410bf28021ff40043fc80087f50010fe20021ff30043fc60087f4c010fe18021ff20043fc40087f48010fe10021ff10043ee20087f84010fd08021fd10043ea20087e44010
  | 1 => 0xc320c6fca218ffd0431ff20863fd410c7f88218ffcc431ef98863fe310c7ec6218ff4c431ee98863f5310c7fea018ff94031bf28063fd500c6faa018ff14031ffaa4437f54887fca910df95221feaa4437d54887f8a910df15221ffa9c437f53887fca710df94e21fea9c437d53887f8a710df14e21ffa1c43fe43887fa8710ff10e21bea9443ff42887fc8510ff50a21fe21443ff32887fc6510ff4ca21fe194437e51887fe8310ff90621fea0c43fc41887fe6310ff8c621fe98c43fc31887fe4310fdc8621ffa8443fe50886fca110ff54221bea8443fc50887fea690dfd4d21ff29a437e53487faa690df54d21fe29a437c53487fc8690ff50d21fe21a43ff41487fc8290ff50521fe20a43ff31487fc6290ff4c521fe18a43fe21487dc4290ffd4121bfa8243fe50487faa090ff14121be28243ff53086fea610ff94c21bf29843fd53086faa610ff14c21be29843fe43087fa8610ff10c21bf28843ff41087fc8210ff50421fe20843ff31087fc6210ff4c421fe18843fe21087ec4210ff48421fa90843e521087fea010ff94021bf28043fd50086faa010ff14021ffaa661fe54cc2fca9986f953309f2a661fd54cc2faa9986f553309eaa661fc54cc2f8a9987fd0f30ff21e61fd43cc3f887987fd4b30ff296617e52cc3faa5985f54b30fe29661ff42cc3fc85987f50b30fe21661ff32cc3fc65987f4cb30fe19661ff51cc3fca3985f94730fea8e617d51cc3f8a3987fd0730ff20e61fd41cc3f883987fcc730ff18e61fd31cc3f863987fc8730ff10e61fd21cc3f843987fd0330ffaa4617f548c3fca9185f95230feaa4617d548c3f8a9185f54e30ffa1c61fe438c3bc87187f50e30eea1c61fc438c3fea5187f94a30bf29461fd528c2faa5187f14a30ffa1461fe428c3fa85187f10a30ff99461fe328c3bc65187f4ca30fe19461dc328c3fea3187f94630bf28c61fd518c2faa3187f14630ffa0c61fe418c3fa83187f10630ff98c61fe318c3bc63187f4c630fe18c61dc318c3fe43187f88630fe90c61fc218c2fca1187fd0230ff20461ff308c3be61187ecc230ffaa2617f544c3fca8985f95130feaa2617d544c3f8a8985f15130ffa1a61fe434c3fa86987f10d30ffa92617f524c3fca4987f54930fe292617c524c3fe84987f90930fea1261fc424c3fe64987f8c930fe99261fc324c3fea2985fd4530ff28a61fd514c3f8a2985f14530ffa0a61fe414c3fa82987f10530ff98a61fe314c3fa62987f0c530ff90a61fe214c3fa42987f08530ffa0261fe404c3fa80987fcc130fd98261fe304c3bc60987fd5030bfaa061fe540c2fca8187f55030beaa061fc540c2f8a8185f94c30ffa1861fe430c3bc86187f50c30eea1861fc430c3fea4187f94830bf29061fd520c2faa4187f14830ffa1061fe420c3fa84187f10830ff99
  | 2 => 0xefaa121ff14243ff21a87be4350ffea2a1dfd4543ff28a87fd5150ff8a2a1df14543ffa82877f5050ffca0a1ff54143fe282877c5050efca621ff90c43ef21887fd4310fba8621e750c43ffa8887fe5110efca221ff54443bea8887fc5110ffea021ff94043bf28087fd5010efaa021ff14043ffa9e83fe53d06fca7a0ff54f41bea9e83fc53d07fe87a0efd0f41ff21e83fd43d077a87a0ff10f41ffa9683fe52d06fca5a0ff54b41bea9683fc52d07fe65a0ffd4341ff286837e50d07faa1a0df54341fe286837d54907fea720ff94e41bf29c83fd53906faa720ff14e41ffa1c83fe43907fa8720ff10e41ffa9483fe52906fca520ff54a41bea9483fc52907fe6520ff8ca41bf28c83ff419077e8320fdd0641ffa8483fe50906fca120ff54241bea8483fc50907fea6a0dfd4d41ff29a83fd53507f8a6a0df14d41ffa1a83bf43507fc86a0ff50d41dea1a83fc43507fea4a0dfd4941ff29283fd52507f8a4a0df14941ff99283fe32507fa64a0ffd0541fba0a83fe415077c82a0ffd4141bfa8283fe50507faa0a0ff14141be282837e54107fea620ff94c41bf29883de53106bca620ff54c41bea9883dd53106baa620ff14c41ffa1883fe43107fa8620ff10c41ffa9083fe52106fca420ff54841bea9083fc52107fe6420ff8c841fe99083fc32106fca220ffd0441dfa0883fe41107ec8220ff50441dea0883f541107fea020ff94041bf28083fd50106faa020ff14041ffaa6637f54cc7fca998df95331feaa6637d54cc7f8a998df15331ffa1e63fe43cc7bc8798ff50f31eea1e63fc43cc7fea598ff94b31bf29663fd52cc6faa598ff14b31ffa1663ff32cc7fc6598ff4cb31fe19663ff41cc7fc8398ff50731fe20e63ff50cc7fca198df94331fea86637d50cc7f8a198ffd5231bfaa463fe548c6fca918ff55231beaa463fc548c6f8a918df54e31ffa1c63fe438c7fa8718ff10e31ffa9463fe528c6fca518ff54a31bea9463fc528c7fe8518ff90a31ff99463fe328c7fa6518ff0ca31bf28c63ff418c7fc8318ff50631fe20c63ff318c7be6318fdcc631ffa8463fe508c6fca118ff54231bea8463fc508c7fea898dfd5131ff2a2637e544c7faa898df55131fe2a2637c544c7fe8698ff90d31ef21a63fd434c7ba8698ff10d31ffa92637f524c7fca498ff54931fe292637c524c7fe8498ff90931fea1263ff324c7fc6498ff4c931fe19263ff414c7fc8298ff50531fe20a63ff314c7ee6298ff8c531ef18a63ff504c6fea098ff94131fea8263fc504c6f8a098ffd5031bfaa063fe540c6fca818ef950319f2a063fd540c6faa818ef550319eaa063fc540c6f8a818df94c31ffa1863fe430c7fa8618ff10c31ffa9063fe520c6fca418ff54831bea9063fc520c7fe8418ff90831fea1063fc420c7fe6418ff8c831fe99063f
  | 3 => 0x3990004945b8006f3c14e92ca0000000000000000083800190d8e00332e8b000234f3c704300014f000000003174504040000033500176756bca27ad5f2cced0000000000000000000000a8e000c7985448002d1299c8000000000000568000000000000d80000000000000000000000007ccca0001e6000000000cb000000000000000000000000000000000986d2f4a5b00001d8003dd000d9c000000000024c000000000005635138fe095ec2d21862e3740da12c00000b9600000000000000815e700000000000000000006ea000000a4000000000000004f6750004018080006c80065ef38458000000000009e40793dc5800bfe000af1d7ca10800000000051190800000002c080061200000000ae0002668bd000ca40000015e2980000000000259eaf4560d00041700000000000000000005f45e98519a65600187d45f15000000004e700189c0040e00000000000001318002de8ac51a31ba008f1dc0072d874000000000000000000000017c000005b200059dfaa5dbe8000000fae541780048c49c000008cc000000000000000047b0000000034c000000c513f000c50003ed0000000000000000000479000001a4693000af5c60000000038e80094c000004e30c86800000000045c000006c8000001c50000000019e9140000010853198c9cc7c000000004f89bc000000000000000000034e003835020f8002949f700117c2a0000000000036db6535498a05de8a7d8f80000000f3f5824acdec0022e2300000f679d36002b5d0d7fa000003c800000202800000170000827de1ecb50001cc20040200061004c00942100ca30002201041080c4000022240340840000801040118c000842001008094000100118065018240806010c220004009c00000600102210800014621042001ce100000100600040300c010800708000198800804000000094c1000010060101c00084453008200441380012086401000004a0000621880118421a00010880000020018a61000110023000420040040cac0840060000010010006000c2200c0008821000a300881004010080010400100000840200060188210004109001008050084128183200020040628428000e008001004a008000000030800010c2108480280a0284204a06070000080021000300000080050000300000080030002100821104000086200000200010096021000200000840300000004000002301c49000250000008000000020048100020010610802100040180030000500000008000040210002018000000000802080000840100080080005802700406004030000000020004800044108c4218efaa921df94e43ffa1c87df4390ffea521ff94a43bf29487fd5290efaa521ff14a43ffa8c87fe5190efca321ff54643bea8c87fc5190ffea121ff94243bf28487fd509
  | 4 => 0x66600000000000978003120003b00020b336aeaaceadaf92fadd9d55d3e169acb5db8000001d9000a4c0000068c51dcf400000a34001c20f7000a100000000000148a3b00000000492c4400000000b6b2100040c0000005f0005ba2439d80000000000000000000000000000000000089897c0000012c0017b80000000000000000000000cc36e00000000c1200362d300000003c000a10ae00000000000000000000000f1800000000f9000c65bb91402a0005d800000000000001fa330002cc43300000000000000000000000000000000000000338000001501f08005e6000005b441a0000000000169c002870015260e91ed38000000002926ac0000000000000000000001178001fe9061e106000000000006c40034500000000011000001bf8000000000032680000000000000b8e00000000000000f0000000002c99f369d9853be47aaec8a361613a6df095311268002640000000000000000000329800000000000000008cc48ac80002ac0000d000fd5df0400d45340009c000e5800000154001348000000000000000066c00000000ad46b10301cbc00051ba7600000000bac00000000000002cd0000000000000000000000000b84000000370000028814ecdc001702ac0013b3700000000000006e00000000554001a688c80061c33e855f199e00103b5584200042ae100131ce7800000000f45c35a2000003d27f0000000000000000000000000000000a6d71800000000000dd8000000001e00000000000000abaccf53673000000000000012382288436da634b724001cf8000001f60c80046047b45f6700700000134000688002f2000000002278000d64f887cda001b9c000000000000000026a0009b9950000011059c6d000093000001939e60005d20000053fb1302800000000f52f1000000001c6c46c677600019322c001098000018ec001b20000000000000020c0000067d2c1900000000000000000000000000d0600203000001ac400000000cb400000000002e0800000000002270040030b00077a0011c00073200000000000728003b7ddeac8f80000004c091000000000000008ea00000000000000000000000039a00014f58400000df729563cf602bb00e6e1b270b30fdd643f000000687c46f40006a100026000171b922880014013e000000000980000072900000000000000aa40000000000000279001a9efa800000000004230000000000000000182ab900000000515000000000000008d000000784002cb88c1af6d800000000000000000015100000000000000000000000ef1c61ec0000000016c001fb0004ce002aa800000000003307d5846b40007e98321346237800241c1a0000000000000000000000342000000000001102c26d9023a0004f3000000158000003880000000000000000000
  | 5 => 0xc85960000000000000000001260018c85e9e567800307712000ed0dfbe548ddc5f300000000000c42000000000000000362900176800196a65adb5643d82000000000594000000000019ac000000000006900069e0000006300000000000c0385e75c222cfc5c00000854dc95bdf80002935800061600000710bd0a3f470004b0001be800ba20f4000000007961802d000000000008ca000000006940000017b0000007200000000014f143540000062cc32002e700000000247de641f16000000000000006519e11d35c800e1e00000107bbf237226d4000b5400162000ca8004a87c60000000000000019ba300000000388000305490009cc00302000bd7276be0000005be5b8000017f00000083c0015e35d000000000000000000069f00067ea5800000000001ee5d80020aa178ab1fb2a17c001a64003f7ac0000a800000054c0067fa6e0000039c000318003db8dc3b40000062b3c6ac0d10007f897800001364004c992800114c54da600310000b25695826cd00000000000c1e71000000dec001385e00000000000000000000000001128004450000000024e000003590e70015b5d3b40000002c3800c3cfb8000000f200221924000000005220000000000022599c3f0000000000000007200000737000000004422461c131800001b63550000000017f0000000006f188000fc800000000000000000000012e000000dfc8a8000009b0000000000000000000000000000000aa0000000000000000000000000000000000ce000778d15460009a709400000638afc0a5f96a8820abacd720f92c7800000f0c00000000002b4800000000000000466393a435757c8f6ab51478705cd8009a85580000000153400000000002288000ee000000000000000000018e000000990014a8000500012ee5f8006cc000001660000000042f8c80000000000000000000000000000000002d78b69270546367b3f0000000018b00000000000000000000c800000000000000000000009e8c600010b0001a400000000d6e8580000000000125000cb08ef381d2a21690000013e4001f1cf75f4003c60009467530a000002d5000b99c080000044aabc000000010d800639454000000000012ac7606c0000027e00017000000055000000000000016fc000001b0b0d0c800001c600000000000000000a72000004a100000000000000000006120000000066800000000343000000000000018d8000009700000000000000239c7ab21596a0800000004f08000009089e39125c0024000000000000000000003a100000000000000da22480000014a0005180000169800000000dccd22602b35de7439200000000000000000005e300000000000e6c9e8fe2db8da000003530000000000000000000000001c200600058c000000009c000000000000000001e90
  | 6 => 0x15680000052c00000000000000c886000000000000000b9800000000000000000015cc000000000000000000042800293dda000000000000000000000000000000000b94000000000026c0000009cc0000095800000000bb800000000000d40007261784cdff0007c0c04000001ea46a1f000000000004af30c000000000b60000000000075400000000000000b2000000000000000015d800db88d7683a200000000000000000ae000a0ef0400000085ae9bf31600058f86983b3e205d70000000000000000000000000b56000000007029780051d0006a000025012cec00000000000000000000000063148a00000000000000000000010e754800b1c000001140005d0d8000000000000000000016e000000000000000000000000038e000001b9a99c28005c506144ab95dd000002e4538000000000000000038c800000003058000003f40027508c001328000000b1c3ea2000145cf0000000000037a2be480000000000000000000000000000001b28ded0f8332d2ca800226ff03f94c000000a3800000001b80000000000052bdd00000000043e000668004a432813aa0d1e001400000000000000005d310000006b99ea82000810636998800005e8000000018f40000000000150800202000000000011a28724d000000000000000000000000000192eabdac00000000b460000000000000234800000000004ee0009d800000000000000f46480030ad88001c310d42b539875dd80000000000000c4b954478009399317b56a0000000580000000000447ba073000295000000005960000000007200000000000000000000001c0000005b1b1800325f30bec000b6000568224e18fe5c800000000000002967338ec0000000026c2ed2ce371f2000000000000000000004381658800728b242915b13ab9f9c90d0000027d800bda0011b000000e7c003970008dc00000000002518000000000001990f42400000000000000000003e8000000000000000039c000000000006e0004852e4002dc800000000000000000000000000156400000000000000000006cc00000000001f66bb0000000021ba3800000000000ac00000000000000000000001918000000000d10000000043800000001429ba7f4000005bace2a99628000018faa500049e002c5800626be800000000001ac33a5d400000585c85b78000002c154800000000a94002c000000000000000000f7800000cdc5a0bf00000000000000d64002669332d400379000000000007f2000002beb7c00032800d22001f3868444001ec64a9a5974002210015b2f4d437060000000000000087000000000ba800b32b6b3e000aa0354000e3d8c7769ad3c5f082800000001addafcfe000000000005a800000000000000003560000000004dd7a0000003a000000000000000035a3d
  | 7 => 0x21e000bd54a0004c4dd40000074304c001f400000000000000000004fa00044000000000000c4800000000000000000020fd5353b40400000d0072000697000000944aec5ed34000001b80019e800000000003d70000019300000026c00000bdc10400000000000002f13ac0027af20001120c9000000000003b90000004d63032800000000000000002e20015080045e828bef20800d2078b7c00000158800000b089fb5f3af009259375a400000000000000000002e378000000067000002de000ce400029800000e9400000000338000000ea0000047f0015bc0072c55c00372800c00000000000000000069d000000000000000000000020b1f6928007d000000000000000a14595a60000000000000000000000002ceba89379be920008897ec56800000000000000009a800000000001ef800000000005c06b5842a70000000021b80000157b29000000a280000000036f8f000001a140000000157e388000006d0d36a01e51ad8f4ff36a4a7824ca662b7e7780000106c0013a001d000024c0000015d1fd974000006f00e600130e77000284003460000000e01206200000000000c3f722160000000071200065c0000000000000649000002ba000001ca9cc6579413a4a7e3caad968ac18000039400000000002350000000000000000000000000d88000649d90003cf97800092000000130000026080000137c00121000cb80000060c0000000000000002a4b0019f41b000000a1abc634000000d10350007ac00000000001160941d4dae6b80000000000000000850005ac0014783a00000000272c49b420000000000000000000001c700069e000000000000000000018197cec3803080016454ba3f001b06f8000000552bd56e0005cc0000000184e680005e50a0000000011840000000031400086294000000000000017ea260012f4c600000000000000b7a00000400001a92f280016209800000000000000000013f5993c400113405000656002d70002ba002eb8009040029d41c94400000000ace0023900000000000000726003072443329f0003b115800000000000000000000000000000000000000000212002a79a3e3e0740fcf7870000000003638a00031225a000001ac000000000000002380073588322000452001c6800000000002d4800a06e98d4b3c0315180011c0010fc000000000000000093589b640000009254100000090c54104e5c0024f8000000000072859c0800000000000000000000000000000009c4c380000000000000050000000005d7219201c071eea7796465560012a0002c8000000000ba003348000000000036f180000000f046400000000186002c1f1100000000000a000033100097200000000604a0400000000000000000235e4004c02860000036a000003648d400082400
  | 8 => 0x1f9000990000006ee0007780000000000000000000004db7bc0000000000000000548000d8f06b8acc1bdc451dc000000006a800000000000a5000000000b50b08000002a4000000000006b80042d000000000000000028a000001784000001a6a680065b00000000000000000004cb000e1400255000fedc76cc0ad76caaefc00051400000806db19c800b9400000000b360000021ce62c0000000000504000000000000000000000000000000000005d400094c00000308002a28000000007e000000000002d60010d00000000000068000000000000000000025b0000011e26e14b000db9090000019d400000a2c000001cb7ca0020c4a76c000000000001c4c27800000000000000000000019a75a9e00022d000000000f8c6a0000004a000002938003a199000000000000000000000000000000000000000e56000000000000000000000000289800000000001ed42a000000003fe76e27000000000000a0001971b080047cc5dce8000000000000000019800000000ed8f50da07000374800000002f54b243a000000000000000000056c000004900007db8d80076a0000028d5214c40052122319e49eebdae00000000000000005b3d7e806b35cf596000001510008100039a00000248800000000006b5000000000004ba9fc775de0000ef4a8000013916bbe90000000000000000000689000000000000000000000002e000001780004300000000000344000d86bb800000001b68f25060018ac0000000000000000000000002c400000000000174a8800342000000005205dfbe40000000000303d86d4646c00000000000000000004ec002fc562001a4b1b000a8c005af0c4000000000000000035e0000033b3d6862002688000006775c6ae4ae000e88001104b2298000000000000054800000000000000000000f59e00000012b384000003a4001188000000f8001bf00002322cc2cbe00000000000a9c0000000000181810000b04fab100000002d17f09ceb038bdaa33a340003f2d0000002d885c0000000000000000000000000005bb000000000b700127b4357f0007b0004a90000037300038400000000000f1c00000000000000000000000000000000000170000000b6800baade00000000000000000000000000000000000000000000000000000001245340000000000000000000000000001080000017fa4bbb4b400000058da0ac32f7beb5a10c80070ecbce18001828ae0024a800e4400000000000000000007743c701c8c0000031542461b6b40034700000037d0cd4b4b556cddcda0026b1af0000000000035a0000063a48f338004a400000137800ba40000073c000fc00020bb1400361000000f8812721ce805b92800000000000000000018e800dd800324272000000000008b4384
  | 9 => 0x6180000030e2392ee3080034164e000000000002e5556bc0014f4006cb000003412e8b892b4000000000012855c00122e66000000001ff8439c48c000371da5c9d67caac34832448000000000040200000000551dc4000000000019b00020000000000000000818df000000000000000000008f8eb00000000000000000005cdaf6000002116344c800000000726bf000a7c000000004b400000000e12000006081889f4548ae00000000000aec00000000001a100033809000000000000000000000000000066ac05100000000000000000078b8e2fbb520b2000000004b6eff03511000000000000014bc000008b7ce8000000000000043b0008e8b2800000e00006580002c0bf62d0000
  | _ => 0
def gbK5 : Nat → Nat
  | 0 => 0xa320436d528c8109fd95320427e654c8109f595320427c654c810d794d320435d534c810db949320436d524c810bdd8532042f4614c810bed8132042f8604c8109fd94320427e650c8109f594320427c650c810af99032042bd640c8109f992510427d64944109f98e510427d63944109f58a510427d65d04109fd96410427d6590410cf952410433d5490410be98241042f960904109fd95410427f65104109f594410433e5410410cf55041042de6310410b758c41042fa6010410be580410427d65cc4109fd96310427d658c410d794e310435d538c410be98231042f9608c4109fd95310427f650c4109f59431042be640c410af590310435e530c410d754c31042fa600c410be580310427d65c8410bd597210437565c8410ddd4b210437552c8410bd583210427f65884109f596210436e5288410db54a21042f66188410be98221042f960884109fd95210427f65084109f594210436e5208410db54821043e52108410be98021042f96008410dd59421042756508410bd98821043e66208410ddd4821043e65208410dd54821043e55208410d954821043f26008410bd58021043f16008410bc580210427e64940109f592500427e63940109f58e500427e62940109f58a500427d6194010ddc86500437421940109f59740042de63d0010b758f400427f65900109f596400433e5490010cf55240042f66190010bd586400427f65500109fd94400427e65100109f594400427c6510010cf950400433d5410010bd98440042f561100109f59730042be64cc010af593300427f658c0109f596300435e538c010d754e30042f6618c010bd586300427f654c0109fd94300427e650c0109f594300427c650c010d794c300435d530c010bd98430042f5610c0109f597200427f65880109f596200436e5288010db54a20042f66188010bd58620043e421880109fd9520042bf6448010af19120042df6348010b718d20042f76148010bd185200427e65080109f594200427c6508010bd98420042f56108010f9084200437565c4010bd98b10042f462c4010bd58610043765184010be596100437965840109e59610042f96184010de94610043f25184010fcc8610043f021840109fd9510042bf6444010af19110042df6344010b718d10042ef6244010bb18910042f76544010ddd9510042776544010edd9110043b46444010f5d8d10043d46344010f9d8910042f66244010bd18910043e46244010b918910042f76044010dd94110043f34044010fc10110043f33044010fc0c110043f22044010fc48110042fb6544010ded95100427b6544010eed9110043b86444010f6d8d10043d86344010fad8910043e86244010bed8510043f36144010de94510043f25144010fcd0510043f04144010fccc510043f03144010fc88510043f12144010
  | 1 => 0x43d853c4110fad4b10443e852c4110cfd52104433c5484110d7d4e104435c5384110dbd4a104436c5284110edd5210443b45484110f5d4e10443d45384110f9d4a10443765284110dd14a10443e45284110d914a10443f350841109f98f540427d63d50109f98b540427d62d50109f987540437661d50109f983540437a60d50109f596540433f54950109f98e540427d63950109f98a540427d6295010cfd91540427f63550109f18d540427f62550109f189540427f61550109f585540433d5415010b798c54042dd6315010bb98854042ed62150109f990540433e64150109f98c540435e63150109798c540427d6315010d758c540425d63150109f988540436e62150109b988540427d6215010db588540426d62150109f984540437661150109f980540437a60150109f993530427d64d4c109f98b530427d62d4c109f987530437661d4c109f983530437a60d4c109f596530435f5394c109f992530427d6494c109f98a530427d6294c109fd91530427c6454c10d7d8d530427f6254c109f189530427f6154c109f585530427f6054c109f58153042be6414c10af590530435d5314c10bb98853042ed6214c109f990530433e6414c108f990530427d6414c10cf590530423d6414c109f98c530435e6314c109f988530436e6214c109b988530427d6214c10db588530426d6214c109f98453043766114c109f980530437a6014c109fd97430427e65d0c109f597430427c65d0c10cf953430433d54d0c109fd96430427e6590c109f596430427c6590c10d794e430435d5390c109fd95430427e6550c109f595430427c6550c10cf951430433d5450c10d794d430435d5350c10bdd8543042f46150c10bed8143042f86050c109fd94430427e6510c109f594430427c6510c10e750c430427e64d48109f593520427e63d48109f58f520437661d4810de983520427d6594810dbd4a520427e64948109f592520427e63948109f58e520427f64548109f191520427f63548109f18d520436f62548109fd85520427d6154810dd18552042be6414810af59052042de6314810b758c520436d52148109f98c520435e63148109798c520427d6314810d758c520425d63148109f984520437661148109f980520437a60148109fd97420427e65d08109f597420427c65d0810cf953420433d54d0810bd98742042f561d08109fd96420427e65908109f596420436e5290810db54a420427f65508109f995420427d65508109f195420433e5450810cf551420436e5250810db54942042f76150810bd18542042fb6050810be181420427f65108109f994420427d6510810b798c42042dd63108109fd97320427e65cc8109f597320427c65cc810d794f320435d53cc810bd98732042f561cc8109fd96320427e658c8109f596320427c658c810db94
  | 2 => 0x640c910af590324433f540c910cf150324435f530c910d714c324436f520c910db14832442f6610c910bd58432442fa600c910be580324427e65d0510cfd53414433c54d0510d7d4f414435c53d0510dbd4b414436c52d0510be98341442f960d05109f996414433f5490510cf152414435f5390510d714e414436f5290510db14a414427c6550510cfd51414433c5450510d7d4d414435c5350510dbd49414436c5250510bed8141442f860505109f994414433f5410510cf15041442de6310510b758c414435f5310510d714c414436f5210510db14841443b541105109f997314433f54cc510cf153314435f53cc510d714f314436f52cc510db14b31442fa60cc510be583314427e658c510cfd52314433c548c510d7d4e314435c538c510dbd4a314436c528c5109f195314433f544c510cf151314435f534c510d714d314436f524c510db14931442fb604c510be181314427e650c510af99031442bd640c510cfd50314433c540c510d7d4c314435c530c510dbd48314436c520c510f54c4314433f54c8510cf153214435f53c8510d714f214436f52c8510db14b21442fa60c8510be583214427e6588510cfd52214433c5488510d7d4e214435c5388510dbd4a214436c5288510cfd51214433c5448510d7d4d214435c5348510dbd49214436c5248510bed8121442f860485109f994214433f5408510cf150214435f5308510d714c214436f5208510f9484214427e65d0110cfd53404433c54d0110b798f40442dd63d0110d7d4f404435c53d0110dbd4b404436c52d0110bd98740442f561d01109f996404433f5490110cf152404435f5390110d714e404436f5290110db14a404427f65501109f595404427c6550110cfd51404433c5450110d7d4d404435c5350110dbd49404436c5250110bdd8540442f461501109f994404433f5410110cf150404435f5310110d714c404436f5210110db148404427e65cc110af99330442bd64cc110cfd53304433c54cc110d7d4f304435c53cc110dbd4b304436c52cc110bd98730442f561cc1109f996304433f548c110cf152304435f538c110d714e304436f528c110db14a304427f654c1109f595304427c654c110cfd51304433c544c110d7d4d304435c534c110dbd49304436c524c110bdd8530442f4614c1109f994304433f540c110cf150304435f530c110d714c304436f520c110db148304427e65c8110cfd53204433c54c8110d7d4f204435c53c8110dbd4b204436c52c8110bd98720442f561c8110cfd52204433c5488110d7d4e204435c5388110dbd4a204436c52881109f595204427c6548110b7d8d20442dc6348110d7d4d204435c5348110bdd8520442f46148110cfd53104433c54c4110d7d4f104435c53c4110dbd4b104436c52c4110eed5310443b854c4110f6d4f104
  | 3 => 0xd109f994434427d6510d109f194434433f5410d10cf150434435f5310d10d714c434439d4310d10bd98443442f56110d10cfd53524433c54d4910d7d4f524435c53d49109f993524427d64d49109f98f524427d63d4910dbd5352443af54d4910cbd53524436e54d4910db553524436c54d4910eb153524432c54d4910dbd4f52443cf53d4910d3d4f524436e53d4910db54f524436c53d4910f314f524434c53d4910dbd93524436e64d4910db593524436c64d4910dbd8f524436e63d4910db58f524436c63d4910dbd0f524436e43d4910db50f524436c43d4910dbd87524436d61d4910dbd83524436d60d4910af99252442bd6494910cfd52524433c5494910b798e52442dd6394910d7d4e524435c5394910dbd4a524427e6494910cf992524423e64949109f592524433d64949108f592524427e6394910d798e524425e63949109f58e524435d63949109758e52443756194910de58252442bf6454910af191524433f5454910cf15152442df6354910b718d524435f5354910d714d524427f6354910d7d8d524425f63549109f18d524435c63549109718d524437761549109fd81524437b60549109f994524433f5414910cf150524435f5314910d714c524436d52149109f990524427d64149109f98c524427d6314910db988524427c6114910bb994524436e65149109b994524436f5414910ebd50524432f5414910db950524436d5414910db15052443ac5414910cb150524436f5314910f3d4c524434f5314910db94c524436d5314910db14c52443cc5314910d314c524436f6414910db990524436d6414910db190524436f6314910db98c524436d6314910db18c524436f4314910db90c524436d4314910db10c524436f6114910dbd80524436d6014910db440524427e65d09109f597424427c65d0910cfd53424433c54d0910d7d4f424435c53d0910dbd4b424436c52d09109fd96424427e65909109f596424427c6590910cfd52424433c5490910d7d4e424435c5390910dbd4a424436c52909109fd95424427e65509109f195424433f5450910cf151424435f5350910d714d424436f5250910db149424427f65109109f994424427d65109109f194424433f5410910cf15042442de6310910b758c424435f5310910d714c424436f5210910db14842442f66110910bd58442442fa6010910be580424427f65cc9109f997324427d65cc9109f197324433f54cc910cf153324435f53cc910d714f324436f52cc910db14b324427f658c9109f996324427d658c9109f196324433f548c910cf152324435f538c910d714e324436f528c910db14a324427f654c9109f995324427d654c9109f195324433f544c910cf151324435f534c910d714d324436f524c910db149324427f650c9109f994324427d650c9109f19432442be
  | 4 => 0xf98f544433d63d5110cf18f544433f62d5110cf98b544433d62d5110cf18b544433f61d5110cf587544433f60d5110cf583544433f5495110b798e54442dd6395110bb98a54442ed62951109f992544423e64951109f98e544435e63951109798e544427d6395110d758e544425d63951109f98a544436e62951109b98a544427d6295110db58a544426d62951109f586544437561951109f58254443796095110b7d8d54442dc6355110bbd8954442ec6255110cfd91544427f6355110d7d8d544425f63551109f18d544435c63551109718d544427f6255110dbd89544426f62551109f189544436c62551109b189544427f6155110ddd85544427f6055110ded81544427e6515110cf550544433e64151109f98c544427d63151109f988544427d62151109f984544427c6115110af994544433e65151108f994544433f6315110cf98c544433d6315110cf18c544433f6215110cf988544433d6215110cf188544433f6115110cf584544433f6015110cf580544433d1015110cfd53534433c54d4d109f993534427d64d4d109f98b534427d62d4d10d7d53534439f54d4d10c7d53534435e54d4d10d7553534435c54d4d10e7153534431c54d4d10d7d93534435e64d4d10d7593534435c64d4d10d7d8b534435e62d4d10d758b534435c62d4d10d7d87534435d61d4d10d7d83534435d60d4d10af99253442bd6494d10cfd52534433c5494d10d7d4e53442ee6294d10bb58a534427e6494d10cf992534423e6494d109f592534433d6494d108f592534427e6394d109798e534427e6294d10db98a534426e6294d109f58a534436d6294d109b58a534427d6194d10dd586534427d6094d10de58253442bf6454d10af191534433f5454d10cf15153442ef6254d10bb189534427f6454d10cfd91534423f6454d109f191534433c6454d108f191534435f6354d109fd89534436f6254d109bd89534427c6254d10db189534426c6254d109fd8553443776154d109fd81534437b6054d109f994534433f5414d10cf150534435d5314d109f990534427d6414d10d798c534427e6214d109f588534427e6114d109f184534427e6014d109f18053442de6514d10d7994534425e6514d10d7d50534439f5414d10c7d50534435e5414d10d7550534435c5414d10e7150534431c5414d10d7d90534435e6414d10d7590534435c6414d10d7d88534435e6214d10d7588534435c6214d10d7d84534435d6114d10d7d80534435d6014d10d7440534427f65d0d109f997434427d65d0d109f197434433f54d0d10cf153434435f53d0d10d714f434427f6590d109f996434427d6590d109f196434433f5490d10cf152434435f5390d10d714e434427f6550d109f995434427d6550d109f195434433f5450d10cf151434435f5350d10d714d434427f6510
  | 5 => 0x548427e62952109f58a548433f64552109fd8d548427c63552109fd89548427c6255210cf550548433e64152109f98c548427d63152109f988548427d6215210dd584548437a60152109f993538427d64d4e109f98b538427d62d4e10dd587538437a60d4e10af99253842bd6494e10d7d4e538427e6494e10cf992538423e6494e109f592538433d6494e108f592538427e6294e109f58a538427f6454e109f191538435f6354e109fd89538427c6254e10d754c538427e6414e109f590538435e6314e109f988538427d6214e10dd584538437a6014e109fd97438427e65d0e109f597438427c65d0e10cfd53438433c54d0e109fd96438427e6590e109f596438427c6590e10d7d4e438435c5390e109fd95438427e6550e109f595438427c6550e10cfd51438433c5450e10d7d4d438435c5350e10bdd8543842f46150e109fd94438427e6510e109f594438427c6510e10e750c438427e63d4a109f58f528437a60d4a10dbd4a528427e6494a109f592528427e6394a109f58e528427f6454a109f191528427f6354a109f18d528436f6254a10db548528427f65d0a109f997428427d65d0a10bd98742842f561d0a109fd96428427e6590a109f596428427f6550a109f595428427c6550a10bdd8542842f46150a109fd94428427e6510a109f59442842de6310a10b758c42842fa6010a10be580428427f65cca109f997328427d65cca109f19732842f661cca10bd587328427f658ca109f996328427d658ca109fd95328427e654ca109f595328427c654ca10bdd8532842f4614ca109fd94328427e650ca109f59432842be640ca10af59032842fa600ca10be580328433e54d0610cf55341842fa60d0610be583418433f5490610cf152418433e5450610cf55141842fb6050610be181418433f5410610cf15041842de6310610b758c418435e53cc610d754f31842fa60cc610be583318435f538c610d714e318435e534c610d754d31842fb604c610be18131842be640c610af590318435f530c610d714c318436e52c8610db54b21842fa60c8610be58321843e652c8610dd54b21843e552c8610fc98321842f560c8610fc583218436f5288610db949218436d5248610bed8121842f86048610f948421842f56508610dd59421843e66208610ddd4821843e75208610d9d4821843755208610f914821842f56008610b798f40842dd63d0210cf952408433d5490210bd98640842f56190210cf950408433d5410210bd98440842f56110210af99330842bd64cc210d794e308435d538c210bd98630842f5618c210d794c308435d530c210bd98430842f5610c210bd98620842f56188210f908620842f565c4210dd59710842f662c4210bd18b10842f965c4210de597108427e63d51109f58f544427e62d51109f58b544433f63d5110c
  | 6 => 0x27c63553109fd8954c427c6255310cf55054c42de6315310b758c54c433e64153109f98c54c435e63153109798c54c427d6315310d758c54c425d63153109f98854c427d6215310dd98454c437960153109f99353c427d64d4f109f98b53c427d62d4f10dd98753c437960d4f10d7d4e53c427e6494f109f59253c427e6294f109f58a53c427f6454f109f19153c435f6354f109fd8953c427c6254f10af99053c42bd6414f10d754c53c427e6414f10cf99053c423e6414f109f59053c433d6414f108f59053c435e6314f109f98853c427d6214f10dd98453c43796014f109fd9743c427e65d0f109f59743c427c65d0f10cf95343c433d54d0f109fd9643c427e6590f109f59643c427c6590f10d794e43c435d5390f109fd9543c427e6550f109f59543c427c6550f10cf95143c433d5450f10d794d43c435d5350f10bed8143c42f86050f109fd9443c427e6510f109f59443c427c6510f10e750c43c42f66110f10bd58443c42be64d4b10af59352c42de63d4b10b758f52c436f5294b109f99252c427d6494b109f98e52c427d6394b109fd9152c427c6454b109fd8d52c427c6354b10db54852c427e6314b109f58c52c43766114b10de58052c427f65d0b109f99742c427d65d0b109fd9642c427e6590b109f59642c433e5490b10cf55242c427f6550b109f59542c427c6550b10bed8142c42f86050b109fd9442c427e6510b109f59442c433e5410b10cf55042c42de6310b10b758c42c42f66110b10bd58442c427f65ccb109f99732c427d65ccb109fd9632c427e658cb109f59632c427c658cb10d794e32c435d538cb109fd9532c427d654cb109f19532c42fb604cb10be18132c427f650cb109f99432c427d650cb109f19432c42be640cb10af59032c435e530cb10d754c32c42f6610cb10bd58432c433e5490710cf55241c42fa6090710be58241c433e5410710cf55041c42de6310710b758c41c43b54110710be98041c42f96010710d794e31c435d538c710be98231c42f9608c710af99031c42bd640c710d794c31c435d530c710f54c431c42fa600c710be58031c436e5288710db54a21c42fa6088710be58221c436e5208710db54821c43e52108710be98021c42f96008710cf95340c433d54d0310b798f40c42dd63d0310bd98740c42f561d0310cfd5240c433c5490310cf95140c433d5450310bdd8540c42f46150310cfd5040c433c5410310af99330c42bd64cc310d794f30c435d53cc310bd98730c42f561cc310d7d4e30c435c538c310d794d30c435d534c310bdd8530c42f4614c310d7d4c30c435c530c310bd98720c42f561c83109f98f548427d63d52109f98b548427d62d5210dd587548437a60d5210cfd5254842de6395210b758e548427e6395210d798e548425e63952109f58e548435d63952109758e
  | 7 => 0x28c830b7986320c2dd608c8309fd95320c2be640c830af590320c36e520c830db548320c2fa600c830be580320c2df640c830e7990320c2dd640c830e7590320c29d640c830b7988320c3ce620c830f3948320c35d520c830f3548320c34d520c830b7984320c3da600c830b7580320c3d9600c830ddd46510c27e64944309f592510c27e62944309f58a510c27f64544309f191510c35e4354430d750d510c27f62544309f189510c2be6414430af590510c2ee6214430bb588510c37551144309fd97410c27e65d04309f597410c33e54d0430cf553410c2de63d0430b758f410c39d43d04309fd96410c27e65904309f596410c3765190430dd546410c27f65504309f595410c27c6550430cf951410c33d5450430b7d8d410c2dc6350430e750d410c3765150430dd545410c2fb6050430be181410c27f65104309f994410c27d6510430b798c410c2dd6310430dd947310c37551cc430be983310c2f960cc4309f596310c2dd658c430d7596310c2df648c430b7592310c2de628c430b7986310c35d518c430b7582310c27f654c430af990310c2bd640c430dd944310c375510c430be980310c2f9600c430b7d90310c39e640c430b7590310c39d640c430a7590310c2de620c430b7984310c3d6610c430f5944310c35d510c430f5544310c355510c430f6980310c2dd600c430f6580310c27f65c84309f997210c27d65c8430b798f210c2dd63c8430db94b210c36d52c84309fd96210c27e65884309f596210c2de6388430b758e210c3765188430dd546210c27f65484309f595210c27c6548430b7d8d210c2dc6348430db949210c36d5248430dd945210c3755148430bed81210c2f860484309fd94210c27e65084309f594210c2df6308430b718c210c3e521084309f992500c27d6494030d790e500c35d4394030d78ca500c35c3294030d78c6500c35c31940309f597400c2de63d0030b758f400c27f65900309f596400c33e5490030cf552400c2de6390030b758e400c39d43900309fd95400c27e65100309f594400c27c6510030b798c400c2dd6310030e750c400c2be64cc030af593300c2df64cc030e7993300c2dd64cc030e7593300c29d64cc030b798b300c2de61cc030b758e300c35e538c030be58e300c37a538c030f694e300c3da438c030f650e300c3da328c030f60ca300c3da318c030f60c6300c27f654c030b7d95300c35f654c03097d95300c2df644c030b7591300c2dc624c030b7185300c2df604c030d7941300c3db404c030f6101300c2fb654c030ded95300c27b654c030bed8d300c3db634c030de94d300c3da534c030f6d0d300c3d8434c0309f98f54c427d63d53109f98b54c427d62d5310dd98754c437960d5310cfd5254c427e63953109f58e54c427e62953109f58a54c433f64553109fd8d54c4
  | 8 => 0x309f597414c27c65d0530ddd47414c37451d05309f996414c27d65905309f196414c33f5490530cf152414c27f65505309f995414c27c65505309f994414c27d65105309f194414c33f5410530cf150414c2de6310530b758c414c3775110530dd144414c27e65cc530ddd46314c374518c530be982314c2f9608c530ddd45314c374514c530bed81314c2f8604c5309f994314c2be640c530af590314c3d5310c5309f997214c27d65c85309f197214c37751c8530dd147214c27e65885309f596214c27c6588530dbd4a214c36c52885309fd95214c27e65485309f195214c27e65085309f594214c27c6508530b798c214c2dd6308530dbd48214c36c5208530ddd44214c3745108530f9484214c2fa6008530be580214c27e65d0130cfd53404c33c54d0130b798f404c2dd63d0130cf952404c27d65501309f195404c2df6350130b718d404c2be64cc130af593304c3ba64cc130ee593304c35f548c130d7552304c35c528c130d7146304c3db508c130d798f540c27e62d50309f58b540c27e61d50309f587540c37a60d50309f596540c33f5495030d798e540c27e62950309f58a540c27e61950309f586540c33f64550309fd8d540c27d63550309fd89540c27c62550309fd85540c27c6155030cf550540c2ee6215030bb588540c2f66115030bd584540c27e6315030d798c540c27e6115030dd984540c27661150309f584540c37561150309d584540c27e6015030de980540c33e6494c309f592530c33d6494c308f592530c27d65d0c30cfd53430c27f6590c309f596430c33e5490c30cf552430c2fa6090c30be582430c35d6590c3097596430c2dd6490c30d7952430c39e5490c30e7552430c35c5490c30b798a430c2de6190c30f6982430c2dd6090c30f6582430c2d96090c309fd95430c33f5450c30b7d95430c35f6550c30e7d91430c39f5450c30d7951430c35c5450c30e7151430c31c5450c30b7189430c2dc6150c30b7d81430c27f6510c309f594430c33e5410c30cf550430c2de6310c30e750c430c2fa6010c30be580430c36f52948309f992520c27d64948309f986520c27d61948309fd91520c27c6454830d790d520c35d43548309fd85520c27c6154830af990520c2bd6414830db548520c2f66114830bd584520c27f65d08309f997420c27d65d0830cf953420c33d54d0830b798f420c2dd63d0830e750f420c27f65908309f996420c27d6590830db94a420c36d52908309fd95420c27d65508309f195420c33e5450830cf551420c2df6350830b718d420c39d4350830db949420c36d5250830bed81420c2f860508309fd94420c27e65108309f594420c2de6310830b758c420c36e52cc830db54b320c2fa60cc830be583320c27d658c830b7596320c35d658c830b7d92320c2dd648c830b798a320c35d5
  | 9 => 0x590328c3ce620ca30d7548328c2de610ca30b7580328c37751946309f992518c27d64946309f98a518c27d62946309fd91518c27c6454630d790d518c35d43546309fd89518c27c6254630dd544518c27f65d06309f997418c27d65d0630b798f418c2dd63d0630e750f418c27f65906309f996418c27d65906309fd95418c27d65506309f195418c2df6350630b718d418c39d43506309fd94418c27e65106309f594418c2de6310630b758c418c376518c630dd546318c2fa608c630be582318c2df648c630b7592318c2de628c630f5946318c35d518c630f5546318c3da608c630b7582318c3d9608c630dd945318c375514c630bed81318c2f8604c630af990318c2bd640c630b7594318c35d650c630b7d90318c39e640c630b7590318c39d640c630a7590318c2de620c630f5984318c35d510c630b7580318c27f65c86309f997218c27d65c8630b798f218c2dd63c86309fd96218c27e65886309f596218c2de6388630b758e218c27f65486309f595218c27c6548630b7d8d218c2dc63486309fd94218c27e65086309f594218c2df6308630b718c218c3e52108630be980218c2f96008630b798f408c2dd63d0230b798e408c2dd6390230e750e408c2be64cc230af593308c2dd65cc230d7597308c39e64cc230b7593308c39d64cc230a7593308c2de62cc230b7987308c2f965cc230de597308c3ba64cc230ee593308c27e62d51309f58b544c27e61d51309f587544c33f5495130d758e544c27e62951309f58a544c27e61951309f586544c3796095130bbd89544c2ec6255130bdd85544c2f46155130d7d8d544c27f6155130ddd85544c27761551309f185544c37461551309d185544c27f6055130ded81544c27e6515130cf550544c33e64151309f18c544c27e62151309f588544c27e61151309f584544c33f54d0d30cf153434c2fa60d0d30be583434c27e6590d30cfd51434c33c5450d30bed81434c2f86050d309f994434c39d4310d309f993524c27d64d49309f987524c27d61d4930dbd4a524c2bf6454930af191524c2f76154930bd185524c36d52149309f990524c27d64149309f984524c27d61149309f997424c27d65d09309f197424c36f52d0930db14b424c27e65909309f596424c27c6590930cfd52424c33c54909309fd95424c27e65509309f195424c27e65109309f594424c27c6510930cfd50424c33c5410930b798c424c2dd6310930dbd48424c36c52109309f997324c36f528c930db14a324c2fa608c930be582324c36f524c930db149324c2fb604c930be181324c27e650c930af990324c2bd640c930f34c8324c27e64d45309f593514c27e62d45309f58b514c3775194530afd91514c2bc6454530bbd89514c2ec6254530dd544514c27e64145309f590514c27e62145309f588514c27e65d05
  | 10 => 0x2cc2fa60ccb30be58332cc33e548cb30cf55232cc33e544cb30cf55132cc2be640cb30af59032cc33e540cb30cf55032cc36e520cb30db54832cc3cd320cb30be98032cc2f9600cb30af99351cc2bd64d4730cf95351cc33d54d4730bb98b51cc2ed62d4730cf95251cc33d5494730ddd4651cc27e64947309f59251cc27e62947309f58a51cc33e5454730cf55151cc27f64547309f19151cc27f62547309f18951cc2be6414730af59051cc33e5414730cf55051cc37551147309fd9741cc27e65d07309f59741cc33e54d0730cf55341cc27f65907309f99641cc27d6590730cf95241cc33d54907309fd9541cc27d65507309f19541cc33e5450730cf55141cc2fb6050730be18141cc27f65107309f99441cc27d6510730cf95041cc33d5410730b798c41cc2dd6310730cf95331cc33d54cc730dd94731cc37551cc730be98331cc2f960cc730cf95231cc33d548c730cf95131cc33d544c730af99031cc2bd640c730cf95031cc33d540c730dd94431cc375510c730f54c431cc2fa600c730be58031cc27f65c87309f99721cc27d65c8730cf95321cc33d54c8730dd94721cc37551c87309fd9621cc27e65887309f59621cc33e5488730cf55221cc36e5288730db54a21cc27f65487309f59521cc27c6548730cf95121cc33d5448730bed8121cc2f860487309fd9421cc27e65087309f59421cc33e5408730cf55021cc2de6308730b758c21cc36e5208730db54821cc3765108730dd54421cc3e52108730b798f40cc2dd63d03309f987548c27d61d5230de983548c33f5495230d758e548c27e62952309f58a548c27e61952309f586548c33f64552309fd89548c27c62552309fd85548c27c6155230cf550548c33e54d0e30cf553438c2fa60d0e30be583438c2dd6590e30d7596438c35e5490e30b798a438c2de6190e30b7582438c33e5450e30cf551438c2fb6050e30be181438c35f6550e30e7d91438c35e5450e30e7951438c31e5450e30e7551438c2dc6250e30b7185438c2df6050e30f6d81438c3d86050e30e750c438c36f5294a309f992528c27d6494a309f986528c27d6194a309fd91528c27c6454a30d790d528c35d4354a309fd85528c27c6154a30db548528c27f65d0a309f997428c27d65d0a30b798f428c2dd63d0a30e750f428c27f6590a309f996428c27d6590a309fd95428c27d6550a309f195428c2df6350a30b718d428c39d4350a309fd94428c27e6510a309f594428c2de6310a30b758c428c36e528ca30db54a328c2fa608ca30be582328c2df648ca30b7592328c3ce528ca30d754a328c3cd528ca30b7986328c3da608ca30b7582328c3d9608ca30db949328c36d524ca30bed81328c2f8604ca30af990328c2bd640ca30b7594328c35d650ca30b7d90328c39e640ca30b7590328c39d640ca30a7
  | 11 => 0x7c6590c21d794e430875d5390c219fd95430867e6550c219f595430867c6550c21d794d430875d5350c21bdd8543086f46150c219fd94430867e6510c219f594430867c6510c21e750c43086f66110c21bd584430867e64944219f592510867e63944219f58e510867d65d04219fd96410867d6590421cf952410873d5490421bb98a41086ed62904219fd95410867f65104219f594410873e5410421cf55041086de6310421b758c41086ee6210421bb58841087b541104219f597310867f658c4219f596310875e538c421d754e31086ee628c421bb58a310867f654c4219fd94310867e650c4219f594310867c650c421af99031086bd640c421d794c310875d530c421bb98831086ed620c421f54c431086f56288421b958a21087765288421f994a21086f660884219fd9521086f76548421ddd9521086776548421bdd8921087765248421f994921087e74248421f990921087e54248421f910921087e73248421f98c921087e53248421f90c921086f46048421f9d9521086e76548421d9d9521087e76348421f998d21087e56348421f918d21087e75348421f994d21087e55348421f914d21087e64348421f950d21087e44348421f9d8121087e66048421f958121087e46048421b918121087e521d4021f9486500877b50940219f98e500867d6394021b7d8d50086dc6354021f9485500867f6354021d7d8d500865f63540219f18d500875c63540219718d50086de6314021b758c50087e52114021de540500873f54953309f98a54cc27d62953309f98654cc27d6195330cf18e54cc33f6295330cf98a54cc33d6295330cf18a54cc33f6195330cf98654cc33d6195330cf18654cc33f6095330cf58254cc27f62553309f18954cc27f61553309f18554cc33f6555330cf98d54cc33f6255330cf98954cc33d6255330cf18954cc33f6155330cf98554cc33d6155330cf18554cc33f6055330cf58154cc33d5415330d798c54cc27e61153309f58454cc3796015330cf55343cc33e5490f30cf55243cc2fa6090f30be58243cc33e5450f30cf95043cc33d5410f30e750c43cc2fa6010f30be58043cc2be64d4b30af59352cc33e54d4b30cf55352cc2f661d4b30bd58752cc33e5494b30cf55252cc36f5294b309f99252cc27d6494b309f98652cc27d6194b30cf95152cc33d5454b309fd9152cc27c6454b309fd8552cc27c6154b30af99052cc2bd6414b30cf95052cc33d5414b30db54852cc27f65d0b309f99742cc27d65d0b30cf95342cc33d54d0b309fd9642cc27e6590b309f59642cc33e5490b30cf55242cc27f6550b309f59542cc27c6550b30cf95142cc33d5450b30bed8142cc2f86050b309fd9442cc27e6510b309f59442cc33e5410b30cf55042cc2de6310b30b758c42cc33e54ccb30cf55332cc36e52ccb30db54b3
  | 12 => 0x10e21bb98843886ed6210e21cf953428873d54d0a21bd98742886f561d0a21cf951428873d5450a21bdd8542886f46150a21b798c42886dd6310a21eb508428875e53cca21d754f32886f661cca21bd587328875e534ca21d754d32886f7614ca21bd18532886be640ca21af59032887cd320ca21cf952418873d5490621bb98a41886ed6290621cf950418873d5410621b798c41886dd6310621bb98841886ed6210621d794e318875d538c621bb98a31886ed628c621af99031886bd640c621d794c318875d530c621bb98831886ed620c621bd597218877565c8621af99350886bd64d4221b798f50886dd63d4221ded42508867e64942219f592508867e63942219f58e508877721942219fd91508867c64542219fd8d508867c6354221de540508867e64d4d219f593534867e60d4d219f583534875f5394d219f992534867d6494d219f98e534867d6294d21db58a534867d6194d21dd586534867e6094d219f58253486bf6454d21af19153486fb6054d21be181534867f6454d21cfd91534863f6454d219f191534873c6454d218f191534875f6354d219fd89534876f6254d219fd8553487776154d219fd81534877b6054d219ed81534867c6054d21de18153486786054d219f99453486be6414d21af590534875d5314d219f990534873e6414d218f990534867d6414d21cf590534863d6414d21d798c534867e6014d219f580534867f6590d219f996434867d6590d219f196434873f5490d21cf152434875e5390d21d754e434867f6550d219f995434867d6550d219f195434875e5350d21d754d434867f6510d219f994434867d6510d219f194434875f5310d21d714c434879d4310d219f997414873f54d0521cf15341486ee62d0521bb58b414867e65905219f195414873f5450521cf15141486ef6250521bb189414867e6510521b798c41486dd63105219f997314875f53cc521d714f31486ee62cc521bb58b314867e658c5219fd95314867d654c5219f195314875f534c521d714d31486ef624c521bb189314867e650c521af99031486bd640c521f9d46214867e63d41219f58f504877b5094121b7d8d50486dc6354121de540504867e63141219f58c504876e21141219f993530867d64d4c219f98b530876e62d4c219f987530877661d4c219f983530867d60d4c219f596530875f5394c219f992530867d6494c219f982530867d6094c219fd91530867c6454c21d7d8d530867f6054c219f18153086be6414c21af590530875d5314c21be98053086f96014c219f990530873e6414c218f990530867d6414c21cf590530863d6414c219f98c530875e6314c219f988530876e6214c219f98453087766114c219f980530877a6014c219e980530867d6014c21de58053086796014c219fd96430867e6590c219f59643086
  | 13 => 0x1cf952420c73d54908319fd95420c67d65508319f195420c73e5450831cf551420c6df6350831b718d420c6f76150831bd185420c67e65108319f594420c6de6310831b758c420c73e54cc831cf553320c76e52cc831db54b320c6f661cc831bd587320c67d658c831cf952320c73d548c8319fd95320c73e544c831cf551320c6be640c831af590320c73e540c831cf550320c76e520c831db548320c7cd320c831bd984320c6f5610c8319f992510c67d64944319f597410c73e54d0431cf553410c67f65904319f596410c73e5490431cf552410c6de6390431b758e410c67f6550431cf951410c73d54504319fd94410c67e65104319f594410c67c6510431cf950410c73d5410431b798c410c6dd6310431ed504410c73e54cc431cf553310c75f54cc431e7953310c75d54cc431e7553310c71d54cc431b7983310c73e548c431cf552310c6dd638c431d794e310c7b6548c431ed552310c6f5638c431dd94e310c7d6538c4319fd95310c73e544c431cf551310c6df654c431d7d95310c65f654c431d7d51310c79e544c431d7551310c79d544c431c7551310c6df614c431d7945310c7d7414c431f5105310c6dc604c431bdd95310c777654c4319dd95310c7b6544c431ed551310c6f7634c431f5d8d310c776534c431f594d310c7d7434c431f510d310c7d6324c431f50c9310c6be64d4031af593500c73e54d4031cf553500c73e5494031cf552500c77b50940319f992500c67d64940319f98a500c67d6294031cf951500c73d54540319fd91500c67c64540319fd89500c67c6254031af990500c6bd6414031cf950500c73d5414031bb988500c6ed6214031de540500c67e63d52219f58f548876d62d5221dd987548867e60d52219f583548873f54952219f98e548867d63952219f982548867d6095221cfd91548867f63552219f18d548867f60552219f181548873d5415221b798c54886dd6315221cf990548867e6315221d798c548865e63152219f58c548875d63152219758c548876d6215221dd984548867e60152219f580548867e64d4e219f593538876d62d4e21dd987538867e60d4e219f583538875f5394e219f992538867d6494e219f982538867d6094e219fd91538867c6454e21d7d8d538867f6054e219f18153886be6414e21af590538875d5314e219f990538873e6414e218f990538867d6414e21cf590538863d6414e21d798c538876d6214e21dd984538867e6014e219f580538867f65d0e219f997438867d65d0e219f197438873e54d0e21cf553438867f6590e219f996438867d6590e219f196438875e5390e21d754e438867f6550e219f995438867d6550e219f195438873e5450e21cf551438875e5350e21d754d43886ef6250e21bb189438867f6510e219f994438867d6510e219f194438879d43
  | 14 => 0x95434c65c6550d31e7d91434c79f5450d31d7951434c75c5450d31e7151434c71c5450d31f5d85434c6dc6150d31f5185434c6d46150d319f994434c6de6310d31e750c434c67e64d49319f593524c75e43d4931d750f524c67e60d49319f583524c76f5294931afd91524c6bc6454931bed81524c6f86054931db548524c67e64149319f590524c67e60149319f580524c67e65d09319f597424c67c65d0931b798f424c6dd63d0931e750f424c76f52d0931db14b424c6f661d0931bd587424c67e65909319f596424c67c6590931cfd52424c73c54909319f995424c67c6550931e750d424c67e65cc931dbd4a324c76c528c931bd986324c6f5618c931dbd49324c76c524c931bdd85324c6f4614c9319f994324c6be640c931af590324c67e65d0531cfd53414c73c54d0531b798f414c6dd63d0531e750f414c67e65905319fd95414c67d65505319f195414c73f5450531cf151414c6df6350531b718d414c79d43505319f994414c6de6310531b758c414c7d643cc531f550f314c6df648c531b7592314c7d7518c5319f993504c67d64d41319f98b504c67d62d4131ded42504c6bf6454131af191504c6ef6254131bb189504c77950141319f990504c67d6414131d790c504c75d43141319f988504c67d6214131d78c4504c67e63d5031d798f540c67e62d50319f58b540c67e61d5031dd987540c67e60d50319f583540c67d6595031cfd52540c67e62950319f58a540c67e60950319f582540c63d6595031cf98e540c73c6395031cfd8a540c73e6295031cf58a540c73c6295031cf986540c73c6195031cfd82540c73e6095031cf582540c73c6095031cfd91540c67f62550319f189540c67f60550319f181540c73f6555031cf98d540c73c6355031cfd89540c73e6255031cf589540c73c6255031cf985540c73c6155031cf0c5540c73f6055031cf981540c73d6055031cf181540c6be6415031cf550540c67e6415031cf990540c63e64150319f98c540c75e63150319798c540c67e62150319f588540c67e6115031dd984540c67e60150319f580540c67e6494c319f592530c67d65d0c31cf953430c73d54d0c319fd96430c67d6590c31cf952430c73d5490c31d794e430c6f66190c31bd586430c67f6550c31cf951430c73d5450c31d794d430c67f6510c319f594430c73e5410c31cf550430c79d4310c31bd984430c6f56110c31af993520c6bd64d4831cf953520c73d54d4831cf952520c73d5494831dbd4a520c67e64948319f592520c67e60948319f582520c73e5454831cf551520c67f64548319f191520c67f60548319f181520c6be6414831af590520c73e5414831cf550520c76d5214831be980520c6f960148319fd97420c67e65d08319f597420c73e54d0831cf553420c67f65908319f996420c67d659083
  | 15 => 0xcc6f56110f31dbd4a52cc67e6494b319f59252cc67e6094b319f58252cc67f6454b319f19152cc75e4354b31d750d52cc67f6054b319f18152cc6be6414b31af59052cc76d5214b319f99742cc67d65d0b31b798f42cc6dd63d0b31e750f42cc76e52ccb31db54b32cc6f661ccb31bd58732cc6be640cb31af59032cc76e520cb31db54832cc6f6610cb31bd58432cc73e54d0731cf55341cc6de63d0731b758f41cc79d43d0731cf95141cc73d5450731b7d8d41cc6dc6350731e750d41cc6de6310731b758c41cc7b54110731af99350cc6bd64d4331bb98b50cc6ed62d4331ded4250cc67e64943319f59250cc75e4394331d750e50cc67e62943319f58a50cc67f64543319f19150cc67f62543319f18950cc7795014331d758f548c67e62d52319f58b548c77661d52319f983548c67d60d5231cfd52548c67e62952319f58a548c67e60952319f582548c73f64552319fd89548c67c62552319fd81548c67c6055231cf550548c73e6415231d758c548c67e62152319f588548c77661152319f980548c67d6015231cf953438c73d54d0e31bd987438c6f561d0e31cf951438c73d5450e31bdd85438c6f46150e31e750c438c76f5294a319f992528c67d6494a319f982528c67d6094a319fd91528c67c6454a319fd81528c67c6054a31db548528c67f65d0a319f997428c67d65d0a31bd987428c6f561d0a319f996428c67d6590a31db94a328c76d528ca31bd986328c6f5618ca31db949328c76d524ca31bdd85328c6f4614ca31af990328c6bd640ca31f34c8328c73f54d0631cf153418c73e5490631cf552418c6de6390631b758e418c73f5450631cf151418c73e5410631cf550418c6de6310631b758c418c6dd65cc631d7597318c75f54cc631d7553318c6de60cc631bd597318c77565cc631ded42508c67e64942319f592508c67e62942319f58a508c6bf6454231af191508c67f6454231cfd91508c63f64542319f191508c73c64542318f191508c67f62542319f189508c77950142319f98b544c67d62d51319f983544c67d60d5131cfd52544c67e64951319f58e544c75d63951319f98a544c67d62951319f586544c77561951319f982544c67d6095131bbd89544c6ec6255131bed81544c6f86055131cfd91544c67f6355131d7d8d544c67f6255131dbd89544c66f62551319f189544c76c62551319b189544c67f6155131ddd85544c67f6055131ded81544c67b60551319f181544c77860551319e181544c67e6515131cf550544c73e6415131d758c544c67e62151319f588544c67e60151319f580544c67e65d0d31cfd53434c73c54d0d31bd987434c6f561d0d319f996434c6de6590d31d7996434c6dd6490d31d7952434c75c5490d31b7986434c67c6550d31cfd51434c73c5450d31bdd85434c6f46150d31d71
  | 16 => 0xc6494c41d7d8a531075e6294c41d758a531075c6294c41d7986531075c6194c41d7d82531075e6094c41d7582531075c6094c419fd89531067c6254c419fd81531067c6054c41d7d95531075e6454c41d7d89531075e6254c41d7589531075c6254c41d7985531075c6154c41d7105531075f6054c41d7981531075d6054c41d718153106de6314c41d754c531073e54d0c41d794f431075d53d0c41bd98743106f561d0c419f596431075d5390c419fd95431073e5450c41d794d431075e5310c41d754c431079d4310c41bd98443106f56110c41b798f52106dd63d4841d794f521075d53d4841d794e521075d5394841dbd4a521067e63948419f58e521067e60948419f582521075e5354841d754d521067f63548419f18d521067f60548419f18152106de6314841b758c521075e5314841d754c521076d5214841be98052106f960148419fd97321067e65cc8419f597321075e53cc841d754f321067f658c8419f996321067d658c841d794e321075d538c8419fd95321067d654c8419f19532106bf644c841af191321075e534c841d754d32106f7614c841bd185321067e650c8419f594321075e530c841d754c321075e53d0441d754f411079e53d0441cf54f411079d53d0441c754f41106be60d0441af592411073e5490441d794e411075d5390441bd59241107765490441ed95241107d65390441f554e411067f6550441d794d411075d5350441afd95411073f65504418fd95411079e5350441cf54d411079d5350441c754d41106bf6150441cf94541106bc6050441bdd95411077765504419dd9541106f76450441edd9141107765450441ed95141107d65350441f554d41107b64350441ed10d41106de63d4041b758f501075e53d4041d754f501075e5394041d754e501077b50940419f98e501067d63940419f98a501067d6294041d794d501075d53540419fd8d501067c63540419fd89501067c6254041b798c50106dd6314041d794c501075d5314041bb98850106ed6214041de540501075e63d53319f98b54cc67d62d5331dd58754cc67e60d53319f58354cc73f5495331d798e54cc67e62953319f58a54cc67e60953319f58254cc73f64553319fd8954cc67c62553319fd8154cc67c6055331cf55054cc6ee6215331bb58854cc73e6415331d798c54cc67e6215331db98854cc66e62153319f58854cc76d62153319b58854cc77561153319f98054cc67d6015331cfd5343cc73c54d0f31cf95243cc73d5490f31bd98643cc6f56190f31d759643cc75e5490f31e795243cc79d5490f31d715243cc6de6190f31f598643cc7d56190f31cfd5143cc73c5450f31b7d9543cc75f6550f31e7d9143cc79f5450f31d795143cc75c5450f31e715143cc71c5450f31b718543cc73e5410f31cf55043cc79d4310f31bd98443
  | 17 => 0x4f41d794f43d075d53d0f41bd98743d06f561d0f41cf94f43d079e53d0f41e754f43d06be61d0f41ed98743d07b561d0f41afd9543d073f6550f41e7d8d43d079f5350f41cf94d43d079c5350f41af18543d075e5310f41d754c43d079d4310f41bd98443d06f56110f41dbd4a52d067e6394b419f58e52d067e6094b419f58252d067f6354b419f18d52d073f4354b41cf50d52d067f6054b419f18152d06de6314b41b758c52d076d5214b419f99732d067d65ccb41d794f32d075d53ccb41e750f32d06de63d4341b758f50d06ee62d4341bb58b50d077b50943419f98e50d067d6394341cfd0e50d073d43943419f98a50d067d62943419fd8d50d067c63543419fd8950d067c6254341de54050d075f5394e419f98a539067d6294e419f982539067d6094e419fd89539067c6254e419fd81539067c6054e41d754c539075e5390e41d754e43906f66190e41bd586439075e5350e41d754d43906f76150e41bd185439079d4310e41dbd4a529067e6394a419f58e529067e6094a419f582529067f6354a419f18d529067f6054a419f181529076d5214a419fd97329067e65cca419f59732906f661cca41bd587329067e658ca419f59632906bd65d0641cf597419073d53d0641af98341906f565d0641dd597419077b50942419f98e509067d63942419f98a509067d6294241b7d8d50906dc63542419fd8d509075f635424197d8d509067c6354241d718d509065c63542419fd89509067c6254241de540509067e62d4d419f58b535067e60d4d419f583535075f5394d41bbd8953506ec6254d41bed8153506f86054d41d754c535067e6214d419f588535067e6014d419f580535067e65d0d41af997435073e65d0d41cf14f43506be61d0d41af592435075f5390d41d714e43506f66190d41bd586435075f5350d41d714d43506f76150d41bd185435079f6350d41e7d4d435073c5350d41e714d435071c5350d41edd8543506bc6150d41ed18543506b46150d419f99443506be6410d41e750c435067e63d49419f58f525073f43d4941cf50f525067e60d49419f583525076f5294941b7d8d52506dc6354941bed8152506f86054941db548525067e63149419f58c525067e60149419f580525067e65cc9419f597325067c65cc941af99332506bd64cc941e750f325076f52cc941db14b32506f661cc941bd587325067e658c9419f596325067c658c941d7d4e325075c538c9419f995325067c654c941e750d32507b743d0541ed50f41506bd6390541edd46415067e63d41419f58f505067e62d41419f58b505077b5094141b7d8d50506dc6354141bbd8950506ec6254141de540505067e63141419f58c505073f4314141cf50c505067e62141419f588505073e4114141d7d4e531067e6294c419f58a531067e6094c419f582531075
  | 18 => 0x35040000450030c00400000420001000000021400021400132010001880420c414124d04a04000500018004300100500100500418010010a0831000820830070c00860000020800c204d0410c428008100304000204010008020100714700408100100200704020838c1813051010060000c000b0030810400800031c400e6000c31810112000c90441030010071410060010001800c00460400041440040001920c11c00850800010000440070c010d1800010c104c0812820040c20000420000000811030401550430020010800002030012482872413000000000c00010c70000400040010010870080400830400810000412000c400000504f0020822010000820800000800851400410001800010c20500450040c00842c100008204000200210d08004100b0460410000040410401420890860040040410820410011010411470c004300d1430820000020cb00104b10200000010500000204200018008100100300000200004004048a0800820430801000000871470000000400811c004100004318120004104500000000104000106dd65d0e43d75974390f6f5294a439f9865290e7d6194a439f9825290e7d6094a43cfd0d5290e7f6154a439f1855290e7f6054a439f1815290f6d5214a43ddd465190e7e62946439f58a5190e7e60946439f5825190f3f43546439fd895190e7c62546439fd815190e7c6054643dd5445190f7b5094243cfd0e5090e7e62942439f58a5090e7e61942439f5865090e7f62542439f1895090e7f61542439f1855090f795014243e7d4e4350ebd6290d43af5864350ebe6090d439f98b5150e7d62d45439f9835150e7d60d4543ddd465150eef6254543bb1895150efb6054543be1815150f7551145439f9885150e7d62145439f9805150e7d60145439f9875050e7d61d4143ded425050ef76154143bd1855050f7950141439f9845050e7d6114143b75924310e9d6490c43d79524310f9e5490c439fd954310edf6550c43d7d954310e5f6550c43b7d914310f5e5450c43e79514310f9f6550c43a7d954310f1f6550c43e7d854310f9e6150c43e75854310f9c6150c43e7d814310f9e6050c43e75814310f9c6050c43e750f5110eee62d4443bb58b5110f9d4394443ddd465110e7e62944439f58a5110e7e60944439f5825110f9d4354443cfd0d5110f5e4354443cf50d5110f5d4354443c750d5110e7f62544439f1895110e7f60544439f1815110f9d4314443dd5445110f9d43d4043e750e5010f7b5094043d790e5010f5d4394043c750e5010e7e61940439f5865010f9d43540439fd855010e7c6154043e750c5010ef66114043bd5845010f795014043d7d4e53d067e6294f419f58a53d067e6094f419f58253d067f6254f419f18953d067f6054f419f18153d075d5314f41bb98853d06ed621
  | 19 => 0x50412411011c40012050c02c10401400000d00080490801410450450000d100028c0010092000040880800820006c30c30820800c42410451490c30011001440042c000218100200208144c1401070001450420800440420000400000811c31030020001c414000000200e0030020000c01c004004010f0c31400400800400c000300000104050408021c0c70420c00010880cb0001c220210e5070811000461050140272c51060421cc0471453830014001810c00411002c50420810023031000040010000010411c000228100500000d08400340310b0440c12c00012800433810c358610000000d14200c0400c144100700d0000410023800001820c70410850802800910000420000800410070411000800000461c10450020410c000000c3401c00032c00420001010451000000160020000c200f0000020030402071110c00000c310204104704000000108204a18701a0400154000001800802480000c21c200100100100600704004b0c01c01800470090400c12400070c208d0000080000410000880003091441871d008008f0410c10810820440003010452060400060403400080070060451c000904214000004704050400610000110018004024408728014000104004100000014f0c808e1432c30020020c60413831461c10020c90400410420810004c014214400908000220009120200000004544104200600204000d00a0030c20401c40c348024034f00500608314008c2c10820c308a0000c950200100004108004108d3860050060800091ca0400010450c01000010c20410010400430833c95430000040410000000c200024000008200019108a04508108204814104308018058d0c20810001400003832c71810000810c91812040840422c40810010000420000030000010002040410040400011800460063c51400c000000034500a1021020c004600104000b2040c200c1091070c10800821421000010000010000000010020020040440870010430000440050870c400a0000005400dd0431001481421800010c00410913c20c30c00011024c00420800011800800420000801c100340008000004010710200608000300020008e1800000c01d10401000020000400070020000800800010c124000c01528008004008100e2010420005c40422403030000800800410450000010002020040000850020410000810800000410811000110010010000010060003c200000001110000904114308304501100a20200620500000004000204004804008000a0030001080c10400c00020004c10021430c13070420160480c01c02402410c00000830011000000811c00400060800410050420010460c11010051c300200000008008200b0000410421022000450070061821401820c600100300000000404908a1801002060430
  | 20 => 0x28c44b28e102673cbeda4b200035e41ddcbe04baf118f2e1f0003d74fd09690002892000a7780000002cfe300560000000ab4000000038f00000027620000007c76c6800000000032ae0001f26a635aec5c0fddb9ea431aeb3801ac3210ef0001a52d1a122941ea8400153731780003bcbffc2bb97262afd5b0648bbdca835d98873512449fcb414ebb7092ef29ec7a27fd78876ae1b6be00083957677ff0359ee236a1ca0004084fa025a000a429ed5dce90add13653e6ba4bea118b27be000ef600000016711d60000d52000000414617329b0002a1d719cf70006cd8001448f2092f0001e56000523400000001500000013ce5c880620c553f00000021640001d5d85c000000000000000000000026a00017440003b98001c800003330e841d300019505f23daf448000bb7b08e6267e4ec71bb0007a5373083713e154545b1f1cc7abfd69a2a27d1de64a3b93bb4b94e70258aec3e8f3e1b14ec3fb00032c18220000001695ce20b1bb2ae972730000000000967da8cce000000000000000000000e90000001c221d548123f0000ae26b8e8d98ef00000000000000007c644a0000ea218b786e000b14dfd160c896b45a9b7a996b5e9a820d0aafe900000000015c30000d213560000570002c58bb10006a70f0021921420c000420500000000004000214800104420080714008d0000000248485040c00c008600234400104214018a2c000418200a28718308d0090001d00031900803c00020045000090060030403447071841020013830c005704200300008130d0420450400811850011400c00421120021400c010120a00000318051d20020010b0c340008004428730304008c14408c08f0000020421401800075000811000023850470860021820023c01cf05100a00d0903820010870823400c50981810830000452810430400c33450010d314004040710504104000200c0000060c028028200308100b0020440895c00040400833410060820000411c10812c01842420493470800401090010072030820060110411c20002120421004860000c000400f1870060802800021061062443c20031411410000010031048070830400cd2c101a0030c00c021334124b1120020060430c708d04b3840811000c100200128014510310200e2010041005800c030208400104b0830410801401401000000400091083ce0c50000810800000030010020493c70404c11c300b0010080402c01800000c90010010407410010001010041c420a0040003c200b0850800560c30820ca0030c310014308404200404008b7cc28734200814c20000000104018800a01f0840011800c034000b0851c00000040c11880400421c100200004a10104014b2409411420c60032410440048470400020440444491c13800802891050a204728120318
  | 21 => 0x3cec000bc6e338000000f1caa842f80a51ffe146b6f4fcb89000463f4c2cdeab9f4675c8263ef0000129356390800000000479e18000000fb600014ec00000029b62572be0eb0000003dbb4fb00000000003b178780010ec00029eb0f012a0a60000000000a3091df338001f4d221437f52baa4f7c800005e00086875340000001708330000000000797db80fa70004e300017a968c774567fef30000002bae0573835f68d4367ff5ca1b8000bab000086da350370000000c480000000000000fbb00078201300000004e98000e11ef77a9b4e7ad3e8e0003c06000262ed24142c782573dcce7b9171ea800000000000000031738d10000000000000000000000041ad6ce122f7b27fc608000001750eb02d240000000007c85f48000c157084001c08c4f0001ca71de00000019a0dc40004b140000000007a80cd40000000001b8bcaa19b21eeda9bc9f0ee75800153d000000132a34600026262c3280000000000040f6fb00009420000007d2a618351afb654edb7e109cc5a4d244000000000000057ca32ba30000b620d38001517481043800048e9ff083220654a5c0000576000182100005c1834f520000000ea79ef14c4884001ad044a8002af8000000000191b54482e77309c8778e51e69484743a0000001eb800000000008868bc0002324013d080000002ea400000019fd67b7e6c7037b4eca000c198463466000afe75157abe013cb000131592699c87c9b31d6af34494618a000115800000000019200009400000006559a95686000079378c00000000000017d800000000000ad000000000000073916acbd400000012b6ff3d0c00000012b20000000980871b699d9b87551f08ed4152c13ec1b8000281d3cce83965afd923e00000021e1a140006390000000bef34700014540003f113cabca4df86f7ab6ee4ba9ccd95882d5ebef11a8fc87c0003f6006e3207c0162b99c0000000000001cbe0006a88003247a4e000000000135fc270000000000944343e828bfab286978000000cad000354a00000000000011950f98001b73adf0007323c4d76b00055de5718580002ebdf5823965a30540000007bd40b82f400000000000000afea1e1a5d0ae03aafb3d0000000ed91b3c000000e7ec7f40000000000002066000d620000000000fa480000008d4f6b8001e72000000601cf7d67b00000021a200047d000000000050e80000016c6000000000015a000219f8771910000000000000a21dab17ef2a00002054000000d4d80000015d42990000047e97000000000000082f12b078e00000000010eaf7f24d00000000000006facbd67835eeee327c0b1f0000000001de9d31000000000000063f8c726bb1cd572800000000000000009c7c4500000000000000002c85a0f00058e8001ecc4a4000000000000058539600007950d0c00
  | 22 => 0xcf9c81d7d41f84f1febc6f8a0000000e05b4a8000000e4b80004d879a550f8a91711d90ded4640000004b60003b9b9e21b0e8a6a4a0005e0502c078000e9b000000190fd1600020d40005365df129b9b30d58000000000000177ae091edcc27aadf3eadc0003c6f44d408113000270b1ba000000000128e0001a74768000bd7b984000a1035bb5a0000000f9b8002abb8de4750b7b5195280000e881d20000007bfc001a58b6c80000000000000003acfa2b0000001c71096f1c000000000000045734a00000000000001e70ad4c7ec59dca748f20ab1ab673a5feafce0f8caab000019ec0000004d4926e02e0000003bfa00099edd68c270cf389e37c000000b5b450717f8779aa63cccb398cb509e60bde3be00000000000000006d1b5e89bb046e8e8698d8f0000001fac7750001208000e348f00000000000c3500000002f60002cdcdb600000036581740000004986e4e1c7000143800046c22e88896a400040d800000000054609f800028e9814e0c000ed4a605694001362b2880000000008b6268ec1c00000000000000007ee7608e2400005385340009270000002bc460a6230405a1be22380000241c1bee8180000000000d4800383326e000000001664d22f08802a6000000053b70411df83a6e3064885c5c00031117d72e78709a4bad50005356edd0219fa144725e06d2812675228228f8377f8b737fa824d0701c8ec9532bb03ba80000bd8001896d15f006b1c0014bd7e700000000000000000000000cb180000000000000000000000b8680037222e6c7e80000000000000002e6c7ee6f21a7f6d5515df70dc00005d5607f9440009d075aac94eb200000071c0000000852143eb68eb6a8980004f15312e8000061a74b94f6e4801d0a50003d1221a317a0280018d05ddaab213c000000000000115992a6d0d21c0000000004a8400000000031f0000000b8f800000120a2dd00016fe84100069740007aa000416c001293f10078c354cb7000421329a000e3a65d43ddace2c40000000be577a800257e8e32839f1d880f2e06d493599600000003f8000fbd689dca448800072500035c2000dd046d5768fd48780000000000af40000a60000d0e06610080000f6f2a0e2294f74a156400161b54480024b48a9d59472c0000008cb000000111af44000202bf3a0000000000000ac37279bf9179072f0161a7b4c5b877143941c3dba0000d880000b7462852a0007ed1a21c00000000067000098fc42464f200de590bcfcdc40fe85984eeb6308d77cd50980009c31540c2ebc80006d03d0c00000000000011884d6e21c2300002040000000000ee03b65d7854e0005c6ee91f9bd4939d80000000000000000000e33f1d2cdb22c00025f630efb2358d3e2f69bbbb05cecce6901f90e53fbfd3d8800f000196028775fd2df9b0d1200000
  | 23 => 0xe240015912829ab9eac0000001f9248c41d551b77000135d000000103e2385c3bbac5e15d29af378c00000000000006310d68bb80004a60002b3928b86360d2484160000000be1800000000008238bea1aa988da70af8fc2edb698000001cf9d47e35000033f1c80003854d7f47002d6c780001322dd95fc0008d780ae5d200000002ef3da97650d0000001f11000519f9fe000e036db1bb128b000502b3921a84ff19f625200022acd900014a800000000000000002c40000f61cfe87980000003241f7cccfd2df6038ddca0cf55318a25a5f8347fd8001d3ecf8339000191759268100029822e4000000000161200a922b871c9a1aa5ca3ea8000f948000f4000000000028a739c12e80006e50a017fe67c000000757fa1000068374981e08e800000061b914f9f6494f4540009ddcc30000000b56768800000000000000000014e8000000244d43649f1a2c44f74500028836788a5501000000000000003c40012e636d000000113c0000001b44000c2e2250000eacc8f95c77120c70818001f380007cf36ee80446650280000e8fff119800212672300001040000003ce00007f52b50001b28c6c38d3c96c9a557e8af6936da50d1894b44d356a20001e6015431548bcbd00007140000002957d493260f12c2041600000000000001827daa3ee8da000a79769e6f831ba992e70a85dcfa0ae11c001eae000000000000000000000002ad0000000000000622000000000063555fc000000b75800000000000062b40005a4000000000021100021aa072000d069d7b982000a2b0cbbe3e41e0006ff615e00046dedcc001b6e0000000000000aa3aaa63d5d160000001ffd5b63c00002e56eaa000048000007257d3621308000000037478200027a000000131a0006ed0a677c862bb153ae20c9dbc267fc647100eca558000aba96d00012e40000005c84000000000016c89869e7f50000000a85b60c9307e600000000027d2000000341af011d612b8000000000756800000000037315695aef740d14f5a26d7ad00000000010fb7be674aa28364c4d2128e05ba9336177c00000000041c6062dac5f0ac98000682c93bd6dadad3ec9400000003b30001ca625e000b2df3bf750000000000395dce9cd58000df6000e78800000000000000000000005ddd27d19c0004c800000000000000cad66af8d3a30003aee000e934d0b45e0000002d1cf4451739312e0dc8000e3a8003672000856d54531c2cc26f327223a0009add0b0000000635f49000138fbf5ad98000000c26b0524c0f811b068b4a243737989da48fa00000074eabbf016000470558ac311eba2b4c2dd1100016b89ba2d1871800000140d0340a172f2f669336d834042b65de129c000000000000282d68a54ca2d42ced617cc4e818fb20f6c81c8aa3705076cef2fb9c414eac448db
  | 24 => 0x77bd184d4dbb30a10fec9c46918bae9124c00000000005a24e539869ea00014921960000000000000000d0980000001782d122788066041cc571c000d9f000000000000000000000015a03d6c31ee1e00088000007e20008e63f780000008a380000016b3972026d4ac14768b6609727ae764ba9984cc3380006cefbbaa01cc000007d435260f622613305f9822f05db6488ecadec000174d94a0000000061c30edefbf80000000000144291ee9000000000000000008e550869080007ea000e690000001c8578b8001da58b415b9a2bb7cefe8ca0000001d7c00076f27964ca14b000245200000005f7d05c680005e7e254f110004b100000008c30002b05ec6000000000100c7b148761620001692eb04da000a45000000000014e8003d42000000497c001bb600000008c9202bdb6ccd01362b91ce425dddab3702d82d2ca000c18b4ec000000596000290ccfa0003d8c6be913a80edf80005fc64f8000001df80000000001623a1fa700000000000000382f160b3780022963339c300000000000000000000000986c544001921000000016e467a7e2e780000009fc00000000000007d0c06c0002f863e400000000000012a00002608002c960000000000620ed3346e19c000000d3055d7528399e359d30001631000629c8eadab000324c000000dd7ea2400000000047a0001b0d00000016cbcab97ba3d8000f760000000000a1c00000020c800000064480000000000000000fcb664cad00000000005b36fdc000293800000168c9788000ae4f757a50002bb80ca5d1ab0c00000000000007a6000000000008c715dec52da3a8d700001466e77735d11330c5aa00049dd1794b81fc80245338597331751e3400000000000008a8000381fba77ba00090ab1a785c00000003fc00000084d126c00009c16d8002572d34000000397f652b34800111e18bf235603a900002b36c9d3cf79cead4fbd7f125260e8c14ab19a81b61e45134000681a88b7e98c58fb00027ce54f15c283f81fd1f4b1a2436320ee39200020e183c02faca971fefde5c675ee23bd1140cb7e3dc000a04df082266f526e01d6457a6d08a2b2000000000036b400051a000000000000000020f83f000084b8001b5e00000000009d00001400000001cb50000000000bde1af54615c2000d550001e16000d428000000000bee8000dd4664f8f4d1182ecae9eb9f7040ca9cb6e75ac0011da4a04afa156c3a7fb8002bf21600003f08001892000000000000000047d61c4000cdc2d5c0002bda5267000000002f7564f71a0000003d74000ecf0000000001e79000175c00000000071a400134c000000000095804400033ee00050f8000000000b112bd5462000b9c215e92cdbcc8628e9d9d12e0006afac041b000068124636a04cc95ecb8a3e57eea9382940cf000000000110e0
  | 25 => 0xef113a800365e04f00000000014deb4080000010f72dc0001a520008beefa95288bde4aedbc0000000006054c460007c280000008a60004284000000847fc612c4f10a55662f3e063e0001a100000000003504000000406d66c5188a400000038bc87a0000000000000000000000000000000000000000002a5c31a00000000000000000000000001bd6000000000178c20550f2cb80000005c240000000007aa4eb93eaafab5ea2d51b0000000000097a0001f0d3cac491190002401f420006b0c000b19e6a48c3846986de39a19a9ae0cd66bd94ef5e0401eae498ce000462bae400000000000000000008eaea1ed124e2245c9c6c9d187d3eba2f40bbbe741256a8a0ba080a0ac6be7ca200000000004f63870000000000000000000000075f188870e08a0182e91d2b2bdeb2b038af20008f4e1b56769ad2a500000000006610000000000a358097238e217cb0002ace00006a88fe9ae561dca8003975223e4e64c78523d60000002d20d099479b72a9c11e0000000000000000382f190c9a38780025fe941b9fb5c88d40000000003b0800089d0000000000000585400000000018d00004f30006994000e22000357b0c0bcf00000038a2c9b16c251574c0000004128000453e658003e0400000000000000000003d64001206816762e3f400021b800043057a683db2c000be084505cc9afea380ba6fee00ab300000026a6a6f447151c00080a000000326c0000001148000000000704ced78469dc8e30000000000000000016284fcf4d7a4c286dd172865e9f80c8e3a272c000d0ba9040010820001580f5d87a0000dab28dd214cb000355200000003a911685c00000000004f5ce200035620000001a16668000365baf54be000000009800092d14430d59e2000ae9f8651ea0f64c14746888882000000146600000000000000000000001cd8000bf680009fa2f1bab8000ce33f60006dcb3f0000884907ce2f7b4000000277dafc6ba0000ac60000000000000df863210d9bea0000000002be200052f000400000000074400000000001c509e0d92883ec5905200069180000000000000001e320000002bbc0005a1000000379c00000060e80014d82c69cdc2f9abc308abf0001b7c000000000000020d80000002a9448800229405d4b480013166421b6ebdc000000000294800000000000000000000002dd000073400000000012af0005eb0000c190000001d6419b00000026ca0000000000001d32526384db0b73e00040d80000000000000001eaa0007237ba0c29298d2b800000000002a4f51aaf00b8000000dc9ca1be0f7d37e02e4f34cf69b2d0006404000000b1f0000000e10000572773a000acf2cf199e000000236787e9ed5430001b05447421a7906fc000e49e2cf43e0002da29f74d8ba2409bb197bf5066c092a9
  | 26 => 0x8001776000000085e000c178000000c10000052000173000000027aa0000004668001c0ec522179a7bb86000000000080c202b93f7737d1a11167cc0ec62f0d80000000002c5800095f0080000ea41df9ff0000000000000590800353af3ad9927b082400087e00006d6ea1407579800000098c565598de11000068c001852000000337a000d4400000012fb00000021aa00070a43e12f80000000003e4152900000000000000000000000d010006a8d9d6db8c391364c383ceb0280b6e2a000ccbe5a57cfcfc000487f6c34786a70002590000f07000000000047080007800000000002d9800018d00001a8000df246fc0006773902f2c001178034c6dc000000ed70001d5c00000000000016d0000275c000abea372c72592000000000000000016f8001058000b01a337347041f439e225a6000d3480010a7b81d11ab480000000000003e12f28000468c000825c818000f32000000366c0007fe97822e4fe7a8b000000379800056720f271110f5a1ae4347d35c43a56f3dee000c4694a40000000005aef1592d80000003bd4578d70235826400000000000003fd1a1000207e000d40800000000097c00035ea0000003bb5d323eb301cc2da25e7a439994d0774378361bfc5080000003f0f83c00066e8001d213486f9093d7d0a004e0a7c50320000000000000000000509fdade7eb7dbbc000000000000000009006d54a90001bb50004390e114cb47f845c001880c54155fd60cbc0003b0771c00000000000009233a20aec0000000000000001691ab7b6349fecef4515c8aa4f50ea34000366a5d2de80002eca0000005560000000a538000d409d61e12c0143c0004f1779f39a380b558000868000000000003d8c24c680011b104e00000000017f0ee00002bfa000ecf93b800072eb368001db4151f678002af2000109800372ca4d00042a5e04e3dcb5722578ae48adc80000000008d5a38926046500039b8000fad676614e97dc390003731c54000c0291e09a6b07e82000000000018954f08882c8cda78ecd87b5600000036bb952ac0b5900003970004303bca4730003afc001badc0df36d493633b8b5f0496eca900000000016d1df0800359000000028900000000004e41844a320000001e3c0000000000000000b253cc8e4200000000000000000006774000000ebb36cc00000000007b200a00044344e4000000efb28480010c879f80000000000001f240015550007b8c000000000487800000000000035b400000001b3b96000daa9a5a3450b395139f6be8496254666755a861364000000085623ffae00018ba4d3f57800000000071e5982be962feb96040de135a94dfcc40001cb31178b378100069913fb24744cd414d84e3ad1e8002cc60004951e3f5b14b985ae34997c0000a000015b13bcc9f4567500b4224a8003211d83
  | 27 => 0xa360e32515f8943ec51f96a04e70dbefa16230552268f8c85cd2c7c674ccd3600000000000000008f9b08c0000000b4800000000000000007f84cd7b6ae6c00000099780b0000000dadcfe9f24000eece25fd2058e1d738378d4e6a0000000ecfe33e911a94001e0a9948000000d443e788b0daf695d4f9b640000000003ba0000f4fa026c30001dbd6797974001aa20006855ed67e766700023e00000000000000e590ff00000016baecc8002112e1aa63a5527160000000000000000b5c8000000000dd5aff4b30000a959080000000000000000133c1a58001afbc1a00041cc00177e5c40000001b6348b8003e0a0009b9721a2200000000003c16000000309775422977c6b582d8000000140510e00000006e8204ce30006a81f68aa70000000000000cf61abf8360000004b380000009d70001e82000dfb104f0b235570b9dd30700007d30003e6cabd042cac3cc218fd90f97985b272ae61875066ff5ed8c1df09772a1910a52fd0e300006d3b3e6000d4680000017ba00000000005fbd5811ed112b0959584cc0b195e5ca6baf49200068600015cc26e479609c0dd9553ede4b27ba0000000000001a834119e14000e2d00039f00016f500000000000000007ce400000000041500000000000001eae00070e000000000000000000011c400041039da4196cf65e000169a000513ca56000bac7048000000b13d0cfb84000f7136d45bb51a092673c0000002dd80000000003c8000004e866a71800130637499abadc7940009028000000489e27000214e3889552daadad023ed4f5b3354a0634c800134104300000017357496eb093b01200052c80000013460000a69ed3ee4c2a60a42b8c3961c0000000d3887500009389eb000241000165e484edff8641b500000000007c1d01800000180f8d9800122c0000005e60001c54000619bb3c000a1ef1dbeab4f6c8800000015ed00067680019ae000000346c4098d0800000000000000006020008e480000a2000d0a00012362a1bc934200001c4000244b6a1ad49341fc065400003b6ee969d29a00059dec5ea0d01c0000da7b06c5190d7414c59510a4c4001574db43f98000fc93c08003e7a00000013b40000000000000001bdb66e715b020000c6e951610200072b8000aad3196aaa70891dcad000000000067600000023cd256ade80000018dad3b0000c8013a296000000000047c0c780006c000044eee9428b376d69958998905f48537e03cb9a830100008a1ed281300002aa3d3abdbc81eec0000001856bd3cec00006b2d5f5ad8000001d8965603a00019580002ee0001af360e09fc00083f0003e18000a40a87be9400161a000231954975d289e59d29532aeae18c22a6fca960bb36f0e7700000003e2b9c60005175ad2f38cfe1b8ab5e000e5e8002f14000b578000000000431c56
  | 28 => 0x69151afb00000028737dc00000010a9dac0000000000c619b64f40b4e000368887000042600052f000000087eb50cd73289000000000000000048a2198000000000000101d0006fec001a34f090002770597b540000000000000000000000054d800286a000c32c3e76380000006947afe0000000002552f5a000000000029ecb7bd44001654898cec155a000000694f6fae366ae32e31325a03010f2748c32700065f8b88a3b0006ca000000033a80020f82f7b84000000052d4a25e580000009c8800000160f196800000000000000000016f79c6b6baefa00000000000003f20000000001034e290001a0a6330000000001132b79e73a2dfa432c1800000045f0003ac400007a0fa00000007720000003af400000068dc000000000776cf438000000000001c1f8306d1e7feb330378000000ecb1c8db7e1c17fb236800148ba930000001410000b623de4b2417f0000c64001d27734b53f57a00091ad2e13313369456e87e252eb9cec8cc00000089b80025380005df503c0000000000000ac931f0003a1000000000014500000008b2800016800000000000000e08b9402400078e00043e8ef379509aa0e900f4a11d1e4a679a0001e445765d0000bc780002843866ab0001119773000739854d33f00037cc000000bba78714a213b0001b38a2a0007982ddef3c6bd99d2508d99655c0cf282d0a3ba0000001206e68bb42c500000000000002ba090b11d00000000001d40000f4a5afb67bb0922030a27c657400032574ef17cba770e3e81bb80003340005394163b2b82600037163310000003534000b4f800000085d0003ea8000bb56100000001b3e86e8d6c9a9a12f85292201c00000022e8a4c000dd8668000000000000003a333226200000000000001dbc000000000000062822e0000000b2949c12db45dd2c00000077580000003be27a69feb236b78abab327270003492000000640912d4680abe322c4dcaae4502264551aa761000032eeaa0008cc80011680005d46fccc02f066bcafe4ed400007e0002f377918bd8002a9200000000011a77f73fcfa31509c3592da89cc92000d3df3fa0cda4732708b40018cd548cdd23178a573b1d98000000ea700000000000000000001a54b320c84000000000000104e0000000000000000000000000000000000000000000000003e622150007424000000cfa000000155ea3e800264a6380000002c882b908f91728617cd1c0942128e573b35e258dc0000000393a47d5e00002de0001a902e60001dd219e03175b4ab7b4a062c24a7eaa61eb23b61bbec6525a0000000000b3c674efd40008b30003412000000000000156175c0000000d1f0005f56f093207c4ce0323ae9ae2130f982c0000006660f5e00061938993a84107904988b9d898a7a4fc2dfcd73535368c001eac11a00020304f
  | 29 => 0x4b99757bcde462ba4484dc0015eb000000193b2d500000000000003dc800088a59e8761163122c962fab18cde2000398b9dda2926b300000000158954076218bc00090b5988e9c000d2100000f2c111528001c4a000d8d8003e02d7c00015fb455e14b5c04200015ac4bcd8c0000edf0e4d613a610bc82b920c00138ad91a50dfd924b9a7364420a000ea843247bf58f0000000a400000000001afca047c72cb9a4097b0aa5ba5aa80000001d0ccac00088929dc00095b2e4374000034e00000000000000000001bc07540006ce246e48465da82f9720000004748000000479800000197154b0320000000340e21c00046ee26e6ec001e45f15f1880000005820001e9944000000022bc00099bbec6966dcfa2da24c00153aef0fd1c0019e0a6239d680fc2d85eaf732d888800041bc000000171e0fadc2f3400076bf13e00054a80000000000a5b6f800000072a391a020112605800000000000030abc9c00000017dc000cc8f171183c7f27d000011635453f72c7bd0000000000439c000822bfb1ad37e359000000009f28050672c54000e92b6f62ac00129fead9a8db0ce16000000000079d000499c00000000078340c80000000000c2a000000736a11600000045c40019be0005e8fdc00005300003476000bff8002907b10ac76698001dba00000000011a03f5c925e0b5380aa96577bfc7a0006e2000077b6fb841c001052000227ce5a000e5640f0cfce4c4ae8001790000000792f6ea00092103c000000002480024aa000000790fa80b2000000000016e61c18000aebb8f1a2ad8c3580000007998ca4884000000000055d0000001c5c0000210000822000000000000178e9540d4f56ea700004ada8f428f4b03c59aca4c6bb27cc091e31f93d1d05f5720bc9a8268b325856705b7520b0950000000432000d902747334bf29fc8b13ccb3b2ccb65d1ce200000063aefca36500057a80012b3cb080017e800013280019060000afaf0dcf2201bb0800341c85022780039d585ef872a388586a87c27228000d007eb99cf329aba0c3800000000008600012dbf1b0006500000000ce50000f2e00097609280002ef0000000dce01496000000000000005d800000000000000000000000000330600013ea55e6c0ae0b72b5ada5ca760000000000a3626c00010808ab00036dcbf000053e7238001684000000000167cd26930ab1670ac47c593de0a0ecefdf1a86854897a5f100004cc00066c400035a0000001a840000000001f33e7df254218fa4f7b00000018f5ca100075f4048000f3bf1bdede0000000002d324abde000009f80130005150000000e20b43b1efb9a0001541396000b3f2b1b43b17a446da7af7c0003990000062e2c674d04c0012b1e800308c5c2799b492f71a600000000000000000006cf4c1000000021dc001db38d488
  | 30 => 0x186dae81c9510bcaec52aed06ec1e90a327f670e7e4c86218a4ad56d4705edda00000000c7f80000000001a22bc855f7e34f80000000f2c2a0800000000071f33a24300003c354db85e89c539fa700909cc68e8a48a1610b0ce800349486873d8000000d9d000000000159c52180004b800000026cf3980e70002a08000000d4900003ce0004bc75a40019eb0002323a2e0000000000cdeed70004ed627a0000000000000000cb580000000000000000000e8aa2e6be40000000004cb400000000000000d400000000009520009fe000351442d00073840018140000000000b1eb7fc740000000000000000058400059a3c536f0644c13400000000038613b065f885000118e00000000035688e7203a431318971696800000000000000037f38620007bec000000000739c1a0c7400000016dfa7f00000005a971085f800019ac0800000000014dd2cd8000cba5875250000000b3e983a0600000000003028001f510001b58000000000646c00000019f0d9c00097d0001cd641bb1a0e2b46c000a15816ad4d03400000000010010c36039b97b9400058b663b3f78f8000000194a96ed1c0002488a9a5b4800366e0003b6f9cd5c80000000bca63a0000c47646651d54c058733bc4f6896cd660000000000000293000094248fc0002311bd00000000006c25f28001a6b8cf00000007bbabb00000000000000000000000e9e0000000000d00c5415e0000f478fc3b3a0008030000000c9ed2e1c5a177314000000009c0007926bdaec400000000000013c683b7bac0000006361c240000000000001e8c0000000001fecbd400016d400044edb8f96400000085c1ff5e4f1f900032c7bde62aa6900000000fd0000000001785ca58002194e654b30954b260000000000000000c7a4c4c0000081b3497400000066d1570f18000aab8002acc6fc00042600000000006ad71cc00076e8003dec0000005ff4001c5c0000001915f2f0005fc40000000000000000000e5f0b36e485d900000018dcf8ad63007000000000000000000000000000000000000000275a480900a0874ebc4b0000000000d4be520000000b98f79000365c8ed0002b7776f7030001b34000000c38b314ce00005601e9b4ee0dfaa500011635700003acc00000000065b6120000b261b620d2000b63800124399d7d99f96520934000694baa4994aa175bc00071a000000328859064a056dfbefd90000001cbc0007d400026420003c4800000000000056ac2bb0ae000038b5fe000572d91577edeeab50002f7e000e3197f7cfe000b7114a193000000036a0ce955300076a800060e0002f8c00000000020d32356e478f9186260000f16800000149bbd3f860000000000237c0000003c5d893de20006411e8c00126a1dd9430001c0987738127b7ee86298e4cd189b21ec7cec8dfb
  | 31 => 0xcfc00006d0001a99a7f24ca9b34a0000000000000000000029287f5000000032bd5faf94e6f733826f768000adc0007fe8002022bd800026bd83e00000000006f9a6800000000000000005fbc001571c9cbc02cb5bfc53912e80013d10000000001a91000497800000000000000000000001ea67a4e3900011280000005450003e4bac90000000000df0ae6807c5fb62a288200ecb1361a3de9556f833200030988165e20688b899e0000a85a72469a272b7e8000000b1b31bad3e1b5eee2c644612a3146ad88003299e58000000000000020c0000000d3c00064b400081153d74bf3b702700000000000007d15edc001f450002deae5e60d000000000182300000000011d7043027a8d462756d587400000051c198c0000000000001e796a7996000000000000008799fa0007dc0ac800000000054be160127000075cc9973da1000000011ebf670000000d0438f0ed6984000000527bc886f62a59fec5260000000000000000f7c0000001087eb9331c001f4081e800034cd19888f7d245fd130002d186108060000001e3559f0006b7400000000000020fda1e343a8600005ac0000000682000aa0800358263200049e398e00040466e7310000ed30000000000000600cae896a16355ba78e9fa77eee6ec71a5a08ccc7311800079af9c400012364cee1f0e652e1ecd9daee359d58ba1e56bb86802b5f24000eec000000259ac4cd2b80004120002aa89c0001149e8d8000e74cb2973b980586f4d00000000013da0004b505ae00060065bb3532579281f99de7cb648d3d214720000cb2784b6e000000000000000000028b800029bd889831e9277735b7c69add794a68e8f1429d818de3c20000000000000229e97700d00014c973a4cf0000000000f9980037711040007a7400081e71e0000ffe3b0021a8442bc7e9a7d26ab0d8b0b0542911ba78c62181fb573f706abef9c873cdbd000000000000011800000000007e054b40000002750000001a668aa800391904709ce6dc0010b40007b0bcd63c300000000000000007344000ca747b89a7bc80003bf49de6d6323f13f85654f4a60006f79bd400075dc176f43d7500051076800003109d200000000006190000000cfa800034a00076ae862cb2c0300014845cf8dcb6ab76490a000dca515e965f2a9ac5d4e782ff2377e5f69c8000c5e930e968000ae5dcb0000000e3700020b34762e082f32a9d06000523c0000000007af280200012889c4e7c04bc904f65ce9f0400073e2f8f99e392d7c38b777a32f0760499b670000000001881e0a80000000000006eb3d68d3a7191790000b7bb33cd270b66f0aaa00038e6000841800264f39edd1eaae8c7d9649600000000007291d6ef6a0004e99290001d7b00012480000000000003ac40000002a0c0003130000003e00c7100000031b2ea81760
  | 32 => 0x7b29f011d30002be0000000e6f8000000000619d40223200000068c5cc8000ae2b2c032e45b3cf49d7b35c5756f064c00000074e162881919d7b3979400000000000022a98b7879c22283c000b1ab0d000000000073300013230b7b826c3216d01002b13bf9514239f8460d0d74f400024dae7f40b95c0001296f1f1fe3b68000000000336400000000004060004e2b7483e13c20000000000000000146d675d2e00000016480000002e1000000000000010de0007ce8002dc0000d2b3f18000000000000000020c00000000000000001e6e5236610000000000000de2c3500000000000000000000000084a4240000000000000273fa0aec98122f5a8eb1d400018cb0e0002b1afb9a6b08ecc3d692a480003e4fcb73328003d2400000000014ba5c75a6145a8f8002c0d29ec18d5330000002e800000002710000cab00000002540003090002dae00000000037e5e9830a1bb234a000000477d9540000007d480000006286e4fbef5a200079702620002008030001211c9e8000000b18aca000153b9d002a79b5f983efbac90977894a23b103de026000d78d3380000008329d02a589b90000f1443a000ab5dd3c00000093a0c00000a9000068d429e000e9df13ed94e88bbb80032160000005b38000eff0000000cf00000000000000c58060ca5e9e000000047200000000000000000000e3280036ee000f94342f0720007f209a80018b60003c600013590005ff329ec010000000000fbe2d900000008c00a28001af696b3b252090880002b2da8c001cde25b00013eaf1233432400019e15668001562000000018e96e3b8d87796dc0fde3e4ec0befc4d8bd13ac6959e0000006f08bc733b8b5f6a39640006da00034cefa1000000000000000027c874c00000000000000005ae00014b4cf34db4ab2257d4f753c31a436cbf67f8000000000000000204c0000003d400000001888000000a4fcc9800000113577c800155942805b3f8f6c8ca10000000000000a253ec00013e1ab2e2ca8be5f241c00000000000000be8000000819777e4264bfb0000000018375f80000000f88ca3800144d5aa0001b7c0000000005f3000000051180000000003140000000000b5f000000000000043040017a00e700012ff8768747879a6a13e00051fc001c6c000052520f48800000000007bd0001020000ddb1bae17f230000dad62140017b88a45c6c000000cd3b6c5cb6baa0006528000d37768383800029c3ef69e8001cb338580dc001c9197a8001bde000000000145f9e7c228000001c3c00000013aadfbcce19894c4010efd9cb014be1f7a010af106f60d27f42f7ce168a402eba800000e6823e69944990606572caf54d00028a24441750591a9bb6d2270b08000a0c004a11f0f4bdabeac3c8000000a6704580000008e60000002241c5829f3672dec
  | 33 => 0xd62100000000007b800000017331e726880009720006421aa800027b0000000c7a000b1b0000000bb600000017cd80c0000a640001b10002f3000145244efcd0001d7eb56b3ec000000ed1c648f2800004a00000000008908001c7e4170000000000000000000000000000000028aa0008b4cb300013670005af400000000000000000000003db3bd0fe001a0001619df29ab237224b16d0000000ad60003981f44001ed10004c6fb6edb2c4e000000066b00000000001daae015483ab140df138ede276fc0003169e3be09501d61eb181b20000c0c072000000066949649737c21c4000f970002c0d6b451e0000003d7a0007f120c8001ea5bc300018f66b30000001fde0005b08002c025e6eee28f400b3c8a9cae2c50c0000001087aaa9930000002eceb41e728000d220002c17009b0000006c00037012fe64057440000000000001185c907189c7ccb976d9d2cb7b2e6f6a00000000011e100000033e574c0385a740013995faf4048d6000d89fc5274600006b000336d0dc0003302fa78750003bcb7915346208469d03e1a000550000032c0b2ee707c0c060000000001c3a0251384804000a68000367eb95946002800093a0001acbd4400000006167d9e48432c4ccd00d5b26d0edab420009e64d0fb1b5fa1ae000331ae8ece3dfc80324b0c0bddaa754bb9c203c86271d0f6c9e4cb8f94e01e25d0957e26724e8000705d945828001cba000585774c748afb04636640000000000000000edc9042347261410000581daef89b571000000070500011e80011a8000000000000000000000000006e1000000000000010a810162000000019da8b24f706fe9258e2d9500005ca000f7e389cf6e23d0000003b1e94e659800000118c5cb8001594000dcf72d000103e000351400000000000015e8000b71800000122aad90001d1fb590002b540e6bfc1f37a38ca0a3c7715e5d04c83918b0c10000c2cb7d001a3ba13081d8000e78ba74d310ec00000056115fc0000000000000001e55000000344200074c0001e1c00000071239084f17dd0000605a44000000346000000037aee1400000060916e5d1db8d00013113c925180000007ba0000000000ab500050e1038a0c0005cb55ce0005b880026f4000d74895ae2602983d80000019a10002add80bda4a8e672c000f3ed8070963c6e230a2096b861c1cf49a17c1ebd870a8416b17c000000043b18040d0000d3e2e7bd728209de934d89f03fa6c2e3cf50bb33922fe0000004cc1a7263500066553b8a6bd8486d8121962a28d72000032075487069cc0000000dec000e4b8c0000168000046ee445f23c47097999ae720003dfb311d79e800004e7d652223000726000030ff6c47140000002a37d330e0d528bae2740060000000000000eeaa5d3525e8e00000000029779e30001c373458ee581
  | 34 => 0x274a0001c5d0000002d7800000000026f04efe024c5c001425e418000bb5183000328f9798630000000001d3eae700025760000007c330de000fa85f51063552e8560440000000006ad98aa00000075980000000000002753afeee25e0a74eae888280000006982cd08bf03bcf04212fae88c5ecd6e62880002dc084b4c8001c00e2329e5df476e00014739d0c607b800000011580003389ab49ca4f0755e38c128a628002898000a7157845fc0000000000001844f108000001170307820705dc45d614457b8336e18ecbf1e841c80000af00000000000000faf7bc00074f748beaf228193c001bec00043d6fbc00000058589a4ffccd6a46400174e9db24cd8b600000000003ee000cf8af64b7e00022060f59afcfa0000da00006adb64957a7880007d020d800000048100035f54c30006800000000db100025460000006db515ccd90000000001c0a00000000000004e6800000000000000000001df00076b6ca600049300000000000000001c14000c7dd68c0006b094abcbc0000006330838f8a3a7cf700030d790a0330000bce000f278000001c947f68000b962140000000000afd6175b217e31e5000664bc180000000000000af90000000000a47000000000000000069a800132b601101b993a07019c3d136a4a56913ddf4f1ade45b37f5ebd1cded12f5c514de6d471425a8c0002fb00000000007dbf1e000000000000000000006e8d9e8000000000313c000000000741c0010a60005b4b20800000000026625b000068b970680bbe280000002460ab79f00008b0aea800000064a00000000013c50000000001ec85f60000000f7d529b94595081ddd70000303bfabb79af1ab3aae321a4a2f7777fd567afe31ad578de8fbb1a0b7d006ab8c32420838620f4cdbefa2fd4e1f282fc4c2651387ff4db01f447f682000069f567e386299f200000003ed4a6000000000000033e71557895557cfecfba1b72b0001391acf00079365a2000bf200003a8ff19d5c9f3c63d2b735c86aef0820568fc0d7420007c3845564486b000000336a1110001be800000066a4200ee763f6ea1a4d56465153c059391f3a20007c5ed28ca000048f40002176b38002c3e0002728000000d4800000030a25e0521584f2749f487b0c544be9976488d4303d7a45892472b84e979218801ea8000acbd8b40000002df63600000000000000da84860004b0aa085440000000001545b43a6f0000feb9103b94001530b9942d80000000000002060470a190000000000000000000000045180010e492f7d7000211a906b27a6f80b33d800000000007ea0000000000c8faa600025ec00077a00000017c000035b00012810007cb400000017583c954c0008f271100000000000001ee531e2e35ad2b5aad6df6cdc18240000000000001cc2000118a9a8000e0c000117
  | 35 => 0xbf3332a60000c78000000640bdb800070a80025a0000c9200000008ec6a8752a6fc64b00050440000000000a0d8f3431963d408000e06de687e60da6a49ea4005c839661b89a55ce1c72cc2e5dccf219fdc2834bb0dcb1d85fd18aed2b7956deac0f7cee04b9ef3a72d63de982083b6000e75da880018f10000002188a570e7800000000078a80000013cf92c8000000dda7158000001d29000000000000000000000000000005d22d5c00049a8002eea0000003b86db00006a00000000000a8f7317a8e5e1000243b62a00009b00005f7dc99a2c9bc483c10dae1f2bd8f8ede2491237871856735b68050dcdc1d82584b2000a304698d93e3500001c42576a60000000000000029d8e400092088f63300000000003c1ebac000ec022cfd2a04d7b24471dbd068cfd1ab12960009fe800099e0002192166e04d330f4bb32eb9e86af4f808c835dd91685fb6bc4d500031d8000000276458db1c000d1000000000000000003be31b90000914e712451ef6e7c0012329bb44d00017dff668000001caf0007aa3b25c33d0400000000007c794d40011ac6578003db7aa8000000173a00000000017da02251f0758000000ad38f850f80000000002f3a0002b6b98af26000424800000102bdfabf6c00000059900028e9ccd0000000000000d7600012a58560003a99527bd9d20e35aa4420de6ec492cd40000f000004bc0001839bae0fbd8c2f480007d853ce895fb00002421a4a4343126ba89f722fb6a00035880024c89e39c90002ddfc9ba93000151a00000036a4001f2b86d800000000000000018373a4be7fcf146f1880000bd000000000029a40000007d926e9bf41ae7e9800161ba1024a428894cc24478b3472cb3fbac1af1c00000000070340009fc00052b553e39466926de9be210c588000000000000000000000055a63f38412cf7ca8000000000ba0e82f094620061800042d5100005c94000000000000000084821e800000101ef1bc76c00000069b00000240e6f538000001c36a4c800158e63b3eaf6efd2c1adbfc6e400007fa45fb3fa9260003ad7208308000000595b3780f83a280000010c295d136f0265545371860c0cbb78f7cfac000000538caf00000000005eca54c6ab0006434cf54f15d6bea4000363d7371fe0cfcf2a4a8e7000026f0004e841c2000f187951b349f39abe004000812c7819ba217a5975d45b944ae40e7273d19a60005571b7647429f5988b81e091c3e6c3c88e7e9921a060fc000000e3ea050000000179d92380e00067766e8cf8000b85d1c400000001fa42000000000062c271c0000007bfb3d3543000089077f9a400071de99fe0f22d740b302000daa02e7dcd2f36c616f477be6732264cc00107a0003728000a81576a68400000056dc98c0000000000000000d1c00000023e44b19ef20b80015bad9
  | 36 => 0xea000000000000000016a80000a929d33a8379b7775c199474a63f9a702efa0697ceb01a98000000000362545813085ac0013810000003435aed0948000caa0008bb4660b54a5b5528b2d1c9f4b05c00000000009850000000000000131e2072ed000000208456a1566e941b8446c279d24000000d31ae04001d41008800153da25c3d8000001b48855000000134b4e3418c00000000028640010ac1ae91a6c1400009e0000000000d81639056000000055ee0524f700024f40019b00000600dfd48eec2df6cd2f97202d23c07f3d1e81c7895e7bb8a44b8e6fb27e5087880008efdc6504800000033ad913f4bda82b300016587ceb0e431427650400005e80037b52e500063e8001bdc557afcdac15f7e0a2cb40004e600000000000006d27baabb60000000003d331b6dbd0002a157070000bb800000000000000000006e1e16800000000000000001ef000000327efd893f000000000000000000000000000002606000000000000000000000039ac0000000003deb2e1ed580001275fe15ad1bcfa95787c14bf6fcf80a3e9e0a368b8ec01a800000000000021372c9a160000000694ba5801eb30000000d7efb2e5ba00000010915519900004be80000002e100002b2793e76000000000000000000000009b350ef6529cf75032b448000000000000015480004252ecd41200079d3685dfa2928001e06000f0b8001775e247868003a28000475800208a8a0555987c001bf8801000219cb790002f5850eb38e4b390dc52000a2d516400074735f4d03802000621edc065373734d00000011f738c01f09670ba4158003c6c3f894e80023b90a89f3311c00135af266387e9e0000002bc4000116e1241e5a20828d87f3cfa340007de0000000000000000000154fb4d8002cd80000001ed800000012486864137e1b32d6e000117e880cc5800000098700024823a5ba180580013ed8df6a9a5300007ac0001d1243c13a0000001056580aba9ee200000060c0000abc0d9b37d26c0000000002e46b671ceab241da78720e00000005cda170002f4ae1f50b371c001355799d7e38a0eb0f4d383c7161946c1fd3ae6920300071b4a47162f93000000057ddd9ebc0000235000200a08c0008d8cbbf924e7ea7e92462cf80d00071edb968d24182bcc001e34c7495a7d22000f1e800251b2dccd66a5c000000b08940c001cbb78480020e9e2c0003c500000000003030000000000000000000000000013ee0001150002a1342ac24d060c3400050d800000013d00000000012850fe80016b000074f7c2ed0400000049004040006138003a476f92ea115e6d1424b5551e400000074d80000000004650000dee000e652df8000252000000000000000054a84c48518938000000000e706ae021e4bb0000000001e49e9891240000000000000001ce3b1bada0e
  | 37 => 0x85801d8000ea00000479f31a50a46d6518e891a2f87808ba4000000e256c0ec4a30e6958cedfe1cdc06f64f1cf097ec3a3b0cf84000bd54c0400117400050336cb2ca0000000000000c898000001cfb00000004b033766ad8a00000002de6f80b678ea5940aac00168e6c38000b0cc921c28c30e545770de775e370ef64fc8f19b9d19fc5783cef06756000562b6ae3844f78000000dfe000000000000000000000000000002090abfd8e000000376463f00000020320006f48000001bca3a940483338bb06c80017c51ad63f37540000000c34608001edf00000000000000003feadd01a40000003e2c8e50f290e5df6000000035d42e00000000000000000000000000ca4000000171400083f95240004474e9000102c4518968ee40004b500031bce9a9610003560000b647628e393b6000380b1de565d4b3ac6fdc001edeab680000000001e90001a60ab0422b334aa60000003a18001e8d3e370980005dc044e219273f0d00025716e72ae000017a712c8c47f59254ebc8780e7d124194c87097629f838a6b901fc5570fee2642f4145753e3eb62840011560005fcc000f2600000000000000000000cf700b0004b580015a8000398e337d0e7f08f764d80504290003a58f0c0007206ad278a96dd79e958ec88ad81f92aa297213bdb89f6c8748789dac76000000000000000000069e4927705cc5000192a0003134950478000de0800000000000000000003adc54800000156c382254e0d6400adbd6b80005a32c7dc9a89610a8a2b86defd6bf42302819acb27c20b7c400061936f5ac8de747208d800118236f00000000013ac27480003a00008b45eb8d8c3f7164e39c00000000000027c400000000037c600000040a109c77d09ff4e318e8c30007a2f8e3b5300032d539dd055a58000000e6f32bc71c0000003fa0a91f36bc90b327640001791078000001c9f9a080000016ea00010a2210000e86e84537a000b30000081df320000000001b3400078f2289a6ed4b00000007190003ad1860000a3080033aa0ec0004fc662114e88349ee5e5f080000000a5e6f9a39800243358548c77af292000aae43a6bd9c11b080000f56fbf05249600000002d40000001e160001f3708600000059b868e0000006e5eea8084b030000000b450718001345922c047480125152f03532400000000049a40000004320003be0af7000000000000029a3d3a13ce24b768002f7200000069ca7cbab90f58002ab62e83d8049800000000009a280668f6b8c450000000825800246979a0000003cb5802e6acd2800195bac471840012d7b3a800000047e000000000000000037a00000000000000000aee000677b3b9e9e3b8bb5b2686a200000000017310000001e140000000000a141cbd980000b5a00044509e8000000ca807fc001a5f2db0000000000d
  | 38 => 0xd8f800061325388100028cc00000042159cef230001cdb5f00000000002bfe00037430ec00000000077d76ec74f98497a35a43f60f42dadf215c69d7ec76bf671dc7b1a405b20007f28a080000002e180000000000000000000000ba300000000000000a37ced64d28fd491154d27000000000000000058f4000000848d1354b0000e0600000005f97fcea7ac300002d2a1319c2d78cf55a9400194e0fd00000000006533f9f69e0005760000001d6115a0001f90000302af342998c455d8001c84141b8c8923d3fa710000f42138b590005f2c49a000a072343b7254d0fa8ae8000dff9da4ea013ebb347ebd4c73f9c18e000000007840002a20000000dc23cac00104f0001758001bd200069bdbc5f2424f32d9f264ebc12b2f5414e3500000016bc000020000354e0004ce0001b4e000a8600020a60000000000661f230004890001df300000000000000000000189c160006062b6012c88b26c6f620002680001b2a92577e0003059626b61b2e40000000000000bb14a97c5800024a0653f969011bd8f5d92800374d4d398400031b6b2fc2e8682708f370004c00000000ec8552d3f72ea970071919e3fe42de0d90c07391935bc40000000f8c9dae293224369f64e5fa3f9f19538638000560f51ac8387c66da5d589d73c7468f8a0350610006281ac55eef3235a8d8bdd500034c4001cc0a6375a0b62463f178f5037302ac4120b7cc167400000032320005280000000000606ebabaa2000000000031c3b2ae0aff93bcb823bfc5340002be6d37ac8000000c5e55e80000001ca8b2800020a0ba11c40004220007574741da10000002a6ac73aacd3abc84000e9bd40ddee000bb4cbb800003a48a97ccf97dc88be226d270000b5840887a2dc8927df4000023706dcffbea6000a228000000000488818379e9b0f9600000015bf2b674abbf20008c74cfac86000d430002ec7a24000719bbdb24a399b6c000000000046100006f405500001f588e000000000000016b00022260000001b8d91c000000001ec12000000000000197f80fe35c000b96000000000000000033ab25c0002fa00035dc000322fc88000000ad261fa1d60000000002e3000068f000358a0000003c94000ce51bc2a8800187847a1cacf632e35658001d01770b9726ba80c625465e8a0000000c480003b7fb43badad54d25c030000703b400000003f1400000000028d4001048d712d7c00190700000000010e10fb5998992000000000233875d636d812a77523ab90001be8000ddd8000001bb1c8a365d096000a5ae2d47f6376ea9940170a0000000001d444c000032eacbe3f40000fa40000008af80014d0f78c100000dfa0003695334cd33473f0731b01cb4800000011f80008860000001a8400000038a68e900000000013bd75580000000006510003b3768f0000000
  | 39 => 0xfd00000000000000000000661d5bead000000002afc5a00059760f0ee40000000000000000000000076800000010e00001612f13e200000000001b83a0cef310540000008e554b86ee357509b49b19c5911608000000000000791f2840000000002a2493c0000000c2e0001de6ef6524000000000292200000000017dc00070c80039107b352a000302c0000005c051dc87e11b770eed959a62552af37e134000186db7e0007a2c55d2bfc993d969d2b77312363b51dd8f24ef89dd46365eef89638a216e96f28c54443b997b3ee8d5b464aa0acb6494918ff83bb10a40646e90002f2899c7559039e90000146240fd22c116a415fe79303f7e93e711d80000009b521a447daef58e8002c5c00000000000016c50002e015a97f50000001524000286dac45217799e571300010cd000191e8c8000eb18442244000000000000000059c9f213680000000003ca4000adf41bb952000000000000000000020bf28a00091291a00011cf243fce1e53d98beb0cf5458000dc1d1a720d57e6380001d88bb00003d54000000c1af076d841e1000652134b382d244c1800197600000000000f9000000016095e00040942380000000000000660000000239c924b2300000010d9806800000001d5e8d45bbb000000000036155e32d4da0c0000004a30f71b8c631eba1059b140000000000000000000000000099b0b900000010d2051b820dab88b0000003ae6000c9b80000000008a18cf11987603d60bf09c600073d0000000000617ec1000000000000005b40919635085322000151932e1cc9876f651d4000901cd7dc740000003fb800076e000cc8f4fcea243329c0001d0fb441940000a860000108002f9c3cd0000b02ac86460007769bbc0003cfd2bf197546e52800258600000000000000000000001ebe000bd13b8c00000000000039ed7a6000310979deb6575a200001e633ed01732b3c34c15800261e89891b506945200000046055980008fa00029980000004fdcff800000002cc000000ece53b800109b125f5e7adc0000000f6c0000008f600000000002ce396800099a00000000005feb4b0000000243000000000000000000036b000021d00000000005b7749527fe3933089ac00000090e00000000000000002e3dabb7ca784c00000000004e0001672aad21f49c124866c6f97880728b7c11663b08e87d79b4189a8019f7771fda129900000025c40000000002b66e0200033de9b56f2d80cf037cc59d3c100006c4000c1680030380006bb2600b1200019a948af51804dbc80024b80007f9dbd2e8e71c2a00da56db9c24b9d6d6bbc000dd3b75c0014a5db32ae45a00000006daf77e00000044a00004040000000000000000469c00008eb54e47a28421f43fd8c80000005b0000000171232ded4ab9f2870000000000d1100051dc442000
  | 40 => 0x17178055a70bfeb8e6d2c99622f6b70002f9224c0000001f117840004c0ab6400000000071540000000000fa13480000003cb4000000080000207548c4d635d7cf0bfb22b03ecc2164000000000008bb0005c72e18000f3515bc001806000545e962d5d4ba1ae33cc0003f180033d000000065c0fded3f2c02ba400036e000354c00000000015a0000000000591d6ea00043600000012380000b1c0010f20006715c9a000e9a00000000002c080013b5698000000035e00000047f0000000bab0000307e6e12a399b3a243f23c80000017b3000547c000000e530001842eeff9f0000000000000000000000059a00018ac00087fb9cd4fddb06240000eae00000000000003398f10000000000c49adb1e9731183aeffa00ef36d2632236740000005f4a088000ab149c0001855f975b033fd4f8bc5800377800035f80000018cf220ab4c00187f000000365961ea1f446cba20bf16987ab473ddef64da22ffdebbc212168f2a6a7812000000047ca6e000362f92b477c03c000000000000320a0000000000001b4d000304f629a700006f5799e970eab39100000001d0b21664979091e3598cb4e1e086d2124f2000000000000167938d800183000000000000000000000001d4800000048b0b4c000a900000001b07000000000091d15000000006e1295000
  | _ => 0
def gbK4 : Nat → Nat
  | 0 => 0x862e645885304316b22c4298219398d6214c10c6ac9308a608665629845304334b14c0298211b9c865d0c108dae432e860846e721964304236b90cb218211bdc96550c108d8e4b2a860846e721954304236b90caa1821471cd5450c10a38e8a9a860847575185430431aaa0c2a18219554c6150c108f2ea302860863954181430432ca98c0a18211b9c86510c108dae4328860847671194430430fb2a8621821875954310c108bce6322a40845d73191520421f3a0c6a90210f5d063548108deeca90a40862d645485204326b1aa429021879926314810c3cc8b18a40861d6458c520431ab24c2290219558e6114810cb2c7300a40845e73197420422eb98cba10211d5d661d08109e2e130e840845f73595420422e39acaa1021179cc65508108bae632a840847575185420431aaa0c2a1021995486150810cd2a4302840845e73d94420422eb9eca210210f9d065cc81087ae832e6408475759873204278b84c3990210f9d0658c81087ae832c640843f74595320421e3a2ca990210f9d0654c81087ae832a640847575185320432aa98c29902199548614c8108f2ea302640866952181320421f3a6ca190210f5d3650c81087ce8328640843d74194320423d380ca19021179cf65104108bae7b28820861e5458c410430eaa2c6208210f9d3650c41087ae9b28620861d6494c310430eb22a6188210f9d3658841087ae9b2c420845e73d96210422eb9ecb108219a54a6088410acae2a9042085657598821042b2baca4108211ddd95208410aceeca90420866776548210423bbaac0108213cdd56008410ce6eab0042086b37458021043583a2c010821b4dcd6008410da0e6b00420845e73992500422eb9cc9280210f9d2639401087ae931ca00843f74586500421e3a2c32802117dcd61940108b8e6b0ca00863554986400422f398ca20021175cc65100108dce4328800846d72194400432aa9cc3180210f9d0650c01087ae8328600846e721943004236b90ca180219954a6188010cceca10c40085e170086200423bb8eca90021179cc65080108bae6328400866565084200423aba8c5880211d5da51840108f2ed28c200863765d91100431bb28c88802195d976344010caeca31a20086946418d1004333b2ec4880211d5d662440109cce53122008667651891004353b20c488021a91906244010d8ec631220086c4631891004370b80c4880219918a5044010ba4e7a0220086e062d01100437031080880216c9d33044010dc0c598220086e0620c1100437031440880213c1d92044010b60e890220085d073481100431db2ec8880218ed946444010cb6cbb1a200865b6518d100434c320c6880219ad976244010cd6ca31220086a8641891004364318c488021b818b61440108f4ed28a20085d27310510042d93a062880213c9da2144010
  | 1 => 0x414431daa0c0a0a219614c6050510cd0a4302828861f5498c414430e2a4c620a2187d516310510c38a8b18828845f76d4c414422ebb6a620a2117dd853105108baec298828864e63d484144326b1ea420a219398c5210510c9ac6290828853475504414434ab1a8220a21c514d4110510e48a4a0882885b070504414432c29cc198a218e153604c510cd0a5b02628863854181314432da98c098a219a148604c51087eedaa0628843d76d50314421fbb0a818a210f5d8540c510c3cc9a98628861d64d4c314430f320a618a2187590530c510c5cc9a90628862d64d483144317320a418a218b590520c510aa8ea9886288695644c4314438a2a26218a21d1149310c510ba0e0988628866852983214431c2a6c090a219614f6048510c70a83024288658531812144335a90c090a21c9d512108510e48a890842887475348421443a229a4210a21179d663d0110c3ea931e808861c5498f404422e3aac7a022187d5163d0110c38a8b1e808845f76d4f404422ebb6a7a022117dd853d01108baec29e808864e63d4b4044326b1ea5a02219398c52d0110c9ac62968088634549874044332294c3a02219914961d01108bce7b2a808845d73d954044236b96caa022117dcd65501108b8e6b2a808846f72595404432a29ec2a02219914b6150110c6ea830a8088654531854044332290c2a02210f9d664cc110878eab26608843f76d53304421ebb6a9982210fdd854cc11087aec2a6608861e64d4f304430eb26a7982218799053cc110c3ac829e608862e64d4b3044316b26a5982218b99052cc110c5ac82966088654539873044332294c3982219914961cc11087ce9b2a608843d74d953044236b96ca982210fdd1654c110878e8b2a608846f72595304431a2a6c2982219914b614c110c68a830a6088657531853044332290c2982219914a61c8110cc8a4b0e408845f73595204422e39aca90221179d76348110c3ea9b1a408845e7518d204430faa0c6902218715063481108bceda9a408845c76d4d204430fb26a690221179d853481108b8ec29a408861f6414d204430e320a6902218dd536148110c68a9b0a408865753d85204432a29ec2902218dd506148110c68a830a408865753185204432a298c29022199d486148110cc8a430a40887185414f10443942a0a588221d214c52c4110e28a829c20887275414a10443922a0a508221d1d4c5284110e88a6294208845e73189540422eb98c4aa0210fdd95415010c3aa8b18a80862d54588540430f322c62a0219398e6215010c9ac7310a80862e64588540432731ac42a0219358d6215010caac7308a808665629845404334b14c02a0210f9d06254c1087ae8312a60843e74d81530421eba6c0a982117dd95314c10c3ac8a98a60864d53588530430eb24c6298218b9926214c10c5ac9310a6
  | 2 => 0xc9a9221535ce64d4910a5ce931ea48852d7498f5244386a1887a92214b9d360d4910a5ae9b06a48854e73d8352442a6b9ec1a922187d526394910c38a931ca48861f5458e524430e2a2c729221879935394910c3ac9a9ca48861e6414e524430eb20a7292218b9935294910c5ac9a94a48864e63d4a5244326b1ea529221879926394910c3ac931ca48861e6458e524430eb22c7292210f9db545491087cec2a2a48861f54d8d524430e2a6c6a922187d506354910c38a831aa48845e76d4d524430fb26a6a92218719353549108bcec29aa48861f6414d524430e320a6a922187d936354910c3ec831aa48861c6418d524431bb26c2a92218d1936154910caec7b0aa48865463d85524432c31ec0a92211bdd95214910a5ee8a90a48852c7454852442a7b9aa429221531cd5214910a5ce9310a48852d7498852442a739cc429221535ce6214910c5ccbaa0a48846d7695052442a739ca829221535ce54149108deecaa0a48854f7355052442a639aa8292218b9945414910c9ccba98a48870f54d4c52443862a6a6292211b5da5314910a5ce9298a48852d7494c5244237bb2a6292214bdd15314910a58e8a98a48864e6514c5244387aa0a629221c31505314910a9ce6320a48854d7319052442b2b88c8292215a5c06414910a5ce8318a48852d7418c52442b2b88c6292215a5c06314910e1a86218a4885667110c52442b2b8886292214bdd16014910a58e8b00a48854f7358052442a639ac0292214bdd11014910a58e8880a48854f7344052442a639a202922117dcd65d09108b8e6b2e848845e73d96424422eb9ecb2122117dcd65909108b8e6b2c848845e73d95424422eb9ecaa1221179cf65109108bae7b28848845f73594424422e39aca21221179cc65109108bae6328848845e7598c424430faa4c6212218715263109108b8eab18848861f5458c424430e2a2c62122117ddb53109108baeda98848845f7614c424422ebb0a6212219398f5210910c9ac7a90848864e631484244326b18a4212218d1526110910cc8a5308848866452584424431c2a4c0212219a14a601091087ce9b2e648843d74d97324421fba2cb992210f1d165cc91087ce9b2c648843d74d96324421fba2cb192210f1d1658c91087ce9b2a648843d74d95324421fba2ca992210f1d1654c9108f6e0b2a648843e74d94324421eba6ca192210fdd1650c910878e8b28648843e74194324421eba0ca192210f9d6640c910878eab20648843f76d50324421ebb6a8192210fdd8540c91087aec2a0648861e64d4c324430eb26a61922187990530c910c3ac8298648862e64d483244316b26a4192218b990520c910c5ac82906488654539843244332294c21922199149610c910cb0a7300648866852980324423c3aac0192218e15260d0510cb0a7b02828866852d81
  | 3 => 0xd2530c210caca6b08610845e7398b544422eb9cc5aa22187d8e63d5110a3ce7316a88851d7398b544428fb9ac1aa221471cd60d5110c3ea931ca88861f5458e5444317aa4c52a2218bd516295110c9cc7314a88864d6398a544432731ac52a2219358d6295110cccc4b0ca88861f64d8d544430fb20c6aa2218bd936255110c9ec7b12a88864c63d895444317b20c4aa22193d8c6255110c98c6312a88865463d855444332316c2aa2219618f6055110cd0c5b02a88843f76550544428fb9aa82a221471cd5415110a5ee4aa0a88852c72550544428f39cc82a221475ce6415110a5ce5320a88852d72990544422f398c22a221175cc6115110c3ac6318a8885357118c544428f398c42a221475cc6215110a6ae2310a88853970188544428f39ec02a221475cf601511087ce9316a68843d7498b53442a7394a9a9a21535ca54d4d10a9ee4aa6a68854c72553534430fb24c9a9a21479d262d4d10a3ae9316a68851f74583534428e3a2c1a9a21879935394d10c3ac9a9ca68862f5498a53443162a4c529a2193d4e6294d10c5ea8b14a68862c5458a5344327a9ac529a218b9926294d10c5ac9314a68862e6458a5344316b22c529a21999896194d1087cedaa2a68843e761515344317aa6c4a9a218b1536254d10c5ea8312a68862c54189534430fb26c6a9a21871936354d10c5ec9b12a68862c64d895344327b1ec4a9a218bd906254d10c58c8312a68864f63189534431a326c2a9a219918b6154d10c70c9b02a68866862d81534422fbb2a629a2147dd15314d10a38e8a98a68854f7254c53442a6392a629a21479d26314d10a3ae9318a68854e7298c53442a6b94c629a210f9d06114d1087ae8308a68861e65d50534422ebb4a829a21539ca5414d10a9ae52a0a68845f7655053442a7b92a829a21531c95414d10c3cca2a0a68861d6419053442aab88c829a21479d06214d10a3ae8310a6885557118853442acb80c429a21479d36014d10a3ae9b00a68851f74440534428e3a22029a211b9cb65d0d108dae5b2e868846f725974344236392cba1a211b9cb6590d108dae5b2c868846f725964344236392cb21a211b9cb6550d108dae5b2a868846f725954344236392caa1a211ddc56550d108f6e0b2a868851e73d51434428f3a6a6a1a211b9cb6510d108dae5b28868846f725944344236392ca21a21475cc5410d10a3ae8298868851e7550c434428e3aa8621a21879954310d10c38caa18868863454984434432a29cc221a211d1d56110d10d2a86b0886884f070584434422f39cc9a9221175ce64d491087ce931ea48843d7498f52442a739ca9a9221535ce54d4910a9ee6aa6a48854c735535244387aa6a7a9221c315353d4910a5ce929ea48852d7494f5244297ba2a7a92214b1d153d4910e1ea829ea48870c5414f52442a739c
  | 4 => 0x2a86a8a821869943181410c338a88c0a086136dc1648c43093ee8b04621863564944310c31ab22a218861365c3640c43093aed320621855575984310c34ab24a21886187591510c430d2ac8a88621855776544310c32bbb2a21886195d91510c430e2cc8a88621865564544310c38ab22a21886185591510c430d32c9300621869a64580310c21fba2ca908610f1d1654843087ce832a421843d74195210c24eba0c6908619318d5248430ac8e2a92421865463545210c2b2392a290861175d7630843093ae831842184d97018c210c333b2a4210861995952108430bc0e0908421861e6450e500c28eba06528061475d03194030c3aa931c801861c6550c400c22ebb4a718061475d2538c0308f2ed29c60185997494e300c2ccba06518061665d0318c0308beeab2260184cc72591300c26a38ac898061275d3604c0309b4eda02601869964101300c2cd3a4a698061369d8434c030ce4c2b06a98843f7655054c430eaa2c62a621879916315310ce4c2b06a78845f7654c53c430eb22a629e21875926314f108dce532a878846d7299543c428e39aa8a1e21471d15350f108dce5b28878846d72d9443c430fb2a8621e21875954310f10d2a86b08878845e7319152c422eb98c8a96210f9d06354b1087ae831aa58846f7654852c422f39ccb21621175ce6590b108bce7b28858845d73d9442c4296b94a821621879516310b10c3aa8b18858843e7499632c421eba4cb196210f9d3650cb1087ae9b28658843e7419432c421eba0ca1962187592530cb10a9ae5298658861d6454c32c430f2a2c620e21875516310710d2ac6a08838861d6494c31c430eb22a618e21a5591310c710cd4a4b00438861e5458f40c430eaa2c7a0621475cc549031087ced2a2818843d76d5040c428eb98a8206218759253cc310c3ac8a9e618851d7414e30c422f3b4a698621175db530c310a3ae8298618867161983548430faa2c72a4210fdd95415210a3ae7320a90867161983538430eb26a729c2117dd95314e10a3ae9318a70846e729954384236b94caa1c21479cf5450e10a3ce9a9a870863754185438432ba98c2a1c211b9c86510e108dae4328870861e6550c438430e32a8621c210f9d263d4a1087ae931ea50846f76548528422f39ecba1421175cf65d0a108bce7b28850845d73d94428421f3a6cb994210f5d365cca1087ce932a650843d74995328421f3a6ca194210f5d3650ca10a3ae72a6830843e76951418428eb9ca8a0c210f5db5410610c3ea8b18830861c5458c418428eba4a798c21179da534c610a3ae929a630845d76d4c318430eb26a618c2187590530c6108eaeda9043084e576d4821842f1386a410c21595db5208610ccaeda90430876270d4821842f1380a410c21475ce5490210a3ae72a0810863654584408428eba4a718421475
  | 5 => 0x85657194821cc2b2b94a210e6159dd52108730acaea90843987265448421cc392aa24210e61781c12108730c3ca8b1e819861d5458f40cc21fbb2a82a4618e5506050e30a3ced2a2871861e76951438c28eb94a8a1c61475c65450e308deeca90a51847671d97428c23ab8ecba146187d9543d0a30c3ecaa1a851858c7250d428c24fba2c11946187595640ca30c3ac8a90651847776544518c237396cba0c611b5cb65d0630c3ecaa1e831861f6550d418c2ca38a86a0c6127dd1608c630c3acab20631861d64544318c21f3a6cb90c610f5d365c863087ce9b2c431843d74d96218c24eba0c690c61275d063086309b2e031843184d873580218c2cdb8287204618759664cc230c3acab26611863965993308c31cb2ac99846199d8b6155130c6ec830aa89865763185544c333b10c2aa261991886155130ce0c3b02a89843f76550544c296392a82a2614d1c55415130c70a8b06869861e6550c434c237bb2a4292614b1d15214930ac8e2a90a49847771594424c23a38aca2126187d516310930c38a8b18849864d63d48424c23bbb2a228a614d1d15114530ac8e4a88a29846f72594414c236392ca20a6187d516310530c38a8b18829865563d44414c21fba2ca10a610f1d1650853087ce8328429843d74194214c22f3acc610a61595c45208530acae4288429856675484214c2b23aa4210a619a1496008530ce0a2b00429861f5458f404c30e2a2c7a0261531c9548c130aa8e2aa4609843f76550540c316aa2c42a0618d5516115030cccc5308a81863664584540c32b31ac22a061999896115030ccac4b08a81854d72152430c2aab88a92186117dd56090c309b6eab04861865b75582430c2cd386a8a1861179d85450c30a9ae42a2861855571151430c24f3b0a8a1861635c85450c30b2ae22a2861851e76151430c30f3b0a8a1861c59c45450c30a3ae22a2861871571151430c28ab88a8a1861479c05450c30e34e02a2861843f76550430c28eb9aa821861a650e6010c30c38c8a1aa41854c7250d520c237bb2a4290618b5915214830ccaa4b08a41847771595420c23a38acaa10611d9c465508308eae232a841861d5418d420c30e32a86a1061631c94350830c98c6a92841870d43549420c34ca18c0a10619a54860508309b6e0b24641849f74582320c316b24a4190618b591520c8309b2e1b20641849d76990320c2a6bacc419061a3592520c830c3ac8a90641868d64548320c2a7bb2a41906193dd9520c830c9ec8a90641870e64548320c326b22a419061c3591520c830c1ac8a90641869964980320c34d322c019061871914354430aa8e2a1aa21847776544510c31ab22a2288619958951144308dee4b2a821846c72595410c237390caa08611b5c86550430c3aa831a821861c6550d410c2ca38a86a08619518d5150430e
  | 6 => 0x14863dbb2a028243561cd501412187ee8b06a610c3c74583530862fbb2a629843875915314c21cb2a6b00a610e1d6498c530871d324c0298438e5926014c21c74c8b00a610e3964580530872d31ac0298439a9896014c21ce4c2b00a610c7a70196430863cb80cb218431edc16550c218f0e0b2a8610c7a70195430863cb80caa1843471d15350c218eaea30a8610e3554185430872aa98c2a1843395c86150c218f4e03288610c7970194430870fb2a8621843875954310c218eaeb3088610ce572984430874aa1ac221843179cf65104218bae7b288210e1e5458c410870eaa2c620843a558d411042187ce9b286210c3d74d94310861f3a0ca188430f5d0650c421c3ac92986210e1d6454c310874ab2262188431d5da5288421b8ce62124210dc57310921086d33a06490843695d03248421ccaebb2a4210ce670d9521087333b6ca90843595d66348421aceeab1a4210da77458d21086d23a2c69084378dc16348421bc0e0b1a4210da67418d21086d2ba0c690843b158c63484219cceda9a4210ce67614d21086d33a0a690843695d05348421bc4e029a4210de17014d2108673bb28690843391d943484219ccec21a4210ce57610d21087c2a188690843595d66048421aceeab024210dc77358121086e239ac09084339dd921d40219c8ec90ca010de070486500861f3a4c7280430f5d263940219c8ec90aa010ec763485500876231a42a8043781c12154021c3ec9b1aa010e1f6418d500870e320c6a8043965c063540219ceec908a010ec6634845008762b1a42280431edd95014021cb2c6a80a010f61215405008697390c72a6614b5c86395330a6ce231ca9985357118e54cc28f398c52a6618b5886295330a3ce630ca9986356118654cc29db82c4aa661479cc6255330c5ac4312a99853b7058554cc28f398c2aa6618d5846155330a5ee4b02a99852c7258154cc29bb8ac0aa6614d1c5605533087eecaa0a9986395498243cc31d2a4c021e618d95261d4b30c6aa930ea5986365458752cc31aaa2c3a9661599c75294b3087aed2a0a59843f7655052cc237bb2a4296614b1c95450b30c72a8302859852d7295042cc30eaa4c621661879516310b30c3aa8b18859843d7599032cc21fbaac8196610f5da540cb3087eecaa0659870e544c832cc3172a4c5a8e618b55262d4730c5ca8b16a39862d5458b51cc2b3396a328e610f5da541473087eecaa0a3984777654451cc29a38aa8a0e618e5506050730a6ae32a0839861d5498c41cc30f2a2c620e6187551631073087aeb320639843f7559031cc21ebb4a818e610fdd9540c730e2ca8988639843e7499721cc21eba4cb90e610f9d2658873087ae932c439843e7419521cc21eba0ca90e618e9536048730c74a8302439843e7499421cc21eba4ca10e61875526308730c3aa8b18439
  | 7 => 0x4282630f1d16214131a5ce431ca818d2d7218e540c68f398c52a0638b5886295031a3ce7b04a818d1c73589540c69a38ac4aa0634edc16255031a70e0b12a818d1e73189540c716b10c4aa063479cf6055031a38e6b02a818d2f72581540c696392c0aa0634d1c5605503187eecaa0a818e3554586430c70fb2a8621863875954310c31c6ca8b088618c3f74582520c61e3a2c1290630f5da541483187eecaa0a418c6f76548520c71d2a4c0290638e5526014831c74a8b00a418e3954580520c734a92c0290631edc165508318f0e0b2a8418d2c72551420c70eaa6c6a1063875506350831c6aa9b0a8418e3554185420c66ab8cc621063879516310831c3aa8b188418e3554987320c71aaa2c3990630f5d6640c83187eeab206418c3d76950320c61fbb2a819063c3951320c831c3aa931c8218c5f7558e410c70eaa2c720863875526310431c3ca8b188218e1d5458c410c71ab2a82208638755260cc4318baed29c6218c757694e310c62f3b6a898863475d6544c431c3ecb2a26218e1f65551310c78a38aa89886387553614c431e2aa9a0a6218d5575105310c70eaa0c0988638dd96544c431c6ecaaa26218f155494d310c6aabae8698863659d0324c43187ee8b14a018c3c7458a500c61ebb4a8280630fdd95414031c5ca9310a018e2d54988500c7172a2c4280638b55162140318f6eca80a018e6962540500c732b14c3aa443179cf60552218bae7b02a910c3f76550548870eaa2c62a443879916315221caac7308a910e65629845488732b14c3a9c430f9d36054e2187ae9b02a710c5f7654c538870eb22a629c43875926314e21c6ac9308a710e6562984538863d384caa1c431e5c26550e21a38e6aa28710d1c7454d438870fb2a8621c43875954310e21d1a86b108710e35541854288746b1a84214439554c614ca21d1ac89906510e1e5458c418870eaa2c620c4387592530c621c3ac8a986310c5e73992508862eb9cc9284430f9d2639422187ae931ca110c7b76540508861fba2c1a9a430f1d160d4d21c38c9b1aa690e2c64d89534871a326c2a9a438ed936054d21c70c9b02a690e3b64181534871c320c0a9a4396d8c6054d21cd6c4302a690e7361181534862fbb2a629a43471d15314d21c3ac8a98a690d587054c534870e39ac829a43875926314d218f4e1b2c8690c7970d96434868eb98a921a43471d15390d21ab0e0a9c8690c7771595434863db82caa1a431e1c16550d218bced29a8690c5c7654d434868e3a2a6a1a43561c15350d218eae3b288690c7b70594434863c382ca21a43179cc6510d218baeda988690d1d7414c434868f3aa8621a43471d54310d21c3ecaa188690e1d6550c434868eb98a9a0a438b15162d0521a3ae62a28290d1d7414f314872629ac598a430fdd1654c521878e8b2a6290d1d7414d3
  | 8 => 0x85350d41a3ce029a86a0cb675185435071b3a8c2a1a831bdd95214941a98e6a90a4a0d6870548525062fb9ac029283171cd6014941c38caa1e64a0f0d43d4b325074aa1ac39928387195434c9418f6eca80a0a0d587354050506b4392a0282834d1c543141418bee6b10a0a0c5c7358850506a7390c929883535c86494c41a3ce8314a620e4d6218a531068f3a6c129883471d16254c41aa8e2b12a620d5b7058953106ac382c4a9883479d06254c41c9ac4312a620d1e74d81531068e3a2c0a988353dc96054c41a98e4b02a620d5471581531062fbb2a6298839554d61d0c41caca6b088620c5f73582521062e39ac129083175da53148418beeca98a420c6f76548521072d29cc0290839654e6014841cb4a6b00a420e59535805210734a92c0290831edc1654c8418f0e0b2a6420e1f6454d321070e322a699083531c9534c841caaa7b0a6420e555318532106a6b94a61908387991530c841c3ac8a986420e1d53983411061ebb4a9208831d5da5490441c3ecb29a8220e1f6554d411078a38aa6a08838754c6050441caecb29a8220e576554d411078b2a2a6a08834d5d643504418bee6b14a020c5c7358a501062ebb4a62808317dd95314041c9ca7310a020e4d53988501072729ac4280839354d62140418f6eca80a020e6962540501072b31ac3aa6630fdd95415331c5aa8b10a998e2e6458854cc72731ac42a663999896115331a5ae42a68798d4d7215243cc61f3b0a8a1e634b5c85450f31b2ae3aa28798c5e7615143cc6a6b90a8a1e63279d85450f31b1ae42a28798d1e7615143cc70f3b0a8a1e63c39c85450f31a3ae42a28798f0d7215143cc686b90a8a1e63c55c45450f31a3ce02a28798c3f7655043cc74aa1ac221e630fdd16094b31878e8b04a598e1c6450d52cc637bb2a4296638b5915214b31c5ac92906598e2d6454832cc70eaa0c6a0e63651c54350731d2ac6a088398e1e6450e50cc63dbb2a0286639558e61d523187eecaa0a918e3554185438c637bb2a4294630f9d8545063187eecaa08318e1e5458c418c70eaa2c620c631edd95014231c5ec8312a898e4f63189544c732316c2aa2639ad8b6055131cd0c5b02a898e3b64181544c72db18c0aa2639ad886055131cd0c4302a898e7361181544c61fbb2a82a2634b1c95415131a70e0aa0a898e3454587434c68f3aec8a1a63479d25450d318bcec2a28698d1e76151434c70f3b0a8a1a63475c85450d31a3ce02a28698cd675185434c72b3a8c2a1a631bdd95214931a58e8a90a498d6870548524c61fba2c0292630f1d16014931c38caa1e8498f0d43d4b424c74aa1ac3a1263871954350931c38a8b1e8298d1c7550f414c6ca38a87a0a63471d54350531c38caa1a8298d947150d414c63dbb2a0282634e1d15014131ad0e4a80a098d547150c504c61fba2c
  | 9 => 0x46009008001b013412430052064062810422425c300244040008110900b0c564319400210704010019800000018104404050104150014000a0100411460000060050000404c010238314a183cd000214000124005050608e4430000c10010403038831831c14830880460470400030c008000000c0001c57410051841400013001410cf1c30970400870400410412400020870820a111e143047080183c0c0021000048800861423420010000c42041830040802870c70010020040420400420000080820420c11422801400c100a0050c20422450a61c00030460c500310404500110034d0400c70000010031400022450410931810400010470471002c70461002411010800000050013860c00010410190450160c028a00010114a1820c64410c800c00204014004518000105200004404310508008204d0800000011c03e30400c208100200a2d200638a05130400620008001814110018211106018220208238029514e10100704004310004a1c00060010430890c40c11002000460c00152400421c310428400408004600318208004508210114108004004000060125c14000001800100210000108801300101c00a1040440400000440013ca0c00070030410c100134430e0042820400810810001410800410030c10060c100038000c04000754b0480c02805401000000c11020cc04200d14138e00218244508690318000200b0c00c21c200b04e00010118600224004604020900208208124004010204304b00a00100004418000200a0011408deeca90a521c77765445190e3dbb2a0284871ddd95114543ac8e4a88a2a1d70705445150e37b92c028a871b1c960145438f6eca80a0a1d70715405050e37b92c2282871b1c961141438baed2a48621e1d75d954310f0f3b6caa1887475c76550c43a3ce1b2a8621d1d759854310e8fbaac2a188763dc96150c43b18e4b0a8621d9b705854310ecc382c2a1887a55846150c43a3aeb3028621d1f755814310ecbb8ac0a1887651c56050c43d32c03028621c9f7650f5110f46a1cc5a8887a350d62d4443acce5a8ca221e1f7650d5110f0e3b286a8887c5dc54354443e28e2a1aa221e1d43d895110f0ea18c0a888727dd943144438eeeca88a221c9f7650f5010f0fbb28728087871d94394043e36e0a1ca021f187050e5010f0ea1ac3280871bdc961940438d8e4b0ca021c9f7650c5010f4aa1cc228087a550d61140438f6eca80a021c5f7654c53d0726a9ac429e83655c75350f4193cec29a87a0d8d7214d43d074aa1ac221e8317dcd6094b418b8e6b04a5a0e1c6350d52d0637bb2a4296839358d5214b41c3cc6a1ca1a0c7b7654050d062fbb2a629c831bdd95214a418f6eca80a120c5f7654c53506a6392a629a83561c15314d41a3cebb1a86a0d1e7614d435070f3b0a6a1a83475c
  | 10 => 0x42000000010b000093c001fa2adc0a80011408fc001432328de8000003066656c044be75c7a9edd505f5d62046a7d70bca420c00000000000000000000027ad9ce8b2f02afc9266e24a99261d0c31a5cbe4000001e303be169bf0000000000001b58002f99d3400000097800000150cf64000000000234750660bc4000000000000000000379a743d81805e05b00000000006e00000000010a181c54c000001814de685925c0000018f52545d400016e6c163dffd940dd8698d08000d86a41c69e1c000b030f25e0d7cffc00000169d60d17c00091e57800306a9ed6a533a990f2ee34f997c624acaaa580000000000000706bc52ab3e6e5998000000000002e7c48c00222c000000000002eb00000020ecb0d35a294d0c9d2b80b1a0d406a5b5af526816056e68e03088012c4d5cec299f700028beb401a0002a081e8001d5c03d9de180ac2b996629656c855199d5640000003185725c9da22da6c4686c7ef8471612212400222219a05cc217204600017d872c0015b09ccfd9c4ed280000010d8588000000c26ea80017ae9246266257780006f8002d203093e50f0f1d84809dbda36c344a12c696d4405be26428287e6532c2d6f465253c001e366a1f2a58e92ca752051fd7d0f763d00003a1c100fd2bc994001c480014fa486ab1cd447400039a5f86cd6bf0789d82417de62cc009ed2c48bc00000231cf55766441d099ec0012e69b8000000000000871cbc00000284c0001b86829f5c28801d24942da01900024f8000002a2d1c865e8d9e8c000000a4ad2e9a22530399fae0d2ba8e40009a1b1cc400025a4000055e6c0022a8002e38d62dd5234002d18058f012199b67c4002730002b5850921c00d0057cdaa9058fc4bd8fe2cf80eea4d40c0a484e939184d64fcecea62989d34e16e165b3238677c8b20f16a2eddda5a962117940020100000020dc0000000000027700013b95dc8caf2562c695a49b88001916b2c000e7edac001762c24ec0000a7ebd400000309000000000146c000000f60002f122087dc00312e5b0525952398002cb8001148efcb79226bbe8feb240012e8335550002304ef055d0a43b8000001861e5edccd3c00000004631000204800298269ea88002dc9c70002970000002fc000005838c01003cc6c80010a20000c000808d0d700000720601a14a38c0851c00006c1159401901002052f3418500014008200900e05d0ce3640893405c215125736b1651870441850c30032070010402820063c734804400000360004c08824e00414f00000b28050b0800421c764030e08b68004000601704aa0700514200700a1800040c404100034c018e00045001080081bc41c11140820c800114008a0001410011c93402828c10c5282f0018118b10260e04a30574204010230310230400c04000e34a34100c0400014d5132
  | 11 => 0x24a47c741324186b50001b469e9b7c920001ff0fba888000000000002dde1d4001908002324d22cd5b6e6ca1ec92c001c3ccf5d9c002d6593800087cc7d79800000000030c0013a0000002e4174c0013b259608a88c0000006c8f48000001a9000000157cc94bcc002efc62c5f4eae0ce995f1cc691bcb16f7dd65c9c7364547b8cb42da0eab2012474ed6d3c4b4562849a1900026dc001cc0000fd1b70149856f60b21dc00000000000019a29580000000015aacd990584d115cd00016a941182c9b8000000af2f6eaf400000000000000000204277ad891e1d82c4eaa6f4c0023b8003118b5c000000ca4000000002a7a556d05158d49fd42d1e4f04daf22d645c0000026080000000c400313c000000000000c5d821737104003080000c9820a0180c936556a638e104340906326cd28f1152dd70c1cda1000000243c138000065d45ad5a8cce69a85198fc000dc086839c228001144000000001ef400000000196697ac76c093d4f787925a971c972a9d78d23a279139fcdbd4634d2945d0c116d65da35a696e5bfe60303d4700011a0000a20654ac58d0b416541dee6573c074d3859cc9e2827ee2f8000000001ddcedc614d88899a009aa539a2a001772b7a4daa53098e283dd062c62839a09c311d00024b243000094db20afca8c5459b2e95ab091603c002d5a6b4d5e4bae28785970001f180bf02e091512102408000000002500c12050000000000001a3d28800000000000000180800159de880015b56513a6899c8eac9b830c8a966d06e65257bd247076e8198800123c002389355028db2a68002fc94761551355540021f80023084f9170024000000169438002144002782065cb80016150fa7f1f84000854000000000002989ce22b000000188cbac0003f4002d9c00139af40000000001cfc000ae6ef4189f58000002bfc00294a15c000000002a8c0000015900012400480000011ea188a60001aeec5e5c21b5b94000000540001f98002c44a456b6b7c6f4002de280933db5c96d67c7f86e82b305c2a58b85e8197002a5d6d9ce9596378000dd6d989af0107a40000000000000000000011740027e4dfc708cf8001cb58294f4000000001d0c002d458ed7840021a9c391085a6314001a40001e11d84a9ef3c0000008dc47d8e40028c6df16e22d0ad68de67825ec70001d3000296ee500016004c9248b6b02a8d0002a9281e7bc000000f31374000ed4ea2c380007226ad3faed6835935e1680e029fec001868b90000ba4002e4da815d66bc000000c540017a40017b23c0001b8c000000000a366800000002c829c95d3d00014417c8000000b48002cc292800000143670de1ac342a0844796cacc8a06de7c0f1954828e153440000016803fc000000310002832865501c940014900011328f80001b0df40012628cc000000002b1
  | 12 => 0xd2eb95e0e8d1d8002a7c0e8000000166e15d3926eb8990000261a99d2640009f000000227e238000000000000fbc451adc280fc9000000d7000000000000000076d484000000002d5c849dd80002f80000001bc001850a558b000038e690001b04000002a82a841ec0013d95720a267ea00485221d79b41084159396a61314a091b9dba375890000000d1522d5280008401a8a7b06df540024a2e60002560bf80025d4e1a6346fe0f407c05eeadfb4a822853c1c18e9ce68cfd12ab11bb1c505d8f38641bb9ba4c38000c18cc6528a38e530d9334000000002650000dae8967587a052cf84000618000cb8cbd09c00143e3810b9671b698bc0000003661f1ab5a64002a5515656a6880006a85800000028050a8002021074bd603697c002d0c000000001fe8c28ce077c000c34e782d4001361f38000000776272c9a4fe902081589f0c9de5f31382146596780da058002d10610002ec0000864000e046a0000000000250040226f2ac497887617e1d7c2e00000000028225a033c002cf28a260c000002e8d6f2844408f7eee0eda054000dc8000001a2110e93504c0000025f4b70002a667b4f1673abf8b2edb0000002d7c4304b40009c9c3541c002f7066e884b88b6c908000086f1c00043b0200000000014e03a995e08538dd74000001f80002cb1c6c00179e93160b1500618817fa675a2587d308001751eb61bae05406f1400259c174000ab013000315c3b03e16758070a59d049cb124f00029c1f8d758504222fc5ba9e48000c621a292035000000000035837211d94879cac9a0e1e09e47da66c7316b14998fa421df50bd7fc6ee0155ce4e8000002ae8002f2c934002a28fa90f4000cd037c000002448002d50000000002461dc9c015caa201ca7f400290c5940011800022a00014b87122c00006000023d40000000008d4000002024000000000000000000fe4001f740000027c1371ea80022cc0015a223127d2f4001fe40029e5d726e80001f800000286000285dac40000000029d665b1300015ba2e00d4000738bb89e948d3ed190000000001be400000185ce5c000000ec400000000078dcaa3de91056af230d5b7a57ce650c800067800012197c000f10f0c0000019799aa1280002aa8ab036684874410bca7aaf5d754532abc000000001d2d0529dabdaf1908a6b272c32e1511c00000027f90911113f6368002e78000000002942db5aad58c000000aa604e160020a9a335e767018a8cad465f3d9f47c40000007bc0008c4000000c14000001b74002c20000000001b3ceb8000ee41ae534c0ab30001d68000001c14f58f440012fc00186ddf2b5400000151800130444c8a40027a4000001c98002d1710c3c8f08002c3c811a84000000000000000002d74000000001e9cf80cf22e6d548300004955c42bd030c4c1da33163246c
  | 13 => 0x4b31b38002c1400000000087a49e76a10c000000000000f8c6480000000005eef08f42cdd06e1086f0000002ec40000000000f9e84e60001d28b940016b8001f00000000000002a75969ff40141447feb1e9040000004b8000000000abca30b980020d0549605eb80000016d0000000002c9f01e599bc8001c58001ebc000001644001054c80002e24944000001f7c0008ac002ba00011b4902e3c000000002c580011b247095000274d04067ca90001984001e54e7000042000172afec001b240010218c9fb16683ac05176901ceb62be3c5e24001780fb26eedfc0000007c0590d0081da883d1840000000af4510001cf5f040951181359fc86c001c2d6ac764320001c0c000002bb1696ae1be8010000ee1a98000000000000001a7207d13e734000000d5554468897d611ec21acb24c067a0a6da60ba86c15e6f8814e09e8acf4dc859e47726497409b0adc7b56357e4002d1e7480000008b5014001a55deab380000022000025d00000000b8001f6000000069c2acbe0adaaf00000001c00c000132c00026eb29579d5096544c001e508052d9dec0000011f51cd0d214c0026f2522bc2558cccb4e2f293c0e656e644002fe80013fdba0002bd131a02c000448000001210af8002d918a14c591af90001afd7190484c4002e84a26f7aa1a4380005a8664000441839e97121705db68d6d3a40c66aac282c001ae422e28a13e1859441d553d7e8102e6c14245a7528163cca2cd24d993685fd079cdc5c8000c85d8e5b83428508e0905c40000000001acc9fcd30000002710acc098001d19b195322e90828c0a01ed0d6d6885624a5a789be590002104e90f88955d5a5ac000628000360000a2899000000023deeabb67e857d0e8000e540025cc0006d083ac30998000178000000000000bf000000086081400000000200da6c00045e5710aecccd4eff80000003e8000002faeb754d2d0a04434880c000000aa00006a6bb8a182eb14000000213400191c00275411538975d2cb0400017f4e2c0019c69cc4c285483d5e9e927750b5069409846f58c3c36c1c4e3634128000000109802ee0000296114edd0002390fc20e00000018b51acda8000000b7e0b67b8000000000000789f4c000f3e984355ab80000003800025fe79400206264e6994455a4bd000229c00215aad5ad80017300028f238f0e65514619da7b1198002ef9bb712a8a683ed266662a40004da19d7a09588d10febe9daea3d920e4882f052416fcc34cd50d7635276e0ae24099ea7027166ee72ab9d490c4a1c00000000149de6000000251c0000001113aece1e7046e8b4002611f12ca1ecc00198247acc8000002444000002d00000000000000002504dd0e0ddb0001c81c75d0000136f072dd8000e9ab4670800000208c0300000030d1abca5afde840a0cd2d98d4785c1584e
  | 14 => 0x80b009f794b00019d40004e9521cf80004a51947d6b693796c4675639ed59320c4dde0a4000ef400051d7a800249008c002ff1c446da111b926f6ba4001658000bb0001fca8126d5c20b61b54e6e7843c40006baf8185a879af800013c001496da4000211e98e01352b48501458000002a1400036abc82755f8a516840026964187ac3312853f190d2d7055832630beeb668b8000ba129c000cdc000000001de27dc0012500000000030f919dfbcd6b0b8558000566b340000894e4000c48000feacc511c1e2149a04002c6d00e0da068002848000eca073159e3d7b902c0e05a00a08b8fa0001a1c00000000025644c0026fc90c3f8002c1a86c06ecf53846d400060d5f4001488002564206464000cb02680000003c05c5f2618c00168c001f0a0a870c0010de4d019e3200000006212f0001ee400142e6a80de89c000d90b525c66f9d91575b0d20e006358151e5adea450919393030001ca45e6eca91f0cebdd91314e25893abeee19666b01f510642eebc6172260ce800263d2a1a7c000002c8c001e00002f74000a16fb80013027ce488000000001b840019a570800112e3da51afd21c9c54002945106ef1725b2c000002dc0d3546a9c4000b098cc00074a6b9cca28d4fd258e88a711f000048aa949f6ed80021d98100023e956ea1ef9c0ced72ea00360b0859d6d5ac0ae1f6cb4001c08cd8782e9d873112acc5cd61e575c62a6d451cb2346b6c0030e1d882cc61e7db0e85f0c1cb34480000001878a3c719278000a680029fc60af05a596c242445954abe0c6e3e18ac0025809c6c962dcd1d3480030a81080006b239e9698027922c92a60fada8000bfc278dc58a679a140e247f189aaaaab45351f800279c000490514a892e18e80023b000072ae9843ef8ddd0002a452b2740988000000002e91eee39537c001008000ca87980000030c2360000002f0c002e080000000000028ee9ac000000002956870ecd15ef34029f66ac4001dcd4d4ca2ebebf0e4e5864c840ed80969b984e233a365425fe29b4129e6400004ec9315420cc0dfc6d4c00298df40002b614d80000000003000003160782b48e45b9ac80008a93c91d6ad9095e06fe42304eeee68191ed1a485ef5678e01d961100259c2400042caa929a71c706669e6964e882df458cc8ee6b10308ab4c002e2cb8630d024000001f910d5f21035fa5b4d895188bf435c0007540002f2411230292dbc00018d9769f00000014bc002eecb800000027180014c0000081fdab5c00075cc92a323f000294c000000001200e463180030feee907dda800000000028c0003f0000000000000000001f34f5c000000001011faeaa135d216fa65bc0025d944a3e4ad18d80000000000000000000000001b4000cc0b5ab1a0bae540028740000000025400000000001e4172d8c0000000000b2f9
  | 15 => 0x1c2f59e0cd4ff1864b1d4a2dfab92e5c94b149a4c520000002e1c0019580012914c8982d952288a11680000000000029dd991a528f620ce3c0028680002640000000011240000000008f4396614000000002fa00000000000001f5b105540f4000328bbe5ddb00005b3705b025d554000030a0604884758000000f351dcc2d7914b44a000304a61e17a22a234001328002d31e38b2a7285adcdab871353e03393a91e54207240007f547d581bc0db43a5e09ae800105d2f9b28002c78a5e9d2e8afd800000295c000001b9c000d80de265eba98e0cc80003040000030c6c0cc504e51c6b71ef2f6a428000db8000000dce174000000002ae4000000c66f39efc5f8001fd1ff85755be7e1d040025482b98848ec00000000071c9faaaeb044fd4a4001c78078374000fa40025e9d94578fd5d20001834e944a8beb08e09a4c6d4a999ac1d60c78f2400132200ad78003061a3850c000000002be6a11f4863811dead6e80000003e63caca588ae48fde2991780000000008c10e000103c00000089400024edee8e8cecf6d0e6482c007b0000002f46b940012a8002219bddd103d400000235ee45039619c05071bd1e82c1194cda5a159c8118000000a6691aa06789541f957d7144000000dbd6240000017f152e952dba37c0011a94140024cc1999bab0a204c584dc5859bdd4c00250931c002370386ced74983deb14299ae33dea4888038824e5a269276faa1192edce56913bdca1fc0ef832431e0c9d1e622468465d143cd59aa482600014ae5ec10dc900000008212c00025100000017c2f509840000000000000000000000026a43b4ebddfc000ea4e400018f000000038864d4194a8e824c29b2d852d2d6266000000000088d55db6076815e762b9e1e8fedefa0e6c647ccf9e038000002f48000002c804b2ce66d8f044540016ee7261c2c55d3c0000025e40030b00000000000000000000014ec000001455b490ec9a4d40390ff4000eeac4000000212c245c88002b0c0000015c2bf4b380019f0aba4b42880005b40000000000021c4000001f2c001ee00028c80021b08da9e0eb09d4dec4f0b6400029400000000089d5fc0000016cc0009280000027159e800000154c001a45d98644000f95f300022b8000ae0000000000001fb9330000001a300016de3540000027d0bc1cf08e8c44002a9b0454e8002348000d100000000027fdb1400118f0858c2670000000000000f729c8912afaad0932d415d992e138b541f2eccb05fdebad77607555a130000000000e38da0c7242e8253102c22ad712aeefb0d8cb9c000a84834218000000e22974000e09c64000b8c000000a040009e1ea1ec44730ae7054f09c0744f1a9160bc0000003ec00000073c8f84cc002cd0f900000000000029a5aa40011200000008180030b4001e2a90a3a02ddb50960
  | 16 => 0x1eda4f4000000ff908ebce720ae8d070185d000217c000001700002dc400059800180c000000d440020fc002891f68000002cfd3dd4dc0000007d176c00028400089193d3801a5dd40004000024e0aac670000000f50001f45dbee328e1bf89b6e20002a362c7125e7ae588f1928fac0097ec5bd81821dae000229000000148000000042973800000000130e604000c74d5939d3e98dc5dd6493cd6fe73c0002e4002fe1824d1810441d271e400b6de44ac000001cc4f68001538bb5640ea98c4f29a9ce30002fb5caeb8c4f550a55e58a4adf9ef315d234e1150ccf22d369f91640024bc0017b6f6652c4d06b64016f92b5e20001745dfa7ca9bd2955edad232c8520940000000012af10a7442c6494446eb5151714001fa9bcda2c1d0df1a187c88cecbdaa0e1cd953b4690000fb4bdd16047853e435b64001534000000000000000000001e44538ab5f89044d9c000002498700a4cd78018eed560dfac887ec0012cde2ea3a3f80d07e8aee2b520934177decaed1c1c98c2fdb09d419c01fd96e3aa2754cc7795f2c1c23a802764975f6d72d01969a301ccd24cb76c2aa0ec86c507e0b3ee76e1247441ad699964
  | _ => 0
def gbK3 : Nat → Nat
  | 0 => 0x6c34669071393f5a65250d1d14120520632b955687008b7a763c7e0e1a932a5f19824255086e0c744e2d815378948a45114936300b4b58263b7354467d17093152184a443770067f640003976250592402578f6a001c6d4c803588910741000001273d7247000400338d5e1e005d29000083288960135c007c005b00008e00003e8c0043002e7500324d000000402f16860096002300850a006f3a00223884001f10007b680f00151b00612c922148120d2042400e8216000001074101240a0063402d293e00080081008002042015e090820e00104000018790f825c76550c43a84825846150c43a90805846150c43a90815806050c43c0d43dc96194043a48805886254c41a1581991530c841c16765c45450f31d06725c45450f31a28805886255031a0d829516310831a0d86951320c831915859d0324c431c19641c15314d21a1581d954310d2181c875954310d21a18805954310d21a0d8315162d0521a0d8414d62cc521a848458c6348421c857458c6348421ac08058c63484218e0805d84348421a848650c4348421c857650c4348421cc0631c12154021e41634855014021a0d829516310b30a0d86951320cb30a15819516310730a1586951310c730d22541c12108730a1581d9543d0a30a0d82d9543d0630d06725c45450c30d05725c45450c30c1a769c05450c30a15811954350830a888250c6050830e09435486050830a0d821954350430a908150c6050430e11435446050430a0d8418d5248430a158418d5148430a9081590404c030a0d82d954310f10a0d829516310b10c0d645ca530cb10a0d821954310e10a15839516110210a158494d610c210c15635c46315110c15645c46414d10a148550d6110d10c147550d6110d10c91431c16110d10d05435c44314910960805c44314910c147558d4110510a158614d4110510e05631494110510c91631c14110510d10531c14110510d20521c14110510c1475591310c510a1586151310c510e0564149310c510c91641c1310c510d10541c1310c510d40521c1310c510c90741cd6008410aa0845c06244010ac0835c06244010cc27318b4044010ca27418b3044010
  | _ => 0
def gbK2 : Nat → Nat
  | 0 => 0x16e000c5800e08818320800001014a9082e205d08058c63484218424c2eca188690843480905d94310d210868212aa18e0b08868864050c805c44314910a08cb0a63828220a21c016314870504414428232c2a0e09886288700590521c1310c510
  | _ => 0
def gbN (k : Nat) : Nat :=
  match k with
  | 8 => 1
  | 7 => 22
  | 6 => 930
  | 5 => 4011
  | 4 => 1580
  | 3 => 76
  | 2 => 9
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
  | 6 => packedAt gbK6 (28105+((h/599+packedAt gbK6 (25110+(h % 599)*5) 5) % 4344)*11) 11
  | 5 => packedAt gbK5 (168246+((h/2638+packedAt gbK5 (152418+(h % 2638)*6) 6) % 12563)*13) 13
  | 4 => packedAt gbK4 (83570+((h/1025+packedAt gbK4 (77420+(h % 1025)*6) 6) % 4246)*12) 12
  | 3 => packedAt gbK3 (4896+((h/48+packedAt gbK3 (4560+(h % 48)*7) 7) % 175)*8) 8
  | 2 => packedAt gbK2 (654+((h/5+packedAt gbK2 (639+(h % 5)*3) 3) % 24)*5) 5
  | _ => 0
def gbPos : Nat → Bits
  | 0 => 0xe03ffffc07fffff03fffff83fff07ff3e3f1ff
  | 1 => 0xffc07ffff80fffffc0fc1ffc3fff87fd1c7e3f
  | 2 => 0xffff80fffff01fffff001fffc3fff87e1f8fc7
  | 3 => 0xffffffe03fffffe00003ffff8fe00ff8
  | 4 => 0xffffff000000003ffffffffffc00000ffff000
  | _ => 0
def gbNeg : Nat → Bits
  | 0 => 0x29850a04712244800b2c258044b0089061b0db
  | 1 => 0x4293144890e48912c0550aa4295485250c562d
  | 2 => 0x850a26912241d2255502134a8269504a168b46
  | 3 => 0x162c58e2448903b9a69b4062238e660fa00db0
  | 4 => 0x183060c3870e1c3e38e39c73300c440fdb6000
  | _ => 0
def gbAtlas : Atlas := ⟨8,rawDecor 31 gbPos gbNeg, 0xeae8e880eae8e880eae8e880eae8e880eae8e880eae8e880eae8e880eae8e880eae8e880eae8e880eae8e880eae8e880eae8e880eae8e880eae8e880eae8e880, gbN, gbR, (fun _ _ => 0), gbI⟩
end PEqualNP.Outside.L_meta_89754
namespace PEqualNP.Outside.L_meta_89754
open PEqualNP.Outside.L_meta_89754.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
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
theorem bgb_6_928 : Interval gbAtlas 6 928 2 := block_range (n:=2) (by decide +kernel)
theorem allgb_6 : Interval gbAtlas 6 0 930 := (concat (concat (concat (concat bgb_6_0 (concat bgb_6_32 bgb_6_64)) (concat (concat bgb_6_96 bgb_6_128) (concat bgb_6_160 bgb_6_192))) (concat (concat (concat bgb_6_224 bgb_6_256) (concat bgb_6_288 bgb_6_320)) (concat (concat bgb_6_352 bgb_6_384) (concat bgb_6_416 bgb_6_448)))) (concat (concat (concat bgb_6_480 (concat bgb_6_512 bgb_6_544)) (concat (concat bgb_6_576 bgb_6_608) (concat bgb_6_640 bgb_6_672))) (concat (concat (concat bgb_6_704 bgb_6_736) (concat bgb_6_768 bgb_6_800)) (concat (concat bgb_6_832 bgb_6_864) (concat bgb_6_896 bgb_6_928)))))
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
theorem bgb_5_4000 : Interval gbAtlas 5 4000 11 := block_range (n:=11) (by decide +kernel)
theorem allgb_5 : Interval gbAtlas 5 0 4011 := (concat (concat (concat (concat (concat (concat bgb_5_0 (concat bgb_5_32 bgb_5_64)) (concat (concat bgb_5_96 bgb_5_128) (concat bgb_5_160 bgb_5_192))) (concat (concat (concat bgb_5_224 bgb_5_256) (concat bgb_5_288 bgb_5_320)) (concat (concat bgb_5_352 bgb_5_384) (concat bgb_5_416 bgb_5_448)))) (concat (concat (concat (concat bgb_5_480 bgb_5_512) (concat bgb_5_544 bgb_5_576)) (concat (concat bgb_5_608 bgb_5_640) (concat bgb_5_672 bgb_5_704))) (concat (concat (concat bgb_5_736 bgb_5_768) (concat bgb_5_800 bgb_5_832)) (concat (concat bgb_5_864 bgb_5_896) (concat bgb_5_928 bgb_5_960))))) (concat (concat (concat (concat (concat bgb_5_992 bgb_5_1024) (concat bgb_5_1056 bgb_5_1088)) (concat (concat bgb_5_1120 bgb_5_1152) (concat bgb_5_1184 bgb_5_1216))) (concat (concat (concat bgb_5_1248 bgb_5_1280) (concat bgb_5_1312 bgb_5_1344)) (concat (concat bgb_5_1376 bgb_5_1408) (concat bgb_5_1440 bgb_5_1472)))) (concat (concat (concat (concat bgb_5_1504 bgb_5_1536) (concat bgb_5_1568 bgb_5_1600)) (concat (concat bgb_5_1632 bgb_5_1664) (concat bgb_5_1696 bgb_5_1728))) (concat (concat (concat bgb_5_1760 bgb_5_1792) (concat bgb_5_1824 bgb_5_1856)) (concat (concat bgb_5_1888 bgb_5_1920) (concat bgb_5_1952 bgb_5_1984)))))) (concat (concat (concat (concat (concat bgb_5_2016 (concat bgb_5_2048 bgb_5_2080)) (concat (concat bgb_5_2112 bgb_5_2144) (concat bgb_5_2176 bgb_5_2208))) (concat (concat (concat bgb_5_2240 bgb_5_2272) (concat bgb_5_2304 bgb_5_2336)) (concat (concat bgb_5_2368 bgb_5_2400) (concat bgb_5_2432 bgb_5_2464)))) (concat (concat (concat (concat bgb_5_2496 bgb_5_2528) (concat bgb_5_2560 bgb_5_2592)) (concat (concat bgb_5_2624 bgb_5_2656) (concat bgb_5_2688 bgb_5_2720))) (concat (concat (concat bgb_5_2752 bgb_5_2784) (concat bgb_5_2816 bgb_5_2848)) (concat (concat bgb_5_2880 bgb_5_2912) (concat bgb_5_2944 bgb_5_2976))))) (concat (concat (concat (concat (concat bgb_5_3008 bgb_5_3040) (concat bgb_5_3072 bgb_5_3104)) (concat (concat bgb_5_3136 bgb_5_3168) (concat bgb_5_3200 bgb_5_3232))) (concat (concat (concat bgb_5_3264 bgb_5_3296) (concat bgb_5_3328 bgb_5_3360)) (concat (concat bgb_5_3392 bgb_5_3424) (concat bgb_5_3456 bgb_5_3488)))) (concat (concat (concat (concat bgb_5_3520 bgb_5_3552) (concat bgb_5_3584 bgb_5_3616)) (concat (concat bgb_5_3648 bgb_5_3680) (concat bgb_5_3712 bgb_5_3744))) (concat (concat (concat bgb_5_3776 bgb_5_3808) (concat bgb_5_3840 bgb_5_3872)) (concat (concat bgb_5_3904 bgb_5_3936) (concat bgb_5_3968 bgb_5_4000)))))))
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
theorem bgb_4_1568 : Interval gbAtlas 4 1568 12 := block_range (n:=12) (by decide +kernel)
theorem allgb_4 : Interval gbAtlas 4 0 1580 := (concat (concat (concat (concat (concat bgb_4_0 (concat bgb_4_32 bgb_4_64)) (concat bgb_4_96 (concat bgb_4_128 bgb_4_160))) (concat (concat bgb_4_192 (concat bgb_4_224 bgb_4_256)) (concat bgb_4_288 (concat bgb_4_320 bgb_4_352)))) (concat (concat (concat bgb_4_384 (concat bgb_4_416 bgb_4_448)) (concat bgb_4_480 (concat bgb_4_512 bgb_4_544))) (concat (concat bgb_4_576 (concat bgb_4_608 bgb_4_640)) (concat (concat bgb_4_672 bgb_4_704) (concat bgb_4_736 bgb_4_768))))) (concat (concat (concat (concat bgb_4_800 (concat bgb_4_832 bgb_4_864)) (concat bgb_4_896 (concat bgb_4_928 bgb_4_960))) (concat (concat bgb_4_992 (concat bgb_4_1024 bgb_4_1056)) (concat bgb_4_1088 (concat bgb_4_1120 bgb_4_1152)))) (concat (concat (concat bgb_4_1184 (concat bgb_4_1216 bgb_4_1248)) (concat bgb_4_1280 (concat bgb_4_1312 bgb_4_1344))) (concat (concat bgb_4_1376 (concat bgb_4_1408 bgb_4_1440)) (concat (concat bgb_4_1472 bgb_4_1504) (concat bgb_4_1536 bgb_4_1568))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_0 : Interval gbAtlas 3 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_32 : Interval gbAtlas 3 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_64 : Interval gbAtlas 3 64 12 := block_range (n:=12) (by decide +kernel)
theorem allgb_3 : Interval gbAtlas 3 0 76 := (concat bgb_3_0 (concat bgb_3_32 bgb_3_64))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_2_0 : Interval gbAtlas 2 0 9 := block_range (n:=9) (by decide +kernel)
theorem allgb_2 : Interval gbAtlas 2 0 9 := bgb_2_0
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
def fullRoots : List Sig := [inputs.getD 0 zero,inputs.getD 1 zero,inputs.getD 2 zero,inputs.getD 3 zero,inputs.getD 4 zero,inputs.getD 5 zero]
def fullWord : Sig := 0xeae8e880ea88e800eae8e880ea88e800eae8e880ea88e800eae8e880ea88e800eae8e880ea88e800eae8e880ea88e800eae8e880ea88e800eae8e880ea88e800
theorem fullBound (certgb : Complete gbAtlas) : Lower true fullRoots fullWord 10 := by
  have low := boundgb certgb
  have lift := lift_ok (u:=true) (ms:=fixRows 0 32) (raw:=fullRoots) (T:=fullWord) (xs:=[(inputs.getD 5 zero,7,39)]) (by decide +kernel) (proper_of _ (by decide +kernel)) (proper_of _ (by decide +kernel)) low
  have hc : ((([(inputs.getD 5 zero,7,39)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card) = 1 := by decide +kernel
  rw [hc] at lift
  exact lift
def posted (x : Fin 6 → Bool) : Bool := Nat.testBit (3941132416 * 2 ^ 32 + 3934840832) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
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
  unfold PEqualNP.Outside.L_meta_89754.Model.Repr at out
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

def mono : List Gate := [⟨.and,[2,3]⟩,⟨.and,[2,5]⟩,⟨.or,[0,7]⟩,⟨.or,[7,3]⟩,⟨.and,[0,9]⟩,⟨.and,[10,1]⟩,⟨.or,[11,6]⟩,⟨.or,[10,1]⟩,⟨.and,[8,4]⟩,⟨.or,[12,14]⟩,⟨.and,[13,15]⟩]
theorem monoShape : ∀ g ∈ mono, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [mono, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem monoEval : ∀ x, Circuit.eval ⟨mono,16⟩ (List.ofFn x) = posted x := by decide +kernel
theorem solve (low : Lower true fullRoots fullWord 10) : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132416 * 2 ^ 32 + 3934840832) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132416 * 2 ^ 32 + 3934840832) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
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
end PEqualNP.Outside.L_meta_89754

open PEqualNP.Outside.L_meta_89754 in
theorem PEqualNP.Outside.L_meta_89754 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132416 * 2 ^ 32 + 3934840832) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132416 * 2 ^ 32 + 3934840832) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  solve (fullBound allgb)

