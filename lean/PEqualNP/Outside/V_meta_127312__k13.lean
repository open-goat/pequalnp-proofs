import Mathlib.Data.List.Forall2
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127312__k13
open PEqualNP.CircuitLowerBounds
abbrev P : Nat := 31
abbrev Sig := BitVec (2*P)
def zero : Sig := 0
def one : Sig := BitVec.allOnes (2*P)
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

def bit (i : Fin (2*P)) (a : Sig) : Bool := a.getLsbD i.val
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
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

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

private lemma extract {u target} (gs : List Gate) (w : List Sig)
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
  simp only [b_read]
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

abbrev Row := Fin (2*P)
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

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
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

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def readInputs {n : Nat} (raw : List Sig) (r : Row) (i : Fin n) : Bool :=
  bit r (raw.getD i.val zero)

theorem countFromTable {n bound : Nat} {raw : List Sig} {word : Sig}
    {f : (Fin n → Bool) → Bool}
    (rawList : List.ofFn (fun i : Fin n => raw.getD i.val zero) = raw)
    (plainRaw : raw.all plainWord = true)
    (plainGoal : bit 0 word = false)
    (properGoal : proper word)
    (table : ∀ r, f (readInputs raw r) = bit r word)
    (low : Lower true raw word bound)
    (gs : List Gate) (o : Nat)
    (legal : ∀ g ∈ gs,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heval : ∀ x, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = f x) :
    bound ≤ gs.countP (fun g => !isNot g) := by
  have encoded : (execute gs raw).getD o zero = word := by
    apply bit_ext
    intro r
    have bits : List.ofFn (readInputs (n := n) raw r) = raw.map (bit r) := by
      calc
        _ = (List.ofFn (fun i : Fin n => raw.getD i.val zero)).map (bit r) := by
          rw [List.map_ofFn]
          rfl
        _ = raw.map (bit r) := by rw [rawList]
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), ← bits]
    exact (heval (readInputs raw r)).trans (table r)
  have result := get_rep (u := true) (execute gs raw) o
  rw [encoded] at result
  unfold Repr at result
  rw [nrm_id plainGoal] at result
  obtain ⟨k, S, hk, run, roots⟩ := extract (u := true) gs raw legal (by simp) properGoal
    (result.resolve_right (fun h => h properGoal))
  rw [nrm_map plainRaw] at roots
  have asList := list_run run S.toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  have supplies : supply true (raw.map observe) (S.toList.map observe) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact Or.inl (List.mem_map_of_mem (roots a (Finset.mem_toList.mp ha)))
  obtain ⟨q, bank, reach, hit, le⟩ := contraction (observe_proper properGoal) asList
    (raw.map observe) Reach.start supplies
  have hbound := low q bank reach hit
  omega

abbrev word (n : Nat) := BitVec.ofNat (2*P) n
end PEqualNP.Outside.V_meta_127312__k13

namespace PEqualNP.Outside.V_meta_127312__k13

abbrev Half := Fin P
def pairMask : Nat := 2^P - 1

def downCut (a : Sig) : Nat := a.toNat &&& (pairMask ^^^ (a.toNat >>> P)) &&& pairMask
def upCut (a : Sig) : Nat := (pairMask ^^^ a.toNat) &&& (a.toNat >>> P) &&& pairMask
def anyCut (a : Sig) : Nat := (a.toNat ^^^ (a.toNat >>> P)) &&& pairMask

def lowRow (i : Half) : Fin (2*P) := ⟨i, by have := i.isLt; omega⟩
def highRow (i : Half) : Fin (2*P) := ⟨i.val + P, by have := i.isLt; omega⟩

theorem mask_bit (r : Nat) : pairMask.testBit r = decide (r < P) := by
  simp [pairMask, Nat.testBit_two_pow_sub_one]

theorem anyCut_bit (a : Sig) (r : Nat) :
    (anyCut a).testBit r =
    ((a.getLsbD r ^^ a.getLsbD (r+P)) && decide (r < P)) := by
  simp [anyCut, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, mask_bit,
    BitVec.testBit_toNat, Nat.add_comm]

theorem downCut_bit (a : Sig) (r : Nat) :
    (downCut a).testBit r =
    (a.getLsbD r && !a.getLsbD (r+P) && decide (r < P)) := by
  simp only [downCut, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
    BitVec.testBit_toNat, mask_bit, Nat.add_comm P r]
  by_cases h : r < P <;>
    cases a.getLsbD r <;> cases a.getLsbD (r+P) <;> simp [h]

theorem upCut_bit (a : Sig) (r : Nat) :
    (upCut a).testBit r =
    (!a.getLsbD r && a.getLsbD (r+P) && decide (r < P)) := by
  simp only [upCut, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
    BitVec.testBit_toNat, mask_bit, Nat.add_comm P r]
  by_cases h : r < P <;>
    cases a.getLsbD r <;> cases a.getLsbD (r+P) <;> simp [h]

def unionCuts (cut : Sig → Nat) : List Sig → Nat
  | [] => 0
  | a :: l => cut a ||| unionCuts cut l

theorem unionCuts_bit (cut : Sig → Nat) (l : List Sig) (i : Nat) :
    (unionCuts cut l).testBit i = true ↔ ∃ a ∈ l, (cut a).testBit i = true := by
  induction l with
  | nil => simp [unionCuts]
  | cons a l ih => simp [unionCuts, Nat.testBit_or, ih, List.mem_cons]

def signCut (direction : Bool) (a : Sig) : Nat :=
  if direction then upCut a else downCut a

def signCover : List Sig → Nat → Bool
  | [], seen => seen == pairMask
  | a :: l, seen =>
    if seen == pairMask then true
    else signCover l (seen ||| upCut a) || signCover l (seen ||| downCut a)

theorem signCover_of_choice (s : Sig → Bool) (l : List Sig) (seen : Nat)
    (h : seen ||| unionCuts (fun a => signCut (s a) a) l = pairMask) :
    signCover l seen = true := by
  induction l generalizing seen with
  | nil => simpa [unionCuts, signCover] using h
  | cons a l ih =>
    have hh : (seen ||| signCut (s a) a) |||
        unionCuts (fun a => signCut (s a) a) l = pairMask := by
      simpa [unionCuts, Nat.or_assoc] using h
    by_cases e : seen == pairMask
    · simp [signCover, e]
    · have := ih _ hh
      cases hsa : s a <;> simp_all [signCover, signCut]

def rises (s : Bool) (a : Sig) (r : Half) : Bool :=
  if s then !bit (lowRow r) a && bit (highRow r) a
  else bit (lowRow r) a && !bit (highRow r) a

theorem signCut_bit (s : Bool) (a : Sig) (r : Half) :
    (signCut s a).testBit r.val = rises s a r := by
  cases s <;> simp [signCut, upCut_bit, downCut_bit, rises, bit, lowRow, highRow, r.isLt]

theorem bin_rises {d : Nat} (hd : allowed true d) (a b : Sig) (s : Bool) :
    ∃ sa sb, ∀ r, rises s (bin d a b) r = true →
      rises sa a r = true ∨ rises sb b r = true := by
  rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · refine ⟨s,s,?_⟩
    intro r h
    cases s <;> cases h₁ : bit (lowRow r) a <;> cases h₂ : bit (highRow r) a <;>
      cases h₃ : bit (lowRow r) b <;> cases h₄ : bit (highRow r) b <;>
      simp_all [rises, bit_bin]
  · refine ⟨s,s,?_⟩
    intro r h
    cases s <;> cases h₁ : bit (lowRow r) a <;> cases h₂ : bit (highRow r) a <;>
      cases h₃ : bit (lowRow r) b <;> cases h₄ : bit (highRow r) b <;>
      simp_all [rises, bit_bin]
  · refine ⟨s,!s,?_⟩
    intro r h
    cases s <;> cases h₁ : bit (lowRow r) a <;> cases h₂ : bit (highRow r) a <;>
      cases h₃ : bit (lowRow r) b <;> cases h₄ : bit (highRow r) b <;>
      simp_all [rises, bit_bin]
  · refine ⟨!s,s,?_⟩
    intro r h
    cases s <;> cases h₁ : bit (lowRow r) a <;> cases h₂ : bit (highRow r) a <;>
      cases h₃ : bit (lowRow r) b <;> cases h₄ : bit (highRow r) b <;>
      simp_all [rises, bit_bin]

theorem live_distinguishes {goal : Sig} {k : Nat} {S : Finset Sig}
    (h : Live true goal k S) (r t : Fin (2*P)) (diff : bit r goal ≠ bit t goal) :
    ∃ a ∈ S, bit r a ≠ bit t a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, by simp, diff⟩
  | @binary k U a b d hd ha hb hab hf tail ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases ae : bit r a = bit t a
      · exact ⟨b, by simp, fun be => hd (by rw [bit_bin, bit_bin, ae, be])⟩
      · exact ⟨a, by simp, ae⟩
    · exact ⟨v, by simp [hu], hd⟩

theorem live_orientations {goal : Sig} {k : Nat} {S : Finset Sig}
    (h : Live true goal k S) (tight : S.card = k+1)
    (hg : ∀ r, rises true goal r = true) :
    ∃ s : Sig → Bool, ∀ r, ∃ a ∈ S, rises (s a) a r = true := by
  induction h using Live.ind with
  | stop hp => exact ⟨fun _ => true, fun r => ⟨_, by simp, hg r⟩⟩
  | @binary k U a b d hd ha hb hab hf tail ih =>
    have zU : bin d a b ∉ U := fun hz => hf (by simp [hz])
    have cardTail := live_size tail
    rw [Finset.card_insert_of_notMem zU] at cardTail
    have cardU : U.card = k := by
      have h1 := Finset.card_insert_le (a := a) (s := insert b U)
      have h2 := Finset.card_insert_le (a := b) (s := U)
      omega
    have aU : a ∉ U := by
      intro hm
      have e : insert a (insert b U) = insert b U :=
        Finset.insert_eq_of_mem (by simp [hm])
      rw [e] at tight
      have := Finset.card_insert_le (a := b) (s := U)
      omega
    have bU : b ∉ U := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at tight
      have := Finset.card_insert_le (a := a) (s := U)
      omega
    have ⟨sign, hs⟩ := ih (by rw [Finset.card_insert_of_notMem zU, cardU])
    obtain ⟨sa, sb, transfer⟩ := bin_rises hd a b (sign (bin d a b))
    refine ⟨fun x => if x = a then sa else if x = b then sb else sign x, fun r => ?_⟩
    obtain ⟨v, hv, hvsign⟩ := hs r
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rcases transfer r hvsign with ha' | hb'
      · exact ⟨a, by simp, by simpa using ha'⟩
      · exact ⟨b, by simp, by simpa [Ne.symm hab] using hb'⟩
    · have va : v ≠ a := fun he => aU (he ▸ hu)
      have vb : v ≠ b := fun he => bU (he ▸ hu)
      exact ⟨v, by simp [hu], by simpa [va,vb] using hvsign⟩

def lastGate (goal : Sig) (w : List Sig) : Bool :=
  match w with
  | [a,b] => (bin 0 a b == goal) || (bin 1 a b == goal) ||
      (bin 2 a b == goal) || (bin 3 a b == goal)
  | _ => false

theorem any_cover {goal : Sig} {k : Nat} {w : List Sig}
    (h : Live true goal k w.toFinset) (hg : ∀ r, rises true goal r = true) :
    unionCuts anyCut w = pairMask := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [mask_bit]
  by_cases hi : i < P
  · let r : Half := ⟨i, hi⟩
    have hd : bit (lowRow r) goal ≠ bit (highRow r) goal := by
      have := hg r
      simp [rises] at this
      simp [this.1,this.2]
    obtain ⟨a, ha, hdiff⟩ := live_distinguishes h _ _ hd
    simp only [hi, decide_true, unionCuts_bit]
    refine ⟨a, List.mem_toFinset.mp ha, ?_⟩
    · rw [anyCut_bit]
      have e1 : bit (lowRow r) a = a.getLsbD i := rfl
      have e2 : bit (highRow r) a = a.getLsbD (i+P) := rfl
      rw [e1,e2] at hdiff
      cases h1 : a.getLsbD i <;> cases h2 : a.getLsbD (i+P) <;> simp_all
  · simp only [hi, decide_false]
    cases hbit : (unionCuts anyCut w).testBit i
    · rfl
    · obtain ⟨a, ha, hcut⟩ := (unionCuts_bit _ _ _).mp hbit
      simp [anyCut_bit, hi] at hcut

theorem tight_cover {goal : Sig} {k : Nat} {w : List Sig}
    (h : Live true goal k w.toFinset) (tight : w.toFinset.card = k+1)
    (hg : ∀ r, rises true goal r = true) :
    signCover w 0 = true := by
  obtain ⟨s, hs⟩ := live_orientations h tight hg
  apply signCover_of_choice s
  simp only [Nat.zero_or]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [mask_bit]
  by_cases hi : i < P
  · simp only [hi, decide_true, unionCuts_bit]
    obtain ⟨a, ha, hsign⟩ := hs ⟨i, hi⟩
    exact ⟨a, List.mem_toFinset.mp ha, (signCut_bit (s a) a ⟨i,hi⟩).trans hsign⟩
  · simp only [hi, decide_false]
    cases hbit : (unionCuts (fun a => signCut (s a) a) w).testBit i
    · rfl
    · obtain ⟨a, _, hcut⟩ := (unionCuts_bit _ _ _).mp hbit
      cases hsign : s a <;> simp [signCut, hsign, downCut_bit, upCut_bit, hi] at hcut

theorem listFinset_erase (w : List Sig) (hn : w.Nodup) (a : Sig) :
    (w.erase a).toFinset = w.toFinset.erase a := by
  ext x
  simp [hn.mem_erase_iff]

theorem lastGate_complete {goal : Sig} {w : List Sig}
    (hn : w.Nodup) (h : Live true goal 1 w.toFinset) :
    lastGate goal w = true := by
  obtain ⟨U,a,b,d,hd,form,ha,hb,hab,hf,tail⟩ := h
  have hone := live_size tail
  have fresh : bin d a b ∉ U := fun hh => hf (by simp [hh])
  rw [Finset.card_insert_of_notMem fresh] at hone
  have empty : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hone))
  have len : w.length = 2 := by
    rw [← List.toFinset_card_of_nodup hn, form,empty]
    simp [hab]
  obtain ⟨eq, _⟩ := tail
  have htarget : bin d a b = goal :=
    Finset.mem_singleton.mp (eq ▸ Finset.mem_insert_self _ _)
  obtain ⟨x,y,rfl⟩ : ∃ x y, w = [x,y] := by
    cases w with
    | nil => simp at len
    | cons v vs =>
      cases vs with
      | nil => simp at len
      | cons u us =>
        have he : us = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
        exact ⟨v,u,by simp [he]⟩
  have swapped {a b : Sig} (eq : bin d a b = goal) : bin (flipOp d) b a = goal := (bin_flip hd a b).symm.trans eq
  suffices hit : ∀ c, allowed true c → bin c x y = goal → lastGate goal [x,y] = true by
    have ha' : a ∈ [x,y].toFinset := by rw [form]; simp
    have hb' : b ∈ [x,y].toFinset := by rw [form]; simp
    have hax : a = x ∨ a = y := by simpa using ha'
    have hby : b = x ∨ b = y := by simpa using hb'
    rcases hax with rfl | rfl <;> rcases hby with rfl | rfl
    · exact False.elim (hab rfl)
    · exact hit d hd htarget
    · exact hit _ (flip_flip hd).1 (swapped htarget)
    · exact False.elim (hab rfl)
  intro c hc he
  rcases allowed_four hc with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [lastGate,he]

end PEqualNP.Outside.V_meta_127312__k13

namespace PEqualNP.Outside.V_meta_127312__k13

def isViable (goal : Sig) (k : Nat) (w : List Sig) : Bool :=
  w.contains goal ||
  (decide (w.length ≤ k + 1) && unionCuts anyCut w == pairMask &&
    (w.length != k + 1 || signCover w 0))

theorem viable_of_live {goal : Sig} {k m : Nat} {w : List Sig}
    (hg : ∀ r, rises true goal r = true) (hk : k ≤ m)
    (hn : w.Nodup) (h : Live true goal k w.toFinset) : isViable goal m w = true := by
  have n := List.toFinset_card_of_nodup hn
  have bound := live_size h
  have hlen : w.length ≤ m+1 := by omega
  have eitherSign : w.length ≠ m+1 ∨ signCover w 0 = true := by
    by_cases e : w.length = m+1
    · exact Or.inr (tight_cover h (by omega) hg)
    · exact Or.inl e
  have sub : (w.length != m + 1 || signCover w 0) = true := by
    simpa using eitherSign
  simp [isViable, hlen, any_cover h hg, sub]

def insertSig (a : Sig) : List Sig → List Sig
  | [] => [a]
  | b :: l => if a.toNat ≤ b.toNat then a :: b :: l else b :: insertSig a l

theorem insertSig_perm (a : Sig) (w : List Sig) : (insertSig a w).Perm (a :: w) := by
  induction w with
  | nil => rfl
  | cons b l ih =>
    by_cases h : a.toNat ≤ b.toNat
    · simp [insertSig,h]
    · simp only [insertSig,h,ite_false]
      exact (ih.cons b).trans (.swap _ _ _)

def canonical : List Sig → List Sig
  | [] => []
  | a :: w => insertSig a (canonical w)

theorem canonical_perm (w : List Sig) : (canonical w).Perm w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact (insertSig_perm a (canonical w)).trans (ih.cons a)

theorem canonical_nodup {w : List Sig} (hn : w.Nodup) : (canonical w).Nodup :=
  (canonical_perm w).nodup_iff.mpr hn

theorem canonical_finset (w : List Sig) : (canonical w).toFinset = w.toFinset :=
  by
    ext a
    simp only [List.mem_toFinset]
    exact (canonical_perm w).mem_iff

end PEqualNP.Outside.V_meta_127312__k13

namespace PEqualNP.Outside.V_meta_127312__k13

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def BLE (a b : Bool) : Prop := a = true → b = true
abbrev WireLE := List.Forall₂ BLE

theorem wire_push {xs ys : List Bool} {x y : Bool} (h : WireLE xs ys) (hxy : BLE x y) :
    WireLE (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons h _ ih => exact .cons h ih

theorem wire_read {xs ys : List Bool} (h : WireLE xs ys) (i : Nat) :
    BLE (xs.getD i false) (ys.getD i false) := by
  induction h generalizing i with
  | nil => simp [BLE]
  | cons hxy _ ih =>
    cases i with
    | zero => exact hxy
    | succ i => exact ih i

theorem wire_inputs {xs ys : List Bool} (h : WireLE xs ys) (inputs : List Nat) :
    WireLE (inputs.map fun i => xs.getD i false) (inputs.map fun i => ys.getD i false) := by
  induction inputs with
  | nil => exact .nil
  | cons i inputs ih => exact .cons (wire_read h i) ih

theorem wire_all {xs ys : List Bool} (h : WireLE xs ys) :
    BLE (xs.all id) (ys.all id) := by
  induction h with
  | nil => simp [BLE]
  | @cons x y xs ys hxy _ ih =>
    cases x <;> cases y <;> simp_all [BLE]

theorem wire_any {xs ys : List Bool} (h : WireLE xs ys) :
    BLE (xs.any id) (ys.any id) := by
  induction h with
  | nil => simp [BLE]
  | @cons x y xs ys hxy _ ih =>
    cases x <;> cases y <;> simp_all [BLE]

def gateValue (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => w.getD i false)
def pushGate (w : List Bool) (g : Gate) := w ++ [gateValue w g]

theorem monotone_gate {xs ys : List Bool} (h : WireLE xs ys) (g : Gate)
    (legal : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hn : isNot g = false) :
    WireLE (pushGate xs g) (pushGate ys g) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at legal
  have hl : BLE (gateValue xs g) (gateValue ys g) := by
    rcases legal with he | he | he
    · simpa only [gateValue, he, GateOp.eval] using wire_all (wire_inputs h g.inputs)
    · simpa only [gateValue, he, GateOp.eval] using wire_any (wire_inputs h g.inputs)
    · simp [isNot, he] at hn
  exact wire_push h hl

theorem antitone_gate {xs ys : List Bool} (h : WireLE xs ys) (g : Gate)
    (hn : isNot g = true) : BLE (gateValue ys g) (gateValue xs g) := by
  have he : g.op = .not := by
    cases ho : g.op <;> simp_all [isNot]
  rcases hinputs : g.inputs with _ | ⟨i,rest⟩
  · simp [gateValue, he, GateOp.eval, hinputs, BLE]
  · have hp := wire_read h i
    unfold BLE at hp ⊢
    simp only [gateValue, he, GateOp.eval, hinputs, List.map_cons, List.headD_cons, Bool.not_eq_true']
    cases hx : xs.getD i false <;> cases hy : ys.getD i false <;> simp_all

theorem monotone_tail {gs : List Gate}
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (noNot : gs.countP isNot = 0) {xs ys : List Bool} (h : WireLE xs ys) :
    WireLE (gs.foldl pushGate xs) (gs.foldl pushGate ys) := by
  induction gs generalizing xs ys with
  | nil => exact h
  | cons g gs ih =>
    have hg : isNot g = false := by cases hh : isNot g <;> simp_all [List.countP_cons]
    have hg' : gs.countP isNot = 0 := by simpa [List.countP_cons,hg] using noNot
    exact ih (fun a ha => legal a (by simp [ha])) hg'
      (monotone_gate h g (legal g (by simp)) hg)

theorem oneNot_preserves_pair {gs : List Gate}
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (few : gs.countP isNot ≤ 1)
    {a b c d : List Bool} (ab : WireLE a b) (bc : WireLE b c) (cd : WireLE c d) :
    WireLE (gs.foldl pushGate a) (gs.foldl pushGate b) ∨
    WireLE (gs.foldl pushGate c) (gs.foldl pushGate d) := by
  induction gs generalizing a b c d with
  | nil => exact Or.inl ab
  | cons g gs ih =>
    have lg := legal g (by simp)
    have lt : ∀ q ∈ gs, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
      fun q hq => legal q (by simp [hq])
    cases hn : isNot g with
    | false =>
      apply ih lt (by simpa [List.countP_cons,hn] using few)
      · exact monotone_gate ab g lg hn
      · exact monotone_gate bc g lg hn
      · exact monotone_gate cd g lg hn
    | true =>
      have zeroNot : gs.countP isNot = 0 := by
        have hf := few
        rw [List.countP_cons, hn] at hf
        simp only [ite_true] at hf
        omega
      by_cases hp : BLE (gateValue a g) (gateValue b g)
      · exact Or.inl (monotone_tail lt zeroNot (wire_push ab hp))
      · have hm := antitone_gate bc g hn
        have hb : gateValue b g = false := by
          cases h1 : gateValue a g <;> cases h2 : gateValue b g <;> simp_all [BLE]
        have hc : gateValue c g = false := by
          cases hc : gateValue c g <;> simp_all [BLE]
        have hcd : BLE (gateValue c g) (gateValue d g) := by simp [BLE, hc]
        exact Or.inr (monotone_tail lt zeroNot (wire_push cd hcd))

theorem countNot_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases hh : isNot g <;> simp [List.countP_cons, hh] <;> omega

def assignment6 (n : Nat) (i : Fin 6) : Bool := n.testBit i.val

theorem binary_budget {C : Circuit} {f : (Fin 6 → Bool) → Bool}
    (legal : FanInTwo C) (size : C.size ≤ 12)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = f x)
    (ha : f (assignment6 2) = true) (hb : f (assignment6 50) = false)
    (hc : f (assignment6 55) = true) (hd : f (assignment6 63) = false) :
    C.gates.countP (fun g => !isNot g) ≤ 10 := by
  have hn : 2 ≤ C.gates.countP isNot := by
    by_contra h
    have ab : WireLE (List.ofFn (assignment6 2)) (List.ofFn (assignment6 50)) := by unfold WireLE BLE; decide +kernel
    have bc : WireLE (List.ofFn (assignment6 50)) (List.ofFn (assignment6 55)) := by unfold WireLE BLE; decide +kernel
    have cd : WireLE (List.ofFn (assignment6 55)) (List.ofFn (assignment6 63)) := by unfold WireLE BLE; decide +kernel
    rcases oneNot_preserves_pair (gs := C.gates) (fun g hg => (legal g hg).1)
      (by omega) ab bc cd with h | h
    · have hle : BLE (C.eval (List.ofFn (assignment6 2))) (C.eval (List.ofFn (assignment6 50))) :=
        wire_read h C.output
      rw [correct, correct, ha, hb] at hle
      exact Bool.noConfusion (hle rfl)
    · have hle : BLE (C.eval (List.ofFn (assignment6 55))) (C.eval (List.ofFn (assignment6 63))) :=
        wire_read h C.output
      rw [correct, correct, hc, hd] at hle
      exact Bool.noConfusion (hle rfl)
  have hsum := countNot_split C.gates
  unfold Circuit.size at size
  omega

end PEqualNP.Outside.V_meta_127312__k13

namespace PEqualNP.Outside.V_meta_127312__k13

def raw : List Sig := [word 0x2aaaaaaaaaaaaaaa, word 0xccccccccccccccc, word 0x30f0f0f0f0f0f0f0, word 0x3f00ff00ff00ff00, word 0x3fff0000ffff0000, word 0x3fffffff00000000]
def target : Sig := word 0xa033ff5fecffec
def pinned : Sig := word 0x30f0f0f0f0f0f0f0
def smallRaw : List Sig := [word 0xea42b63951806e4, word 0x21fc58c3435831d4, word 0xa8ffe151c37fc, word 0x263c04155e7e4e2e, word 0x17e312294f4635da]
def smallTarget : Sig := word 0x3fffffff80000000
def rows : List Nat := [4, 52, 31, 60, 46, 29, 47, 47, 46, 29, 61, 20, 46, 46, 20, 4, 4, 52, 60, 31, 31, 20, 54, 4, 47, 54, 61, 52, 29, 4, 54, 5, 55, 15, 28, 44, 28, 45, 15, 14, 13, 45, 28, 15, 38, 5, 6, 12, 36, 44, 23, 30, 22, 55, 38, 39, 38, 53, 53, 5, 36, 22]
def project (r : Row) : Row := Fin.ofNat (2*P) (rows.getD r.val 0)

end PEqualNP.Outside.V_meta_127312__k13

namespace PEqualNP.Outside.V_meta_127312__k13

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def f (x : Fin 6 → Bool) : Bool :=
  (45093168192749548 : Nat).testBit (tableIndex x)

theorem rename_eq_of_bits {a b : Sig}
    (h : ∀ r, bit (project r) a = bit r b) : rename project a = b := by
  exact bit_ext (fun r => (bit_rename project a r).trans (h r))

theorem projectedConstant : rename project pinned = one := by
  apply rename_eq_of_bits
  decide +kernel

theorem projectedTarget : rename project target = smallTarget := by
  apply rename_eq_of_bits
  decide +kernel

theorem projectSupply (a : Sig) (ha : a ∈ raw) :
    Available true (smallRaw.map observe) (observe (rename project a)) := by
  have check : raw.all (fun w => (w == pinned) ||
      smallRaw.any (fun b =>
        (List.finRange (2*P)).all (fun r => bit (project r) w == bit r b))) = true := by
    decide +kernel
  have out := List.all_eq_true.mp check a ha
  simp only [Bool.or_eq_true] at out
  rcases out with h | h
  · have eq : a = pinned := by simpa only [beq_iff_eq] using h
    subst a
    rw [projectedConstant]
    exact .inr (.inl ⟨true, funext bit_one⟩)
  · obtain ⟨b,hb,hr⟩ := List.any_eq_true.mp h
    have eq := rename_eq_of_bits (fun r =>
      by simpa only [beq_iff_eq] using List.all_eq_true.mp hr r (List.mem_finRange r))
    rw [eq]
    exact .inl (List.mem_map_of_mem hb)

theorem pinnedEssential : Essential target raw pinned := by
  refine ⟨1, 5, by decide +kernel, ?_⟩
  intro a ha hne
  have check : raw.all (fun w => decide (w ≠ pinned → bit 1 w = bit 5 w)) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp check a ha)) hne

def isolate (a : Sig) (i : Half) : Bool :=
  (bit (lowRow i) a != bit (highRow i) a) &&
    smallRaw.all (fun b => (b == a) || (bit (lowRow i) b == bit (highRow i) b))

theorem smallRise : ∀ r, rises true smallTarget r = true := by decide +kernel

theorem rowCertificates : smallRaw.all (fun a => (List.finRange P).any (isolate a)) = true := by
  decide +kernel

theorem smallEssential : ∀ a ∈ smallRaw, Essential smallTarget smallRaw a := by
  intro a ha
  obtain ⟨i, _, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp rowCertificates a ha)
  simp only [isolate, Bool.and_eq_true] at h
  obtain ⟨_, hall⟩ := h
  refine ⟨lowRow i, highRow i, ?_, fun b hb hne => ?_⟩
  · have hr := smallRise i
    simp [rises] at hr
    simp [hr.1, hr.2]
  · have eq := List.all_eq_true.mp hall b hb
    simpa [hne] using eq

theorem smallLower (cert : Impossible true smallTarget 9 smallRaw.toFinset) :
    Lower true smallRaw smallTarget 10 := by
  apply lower_impossible
  · unfold proper; decide +kernel
  · decide +kernel
  · decide +kernel
  · exact smallEssential
  · exact cert

theorem binaryLower (cert : Impossible true smallTarget 9 smallRaw.toFinset) (gs : List Gate) (o : Nat)
    (legal : FanInTwo ⟨gs, o⟩) (heval : ∀ x, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = f x) :
    11 ≤ gs.countP (fun g => !isNot g) := by
  have fullBound := lower_slice (u := true) (roots := raw) (other := smallRaw) (T := target) (G := smallTarget)
    (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold proper; decide +kernel) project projectedTarget projectSupply ({pinned} : Finset Sig)
    (fun a ha => (Finset.mem_singleton.mp ha).symm ▸ pinnedEssential)
    (fun a ha => by rw [Finset.mem_singleton.mp ha, projectedConstant]; exact ⟨true, funext bit_one⟩)
    10 (smallLower cert)
  exact countFromTable (n := 6) (raw := raw) (word := target) (f := f)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold proper; decide +kernel) (by unfold f; decide +kernel) fullBound gs o legal heval

def upperWitness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [6, 5]⟩,
    ⟨.and, [1, 3]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [1, 3]⟩,
    ⟨.and, [8, 12]⟩, ⟨.and, [14, 9]⟩, ⟨.not, [15]⟩, ⟨.or, [13, 9]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

theorem witness_upper : HasCircuitSize 6 f 13 := by
  refine ⟨upperWitness, ?_, by decide +kernel, ?_⟩
  · simp [FanInTwo, upperWitness]
  · unfold f; decide +kernel

theorem exact_lower (cert : Impossible true smallTarget 9 smallRaw.toFinset) (t : Nat)
    (h : HasCircuitSize 6 f t) : 13 ≤ t := by
  by_contra! small
  obtain ⟨⟨gs,o⟩, legal, size, correct⟩ := h
  have hs : (Circuit.mk gs o).size ≤ 12 := by omega
  have b := binary_budget legal hs correct (by unfold f; decide +kernel) (by unfold f; decide +kernel)
    (by unfold f; decide +kernel) (by unfold f; decide +kernel)
  have lower := binaryLower cert gs o legal correct
  simp only at b
  omega

end PEqualNP.Outside.V_meta_127312__k13

namespace PEqualNP.Outside.V_meta_127312__k13

def SignedStep (s A : Finset Sig) (z : Sig) (t : Finset Sig) : Prop :=
  (∃ a b d, allowed true d ∧ proper a ∧ proper b ∧ a ≠ b ∧ A = {a,b} ∧ z = bin d a b) ∧
    z ∉ s ∧ ∃ rest : Finset Sig, s = A ∪ rest ∧ t = insert z rest

theorem signedStep_live {goal : Sig} {k : Nat} {s A t : Finset Sig} {z : Sig}
    (h : SignedStep s A z t) (hlive : Live true goal k t) : Live true goal (k+1) s := by
  obtain ⟨⟨a,b,d,hd,ha,hb,hab,rfl,rfl⟩,hf,rest,hs,rfl⟩ := h
  have eq : s = insert a (insert b rest) := by
    rw [hs]
    ext x
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [eq] at hf ⊢
  exact Live.binary hd ha hb hab hf hlive

theorem signedStep_of_live {goal : Sig} {k : Nat} {s : Finset Sig}
    (h : Live true goal (k+1) s) :
    ∃ A z t, SignedStep s A z t ∧ Live true goal k t := by
  obtain ⟨rest,a,b,d,hd,hs,ha,hb,hab,hf,hlive⟩ := h
  refine ⟨{a,b}, bin d a b, insert (bin d a b) rest,
    ⟨⟨a,b,d,hd,ha,hb,hab,rfl,rfl⟩,hs.symm ▸ hf,rest,?_,rfl⟩, hlive⟩
  rw [hs]
  ext x
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem step_swap {s s1 s2 A1 A2 : Finset Sig} {z1 z2 : Sig}
    (h1 : SignedStep s A1 z1 s1) (h2 : SignedStep s1 A2 z2 s2) (hr : z1 ∉ A2) (hz : z2 ∉ s) :
    ∃ s1', SignedStep s A2 z2 s1' ∧ SignedStep s1' A1 z1 s2 := by
  obtain ⟨g1, hz1, r1, hs, hs1⟩ := h1
  obtain ⟨g2, hz2, r2, hs1', hs2⟩ := h2
  have hz1r1 : z1 ∉ r1 := fun h => hz1 (by rw [hs]; exact Finset.mem_union_right _ h)
  have hz1A1 : z1 ∉ A1 := fun h => hz1 (by rw [hs]; exact Finset.mem_union_left _ h)
  have h12 : z1 ≠ z2 := by
    rintro rfl; exact hz2 (by rw [hs1]; exact Finset.mem_insert_self _ _)
  have hpt : ∀ x, (x = z1 ∨ x ∈ r1) ↔ (x ∈ A2 ∨ x ∈ r2) := by
    intro x
    have := Finset.ext_iff.mp (hs1.symm.trans hs1') x
    simpa only [Finset.mem_insert, Finset.mem_union] using this
  have hz1r2 : z1 ∈ r2 := by
    rcases (hpt z1).mp (Or.inl rfl) with h | h
    · exact absurd h hr
    · exact h
  refine ⟨insert z2 ((r2.erase z1) ∪ A1), ⟨g2, hz, (r2.erase z1) ∪ A1, ?_, rfl⟩,
    ⟨g1, ?_, insert z2 (r2.erase z1), ?_, ?_⟩⟩
  · rw [hs]; ext x
    simp only [Finset.mem_union, Finset.mem_erase]
    have hx := hpt x
    by_cases hxz : x = z1
    · subst hxz
      constructor
      · rintro (h | h)
        · exact absurd h hz1A1
        · exact absurd h hz1r1
      · rintro (h | ⟨h, _⟩ | h)
        · exact absurd h hr
        · exact absurd rfl h
        · exact absurd h hz1A1
    · constructor
      · rintro (h | h)
        · exact Or.inr (Or.inr h)
        · rcases hx.mp (Or.inr h) with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl ⟨hxz, h'⟩)
      · rintro (h | ⟨_, h⟩ | h)
        · rcases hx.mpr (Or.inl h) with h' | h'
          · exact absurd h' hxz
          · exact Or.inr h'
        · rcases hx.mpr (Or.inr h) with h' | h'
          · exact absurd h' hxz
          · exact Or.inr h'
        · exact Or.inl h
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase, not_or]
    exact ⟨h12, fun h => h.1 rfl, hz1A1⟩
  · ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]; tauto
  · rw [hs2]; ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hxz : x = z1
    · subst hxz; constructor
      · intro _; exact Or.inl rfl
      · intro _; exact Or.inr hz1r2
    · constructor
      · rintro (h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hxz, h⟩)
      · rintro (h | h | ⟨_, h⟩)
        · exact absurd h hxz
        · exact Or.inl h
        · exact Or.inr h

def Tagged (goal : Sig) : Nat → Finset Sig → Sig → Finset Sig → Prop
  | 0, s, _, _ => s = {goal} ∧ proper goal
  | k+1, s, prev, before =>
    ∃ A z t, SignedStep s A z t ∧
      (z.toNat < prev.toNat → z ∉ before → prev ∈ A) ∧ Tagged goal k t z s

theorem tagged_live {goal : Sig} : ∀ k (s : Finset Sig) prev before,
    Tagged goal k s prev before → Live true goal k s := by
  intro k
  induction k with
  | zero => intro s prev before h; exact h
  | succ k ih =>
    intro s prev before h
    obtain ⟨A,z,t,step,_,tail⟩ := h
    exact signedStep_live step (ih _ _ _ tail)

theorem tag_reprev {goal : Sig} (k : Nat) {s : Finset Sig}
    (h : Tagged goal k s zero ∅) (prev : Sig) (before : Finset Sig) :
    Tagged goal k s prev before ∨
      ∃ j A z t, k = j+1 ∧ SignedStep s A z t ∧ z.toNat < prev.toNat ∧ z ∉ before ∧
        prev ∉ A ∧ Live true goal j t := by
  cases k with
  | zero => exact Or.inl h
  | succ k =>
    obtain ⟨A,z,t,step,_,tail⟩ := h
    by_cases okay : z.toNat < prev.toNat → z ∉ before → prev ∈ A
    · exact Or.inl ⟨A,z,t,step,okay,tail⟩
    · push_neg at okay
      exact Or.inr ⟨k,A,z,t,rfl,step,okay.1,okay.2.1,okay.2.2,tagged_live k _ _ _ tail⟩

theorem canonical_live {goal : Sig} : ∀ k (s : Finset Sig),
    Live true goal k s → Tagged goal k s zero ∅ := by
  intro k
  induction k with
  | zero => intro s h; exact h
  | succ k ih =>
    have first : ∀ n (s A t : Finset Sig) (z : Sig), z.toNat = n →
        SignedStep s A z t → Live true goal k t → Tagged goal (k+1) s zero ∅ := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ni =>
        intro s A t z hn step tail
        rcases tag_reprev k (ih t tail) z s with ht | ⟨j,B,y,u,hk,step2,lt,hy,hz,tail2⟩
        · exact ⟨A,z,t,step,fun lt _ => (Nat.not_lt_zero _ lt).elim,ht⟩
        · obtain ⟨v,step1,step2'⟩ := step_swap step step2 hz hy
          rw [hn] at lt
          have newTail := signedStep_live step2' tail2
          rw [← hk] at newTail
          exact ni y.toNat lt s B v y rfl step1 newTail
    intro s h
    obtain ⟨A,z,t,step,tail⟩ := signedStep_of_live h
    exact first z.toNat s A t z rfl step tail

end PEqualNP.Outside.V_meta_127312__k13

namespace PEqualNP.Outside.V_meta_127312__k13

def tagScan (next : Sig → List Sig → Bool) (prev : Sig) (before w : List Sig) : Bool :=
  w.any fun a => w.any fun b =>
    if a.toNat < b.toNat then
      [0,1,2,3].any fun d =>
        let z := bin d a b
        if z == zero || z == one || w.contains z ||
          (z.toNat < prev.toNat && !before.contains z && a != prev && b != prev) then false
        else
          let af := w.erase a
          let bf := w.erase b
          next z (z :: (af.erase b)) || next z (z :: af) || next z (z :: bf) || next z (z :: w)
    else false

theorem tagScan_branch (next : Sig → List Sig → Bool) (prev : Sig) (before w : List Sig) {a b : Sig} {d : Nat}
    (hab : a.toNat < b.toNat) (ha : a ∈ w) (hb : b ∈ w) (hd : allowed true d)
    (tag : (bin d a b).toNat < prev.toNat → bin d a b ∉ before → prev = a ∨ prev = b)
    (hz : bin d a b ∉ w) (hp : proper (bin d a b))
    (U : Finset Sig) (form : w.toFinset = insert a (insert b U)) (hn : w.Nodup)
    (ready : ∀ v : List Sig, v.Nodup → v.toFinset = insert (bin d a b) U → next (bin d a b) v = true) :
    tagScan next prev before w = true := by
  unfold tagScan
  apply List.any_eq_true.mpr
  refine ⟨a, ha, List.any_eq_true.mpr ⟨b, hb, ?_⟩⟩
  rw [if_pos hab]
  apply List.any_eq_true.mpr
  have hd' : d ∈ ([0,1,2,3] : List Nat) := by
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
  refine ⟨d, hd', ?_⟩
  have hza : (bin d a b == zero) = false := by simp [hp.1]
  have hzb : (bin d a b == one) = false := by simp [hp.2]
  have hzw : w.contains (bin d a b) = false := by simp [hz]
  have tagok : (decide ((bin d a b).toNat < prev.toNat) && !(before.contains (bin d a b)) &&
      a != prev && b != prev) = false := by
    by_cases h1 : (bin d a b).toNat < prev.toNat
    · by_cases h2 : bin d a b ∈ before
      · simp [h2, h1]
      · rcases tag h1 h2 with eq | eq <;> simp [eq]
    · simp [h1]
  simp only [hza,hzb,hzw,tagok,Bool.false_or,Bool.false_eq_true,ite_false]
  let v := if a ∈ U then w else w.erase a
  let rest := if b ∈ U then v else v.erase b
  have hrest : rest.toFinset = U := by
    dsimp [rest,v]
    split_ifs with hbU haU
    all_goals
      simp only [listFinset_erase, hn, hn.erase, form]
      ext x
      simp only [Finset.mem_erase,Finset.mem_insert]
      have ae : a ≠ b := fun h => by subst b; omega
      by_cases xa : x = a <;> by_cases xb : x = b <;> simp_all
  have hnd : rest.Nodup := by
    dsimp [rest,v]
    split_ifs <;> first | exact hn | exact hn.erase _ | exact (hn.erase _).erase _
  have hsub : rest ⊆ w := by
    dsimp [rest,v]
    split_ifs <;> first | exact (fun _ h => h) | exact List.erase_subset |
      exact fun _ h => List.erase_subset (List.erase_subset h)
  have result := ready (bin d a b :: rest)
    (List.nodup_cons.mpr ⟨fun h => hz (hsub h), hnd⟩) (by simp [hrest])
  by_cases aU : a ∈ U <;> by_cases bU : b ∈ U
  all_goals simp [rest,v,aU,bU] at result; simp [result]

theorem tagScan_complete {goal : Sig} {k : Nat} {w before : List Sig} {prev : Sig}
    (h : Tagged goal (k+1) w.toFinset prev before.toFinset) (hn : w.Nodup)
    (next : Sig → List Sig → Bool)
    (ready : ∀ z (v : List Sig), v.Nodup → Tagged goal k v.toFinset z w.toFinset → next z v = true) :
    tagScan next prev before w = true := by
  obtain ⟨A,z,t,⟨⟨a,b,d,hd,ha,hb,hab,rfl,rfl⟩,hf,U,hs,rfl⟩,tag,tail⟩ := h
  have form : w.toFinset = insert a (insert b U) := by
    rw [hs]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have tag' : (bin d a b).toNat < prev.toNat → bin d a b ∉ before → prev = a ∨ prev = b := by
    intro l ne
    have := tag l (by simpa using ne)
    simpa using this
  have ha' : a ∈ w := List.mem_toFinset.mp (by simp [form])
  have hb' : b ∈ w := List.mem_toFinset.mp (by simp [form])
  have hf' : bin d a b ∉ w := by simpa using hf
  have hp : proper (bin d a b) := live_proper (tagged_live k _ _ _ tail) _ (by simp)
  by_cases order : a.toNat < b.toNat
  · exact tagScan_branch next prev before w order ha' hb' hd tag' hf' hp U form hn
      (fun v hv eq => ready _ v hv (eq.symm ▸ tail))
  · have neq : a.toNat ≠ b.toNat := fun e => hab (BitVec.eq_of_toNat_eq e)
    have order' : b.toNat < a.toNat := by omega
    have he : bin d a b = bin (flipOp d) b a := bin_flip hd a b
    refine tagScan_branch next prev before w order' hb' ha' (flip_flip hd).1
      (fun l ne => (tag' (he.symm ▸ l) (he.symm ▸ ne)).symm) (he ▸ hf') (he ▸ hp)
      U (form.trans (Finset.insert_comm _ _ _)) hn ?_
    intro v hv eq
    rw [← he] at eq
    rw [← he]
    exact ready _ v hv (eq.symm ▸ tail)

end PEqualNP.Outside.V_meta_127312__k13

namespace PEqualNP.Outside.V_meta_127312__k13

def fullMask : Nat := 2^(2*P)-1

def nGate (op a b : Nat) : Nat :=
  if op = 0 then a &&& b
  else if op = 1 then a ||| b
  else if op = 2 then a &&& (fullMask - b)
  else (fullMask - a) &&& b

theorem nGate_eq (op : Nat) (a b : Sig) :
    nGate op a.toNat b.toNat = (bin op a b).toNat := by
  simp only [nGate, bin]
  split_ifs <;> simp [BitVec.toNat_not, fullMask]

def nDown (a : Nat) : Nat := a &&& (pairMask ^^^ (a >>> P)) &&& pairMask
def nUp (a : Nat) : Nat := (pairMask ^^^ a) &&& (a >>> P) &&& pairMask
def nEither (a : Nat) : Nat := (a ^^^ (a >>> P)) &&& pairMask

def nUnion : List Nat → Nat
  | [] => 0
  | a :: l => nEither a ||| nUnion l

def nSign : List Nat → Nat → Bool
  | [], seen => seen == pairMask
  | a :: l, seen =>
    if seen == pairMask then true
    else nSign l (seen ||| nUp a) || nSign l (seen ||| nDown a)

theorem nUnion_eq (l : List Sig) : nUnion (l.map BitVec.toNat) = unionCuts anyCut l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, nUnion, unionCuts, nEither, anyCut, ih]

theorem nSign_eq (l : List Sig) (seen : Nat) :
    nSign (l.map BitVec.toNat) seen = signCover l seen := by
  induction l generalizing seen with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, nSign, signCover, nUp, nDown, upCut, downCut, ih]

theorem wordBeq (a b : Sig) : (a.toNat == b.toNat) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.toNat_inj]

theorem nContains_eq (l : List Sig) (a : Sig) :
    (l.map BitVec.toNat).contains a.toNat = l.contains a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.contains_cons, ih, wordBeq]

theorem nErase_eq (l : List Sig) (a : Sig) :
    (l.map BitVec.toNat).erase a.toNat = (l.erase a).map BitVec.toNat :=
  (List.map_erase (f := fun a : Sig => a.toNat) (fun _ _ h => BitVec.eq_of_toNat_eq h) l).symm

def nLast (goal : Nat) (w : List Nat) : Bool :=
  match w with
  | [a,b] => (nGate 0 a b == goal) || (nGate 1 a b == goal) ||
      (nGate 2 a b == goal) || (nGate 3 a b == goal)
  | _ => false

theorem nLast_eq (goal : Sig) (w : List Sig) :
    nLast goal.toNat (w.map BitVec.toNat) = lastGate goal w := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c,w⟩⟩⟩
  all_goals
    simp only [nLast, lastGate, List.map_nil, List.map_cons, nGate_eq,
      beq_iff_eq, BitVec.toNat_inj, Bool.or_eq_true]
    try rfl

end PEqualNP.Outside.V_meta_127312__k13

namespace PEqualNP.Outside.V_meta_127312__k13

def forceNat (n : Nat) (next : Nat → Bool) : Bool :=
  match n with
  | 0 => next 0
  | n+1 => next (n+1)

theorem forceNat_eq (n : Nat) (next : Nat → Bool) : forceNat n next = next n := by
  cases n <;> rfl

end PEqualNP.Outside.V_meta_127312__k13

namespace PEqualNP.Outside.V_meta_127312__k13

theorem nEither_bits (a i : Nat) :
    (nEither a).testBit i =
      ((a.testBit i ^^ a.testBit (i+P)) && pairMask.testBit i) := by
  simp [nEither, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm]

theorem nUp_bits (a i : Nat) :
    (nUp a).testBit i = (!a.testBit i && a.testBit (i+P) && pairMask.testBit i) := by
  simp only [nUp, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm P i]
  cases pairMask.testBit i <;> cases a.testBit i <;> cases a.testBit (i+P) <;> rfl

theorem nDown_bits (a i : Nat) :
    (nDown a).testBit i = (a.testBit i && !a.testBit (i+P) && pairMask.testBit i) := by
  simp only [nDown, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm P i]
  cases pairMask.testBit i <;> cases a.testBit i <;> cases a.testBit (i+P) <;> rfl

theorem nUnion_mask (l : List Nat) (i : Nat) (hm : pairMask.testBit i = false) :
    (nUnion l).testBit i = false := by
  induction l with
  | nil => simp [nUnion]
  | cons a l ih => simp [nUnion, Nat.testBit_or, nEither_bits, hm, ih]

theorem nSign_support (l : List Nat) (seen : Nat) (h : nSign l seen = true) :
    seen ||| nUnion l = pairMask := by
  induction l generalizing seen with
  | nil => simpa [nSign, nUnion] using h
  | cons a l ih =>
    by_cases he : seen = pairMask
    · subst seen
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_or]
      cases hm : pairMask.testBit i
      · simp [hm, nUnion_mask _ _ hm]
      · simp [hm]
    · have heq : ¬(seen == pairMask) = true := fun f => he (beq_iff_eq.mp f)
      have hh : nSign l (seen ||| nUp a) = true ∨ nSign l (seen ||| nDown a) = true := by
        simpa only [nSign, heq, Bool.false_eq_true, ite_false, Bool.or_eq_true] using h
      clear h
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_or]
      cases hm : pairMask.testBit i
      · have hz : seen.testBit i = false := by
          rcases hh with h | h
          · have e := congrArg (fun n => Nat.testBit n i) (ih _ h)
            simp [Nat.testBit_or, hm] at e
            exact e.1.1
          · have e := congrArg (fun n => Nat.testBit n i) (ih _ h)
            simp [Nat.testBit_or, hm] at e
            exact e.1.1
        simp [hz, nUnion_mask _ _ hm]
      · rcases hh with h | h
        · have e := congrArg (fun n => Nat.testBit n i) (ih _ h)
          simp only [Nat.testBit_or, hm] at e
          simp only [nUnion, Nat.testBit_or, nEither_bits, hm, Bool.and_true]
          rw [nUp_bits, hm] at e
          cases hb : a.testBit i <;> cases hq : a.testBit (i+P) <;> simp_all
        · have e := congrArg (fun n => Nat.testBit n i) (ih _ h)
          simp only [Nat.testBit_or, hm] at e
          simp only [nUnion, Nat.testBit_or, nEither_bits, hm, Bool.and_true]
          rw [nDown_bits, hm] at e
          cases hb : a.testBit i <;> cases hq : a.testBit (i+P) <;> simp_all

abbrev SignKey := Nat × Nat × Nat
def keyMask (k : List SignKey) : Nat := (k.headD (0,0,0)).2.2

def signKeys : List Nat → List SignKey
  | [] => []
  | a :: l =>
    let tail := signKeys l
    (nUp a, nDown a, nEither a ||| keyMask tail) :: tail

theorem keysMask (l : List Nat) : keyMask (signKeys l) = nUnion l := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa only [signKeys, keyMask, List.headD_cons, nUnion] using congrArg (nEither a ||| ·) ih

def signFast : List SignKey → Nat → Bool
  | [], seen => seen == pairMask
  | (pos,neg,cover) :: rest, seen =>
    if seen == pairMask then true
    else if (seen ||| cover) != pairMask then false
    else signFast rest (seen ||| pos) || signFast rest (seen ||| neg)

theorem signFast_eq (l : List Nat) (seen : Nat) :
    signFast (signKeys l) seen = nSign l seen := by
  induction l generalizing seen with
  | nil => rfl
  | cons a l ih =>
    simp only [signKeys, signFast, nSign, keysMask, ih]
    split_ifs with h hm
    · rfl
    · have hd : nSign (a::l) seen = false := by
        cases e : nSign (a::l) seen
        · rfl
        · have bad := nSign_support (a::l) seen e
          exact ((bne_iff_ne.mp hm) (by simpa only [nUnion] using bad)).elim
      simpa only [nSign, h, ite_false, Bool.false_eq_true] using hd.symm
    · rfl

end PEqualNP.Outside.V_meta_127312__k13

namespace PEqualNP.Outside.V_meta_127312__k13

def stageCut (w : List Nat) : Nat × List Nat :=
  (nUnion w, w)

def checkPart (bound : Nat) (next : List Nat → Bool) (z zcut : Nat) (part : Nat × List Nat) : Bool :=
  if part.2.length + 1 > bound then false
  else if (zcut ||| part.1) != pairMask then false
  else next (z :: part.2)

def nTagScanP (bound : Nat) (next : Nat → List Nat → Bool) (prev : Nat) (before w : List Nat) : Bool :=
  w.any fun a => w.any fun b =>
    if a < b then
      let af := w.erase a
      let bf := w.erase b
      let afs := stageCut af
      let bfs := stageCut bf
      let ab := stageCut (af.erase b)
      let all := stageCut w
      [0,1,2,3].any fun d =>
        forceNat (nGate d a b) fun z =>
          if z == 0 || z == fullMask || w.contains z ||
            (z < prev && !before.contains z && a != prev && b != prev) then false
          else
            forceNat (nEither z) fun cut =>
              checkPart bound (next z) z cut ab || checkPart bound (next z) z cut afs ||
              checkPart bound (next z) z cut bfs || checkPart bound (next z) z cut all
    else false

def checkedChild (bound : Nat) (next : Sig → List Sig → Bool) (z : Sig) (w : List Sig) :=
  if w.length > bound then false
  else if unionCuts anyCut w != pairMask then false
  else next z w

theorem nTagScanP_eq (bound : Nat) (next : Nat → List Nat → Bool) (other : Sig → List Sig → Bool)
    (agrees : ∀ z l, next z.toNat (l.map BitVec.toNat) = other z l)
    (prev : Sig) (before w : List Sig) :
    nTagScanP bound next prev.toNat (before.map BitVec.toNat) (w.map BitVec.toNat) =
      tagScan (checkedChild bound other) prev before w := by
  have oneWord : one.toNat = fullMask := by decide +kernel
  have zeroWord : zero.toNat = 0 := rfl
  simp only [nTagScanP, tagScan, List.any_map, Function.comp_def, forceNat_eq]
  congr 1
  funext a
  congr 1
  funext b
  split_ifs with h
  · congr 1
    funext d
    simp only [nGate_eq, ← zeroWord, ← oneWord, wordBeq, bne, nContains_eq, nErase_eq]
    split_ifs
    · rfl
    · simp only [checkedChild, checkPart, stageCut, List.length_cons, List.length_map,
        nUnion_eq, unionCuts, nEither, anyCut, ← List.map_cons, agrees] <;> rfl
  · rfl

def nCanTagP (goal : Nat) : Nat → Nat → List Nat → List Nat → Bool :=
  Nat.rec (fun _ _ w => w.contains goal) fun k next prev before w =>
    if w.contains goal then true
    else if k = 0 then nLast goal w
    else if w.length > k+2 then false
    else if w.length == k+2 && !signFast (signKeys w) 0 then false
    else nTagScanP (k+1) (fun z v => next z w v) prev before w

theorem nCanTagP_complete {goal : Sig} (hg : ∀ r, rises true goal r = true) :
    ∀ budget k (prev : Sig) (before w : List Sig), k ≤ budget → w.Nodup →
      Tagged goal k w.toFinset prev before.toFinset →
      nCanTagP goal.toNat budget prev.toNat (before.map BitVec.toNat) (w.map BitVec.toNat) = true := by
  intro budget
  induction budget with
  | zero =>
    intro k prev before w hk hn h
    have : k = 0 := by omega
    subst k
    obtain ⟨e, _⟩ := h
    have hm : goal ∈ w := List.mem_toFinset.mp (by simp [e])
    have hit := List.contains_iff.mpr hm
    change (w.map BitVec.toNat).contains goal.toNat = true
    rw [nContains_eq, hit]
  | succ budget ih =>
    intro k prev before w hle hn ht
    cases k with
    | zero =>
      obtain ⟨e, _⟩ := ht
      have hm : goal ∈ w := List.mem_toFinset.mp (by simp [e])
      have hit : (w.map BitVec.toNat).contains goal.toNat = true := by
        rw [nContains_eq]
        exact List.contains_iff.mpr hm
      simp only [nCanTagP, hit, ite_true] <;> rfl
    | succ k =>
      have h := tagged_live (k+1) _ _ _ ht
      have hc := live_size h
      have card := List.toFinset_card_of_nodup hn
      have hlen : ¬w.length > budget+2 := by omega
      have hs : (w.length == (budget+2) && !(signCover w 0)) = false := by
        by_cases he : w.length = budget+2
        · have tight : w.toFinset.card = (k+1)+1 := by omega
          simp [he, tight_cover h tight hg]
        · simp [he]
      by_cases z : budget = 0
      · have kz : k = 0 := by omega
        subst budget
        subst k
        simp [nCanTagP, nContains_eq, nLast_eq, lastGate_complete hn h]
      · let next (s : Sig) (l : List Sig) :=
          nCanTagP goal.toNat budget s.toNat (w.map BitVec.toNat) (l.map BitVec.toNat)
        have hh : tagScan (checkedChild (budget+1) next) prev before w = true := by
          apply tagScan_complete ht hn
          intro u v hv htag
          have hl := tagged_live _ _ _ _ htag
          have bound := live_size hl
          rw [List.toFinset_card_of_nodup hv] at bound
          have hlen' : ¬v.length > budget+1 := by omega
          have hit := ih k u w v (by omega) hv htag
          simp only [checkedChild, hlen', any_cover hl hg, bne_self_eq_false,
            Bool.false_eq_true, ite_false, next, hit]
        have hscan := nTagScanP_eq (budget+1)
          (fun u v => nCanTagP goal.toNat budget u (w.map BitVec.toNat) v)
          next (fun _ _ => rfl) prev before w
        change (if (w.map BitVec.toNat).contains goal.toNat then true
          else if budget = 0 then nLast goal.toNat (w.map BitVec.toNat)
          else if (w.map BitVec.toNat).length > budget+2 then false
          else if (w.map BitVec.toNat).length == budget+2 &&
            !signFast (signKeys (w.map BitVec.toNat)) 0 then false
          else nTagScanP (budget+1) (fun u v => nCanTagP goal.toNat budget u (w.map BitVec.toNat) v)
            prev.toNat (before.map BitVec.toNat) (w.map BitVec.toNat)) = true
        simp only [nContains_eq, z, List.length_map, hlen, signFast_eq, nSign_eq,
          hs, hscan, hh, ite_false, Bool.false_eq_true, ite_self]

end PEqualNP.Outside.V_meta_127312__k13

namespace PEqualNP.Outside.V_meta_127312__k13

theorem nUnion_perm {w v : List Nat} (p : w.Perm v) : nUnion w = nUnion v := by
  induction p with
  | nil => rfl
  | cons a h ih => simp only [nUnion, ih]
  | swap a b w => simp [nUnion, Nat.or_assoc, Nat.or_left_comm, Nat.or_comm]
  | trans h j ih ij => exact ih.trans ij

theorem nUnion_erase {w : List Nat} {a : Nat} (h : a ∈ w) :
    nUnion w = nEither a ||| nUnion (w.erase a) :=
  nUnion_perm (List.perm_cons_erase h)

theorem any_congr_on {α : Type} (w : List α) (f g : α → Bool)
    (h : ∀ a ∈ w, f a = g a) : w.any f = w.any g := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.any_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

def nTagScanQ (bound : Nat) (next : Nat → List Nat → Bool) (prev : Nat) (before w : List Nat) : Bool :=
  w.any fun a => w.any fun b =>
    if a < b then
      let af := w.erase a
      let bf := w.erase b
      let rest := af.erase b
      let bothMask := nUnion rest
      let maskA := nEither a ||| bothMask
      let maskB := nEither b ||| bothMask
      let maskAB := nEither a ||| maskB
      let test z :=
        forceNat z fun z =>
          if z == 0 || z == fullMask || w.contains z ||
            (z < prev && !before.contains z && a != prev && b != prev) then false
          else
            forceNat (nEither z) fun cut =>
              checkPart bound (next z) z cut (bothMask, rest) ||
              checkPart bound (next z) z cut (maskB, af) ||
              checkPart bound (next z) z cut (maskA, bf) ||
              checkPart bound (next z) z cut (maskAB, w)
      test (a &&& b) || test (a ||| b) || test (a &&& (fullMask - b)) || test ((fullMask-a) &&& b)
    else false

theorem nTagScanQ_eq (bound : Nat) (next : Nat → List Nat → Bool) (prev : Nat) (before w : List Nat) :
    nTagScanQ bound next prev before w = nTagScanP bound next prev before w := by
  unfold nTagScanQ nTagScanP
  apply any_congr_on
  intro a ha
  apply any_congr_on
  intro b hb
  split_ifs with order
  · have ne : a ≠ b := Nat.ne_of_lt order
    have hba : b ∈ w.erase a := (List.mem_erase_of_ne ne.symm).mpr hb
    have hab : a ∈ w.erase b := (List.mem_erase_of_ne ne).mpr ha
    have bmask := nUnion_erase hba
    have amask : nUnion (w.erase b) = nEither a ||| nUnion ((w.erase a).erase b) := by
      rw [nUnion_erase hab, List.erase_comm b a]
    have allmask : nUnion w = nEither a ||| (nEither b ||| nUnion ((w.erase a).erase b)) :=
      (nUnion_erase ha).trans (congrArg (nEither a ||| ·) bmask)
    simp only [stageCut, List.any_cons, List.any_nil, Bool.or_false]
    rw [allmask, amask, bmask]
    have a10 : (1:Nat) ≠ 0 := by decide +kernel
    have a20 : (2:Nat) ≠ 0 := by decide +kernel
    have a21 : (2:Nat) ≠ 1 := by decide +kernel
    have a30 : (3:Nat) ≠ 0 := by decide +kernel
    have a31 : (3:Nat) ≠ 1 := by decide +kernel
    have a32 : (3:Nat) ≠ 2 := by decide +kernel
    simp only [nGate, a10, a20, a21, a30, a31, a32, ite_false, ite_true, Bool.or_assoc]
  · rfl

def nCanTagQ (goal : Nat) : Nat → Nat → List Nat → List Nat → Bool :=
  Nat.rec (fun _ _ w => w.contains goal) fun k next prev before w =>
    if w.contains goal then true
    else if k = 0 then nLast goal w
    else if w.length > k+2 then false
    else if w.length == k+2 && !signFast (signKeys w) 0 then false
    else nTagScanQ (k+1) (fun z v => next z w v) prev before w

theorem nCanTagQ_eq (goal budget prev : Nat) (before w : List Nat) :
    nCanTagQ goal budget prev before w = nCanTagP goal budget prev before w := by
  induction budget generalizing prev before w with
  | zero => rfl
  | succ k ih =>
    have e : (fun z v => nCanTagQ goal k z w v) = fun z v => nCanTagP goal k z w v := by
      funext z v
      exact ih z w v
    change (if w.contains goal then true
      else if k = 0 then nLast goal w
      else if w.length > k+2 then false
      else if w.length == k+2 && !signFast (signKeys w) 0 then false
      else nTagScanQ (k+1) (fun z v => nCanTagQ goal k z w v) prev before w) =
      (if w.contains goal then true
      else if k = 0 then nLast goal w
      else if w.length > k+2 then false
      else if w.length == k+2 && !signFast (signKeys w) 0 then false
      else nTagScanP (k+1) (fun z v => nCanTagP goal k z w v) prev before w)
    simp only [nTagScanQ_eq, e]

end PEqualNP.Outside.V_meta_127312__k13

namespace PEqualNP.Outside.V_meta_127312__k13

abbrev Part := Nat × List Nat

def tryPart (next : List Nat → Bool) (z cut : Nat) (part : Part) : Bool :=
  if cut ||| part.1 != pairMask then false
  else next (z :: part.2)

def nTagScanT (bound : Nat) (next : Nat → List Nat → Bool) (prev : Nat) (before w : List Nat) : Bool :=
  let sz := w.length
  let allowBoth := decide (sz ≤ bound + 1)
  let allowSingle := decide (sz ≤ bound)
  let allowAll := decide (sz + 1 ≤ bound)
  w.any fun a => w.any fun b =>
    if a < b then
      let af := w.erase a
      let bf := w.erase b
      let rest := af.erase b
      let bothMask := nUnion rest
      let maskA := nEither a ||| bothMask
      let maskB := nEither b ||| bothMask
      let maskAB := nEither a ||| maskB
      let test z :=
        forceNat z fun z =>
          if z == 0 || z == fullMask || w.contains z ||
            (z < prev && !before.contains z && a != prev && b != prev) then false
          else
            forceNat (nEither z) fun cut =>
              (allowBoth && tryPart (next z) z cut (bothMask, rest)) ||
              (allowSingle && tryPart (next z) z cut (maskB, af)) ||
              (allowSingle && tryPart (next z) z cut (maskA, bf)) ||
              (allowAll && tryPart (next z) z cut (maskAB, w))
      test (a &&& b) || test (a ||| b) || test (a &&& (fullMask - b)) || test ((fullMask-a) &&& b)
    else false

theorem checkPart_alt (bound : Nat) (next : List Nat → Bool) (z cut : Nat) (p : Part) :
    checkPart bound next z cut p =
      (decide (p.2.length+1 ≤ bound) && tryPart next z cut p) := by
  by_cases h : p.2.length+1 ≤ bound
  · have h' : ¬p.2.length+1 > bound := by omega
    simp [checkPart, tryPart, h, h']
  · have h' : p.2.length+1 > bound := by omega
    simp [checkPart, h, h']

theorem nTagScanT_eq (bound : Nat) (next : Nat → List Nat → Bool) (prev : Nat) (before w : List Nat) :
    nTagScanT bound next prev before w = nTagScanQ bound next prev before w := by
  unfold nTagScanT nTagScanQ
  apply any_congr_on
  intro a ha
  apply any_congr_on
  intro b hb
  split_ifs with order
  · have hba : b ∈ w.erase a := (List.mem_erase_of_ne (Nat.ne_of_lt order).symm).mpr hb
    have lenA := List.length_erase_add_one ha
    have lenB := List.length_erase_add_one hb
    have lenAB := List.length_erase_add_one hba
    have eqAB : ((w.erase a).erase b).length+1 ≤ bound ↔ w.length ≤ bound+1 := by omega
    simp only [checkPart_alt, lenA, lenB, eqAB]
  · rfl

def nCanTagT (goal : Nat) : Nat → Nat → List Nat → List Nat → Bool :=
  Nat.rec (fun _ _ w => w.contains goal) fun k next prev before w =>
    if w.contains goal then true
    else if k = 0 then nLast goal w
    else if w.length > k+2 then false
    else if w.length == k+2 && !signFast (signKeys w) 0 then false
    else nTagScanT (k+1) (fun z v => next z w v) prev before w

theorem nCanTagT_eq (goal budget prev : Nat) (before w : List Nat) :
    nCanTagT goal budget prev before w = nCanTagQ goal budget prev before w := by
  induction budget generalizing prev before w with
  | zero => rfl
  | succ k ih =>
    have e : (fun z v => nCanTagT goal k z w v) = fun z v => nCanTagQ goal k z w v := by
      funext z v
      exact ih z w v
    change (if w.contains goal then true
      else if k = 0 then nLast goal w
      else if w.length > k+2 then false
      else if w.length == k+2 && !signFast (signKeys w) 0 then false
      else nTagScanT (k+1) (fun z v => nCanTagT goal k z w v) prev before w) =
      (if w.contains goal then true
      else if k = 0 then nLast goal w
      else if w.length > k+2 then false
      else if w.length == k+2 && !signFast (signKeys w) 0 then false
      else nTagScanQ (k+1) (fun z v => nCanTagQ goal k z w v) prev before w)
    simp only [nTagScanT_eq, e]

end PEqualNP.Outside.V_meta_127312__k13

namespace PEqualNP.Outside.V_meta_127312__k13

def gateChoice (p : Bool) (yes no : Unit → Bool) : Bool :=
  let branch : Unit → Bool := Bool.rec no yes p
  branch ()

theorem gateChoice_eq (p : Bool) (yes no : Unit → Bool) :
    gateChoice p yes no = (if p then yes () else no ()) := by cases p <;> rfl

theorem blt_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem ble_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  simp

def boolSignCover : List SignKey → Nat → Bool
  | [], seen => seen == pairMask
  | (pos,neg,cover)::rest, seen =>
    gateChoice (seen == pairMask) (fun _ => true) (fun _ =>
      gateChoice ((seen ||| cover) == pairMask)
        (fun _ => boolSignCover rest (seen ||| pos) || boolSignCover rest (seen ||| neg))
        (fun _ => false))

theorem boolSignCover_eq (keys : List SignKey) (seen : Nat) :
    boolSignCover keys seen = signFast keys seen := by
  induction keys generalizing seen with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨p,n,c⟩ := a
    simp only [boolSignCover, signFast, gateChoice_eq, ih, bne]
    by_cases he : seen = pairMask <;> by_cases hc : (seen ||| c) = pairMask <;> simp [he,hc]

def boolPart (next : List Nat → Bool) (z cut : Nat) (part : Part) : Bool :=
  gateChoice ((cut ||| part.1) == pairMask) (fun _ => next (z :: part.2)) (fun _ => false)

theorem boolPart_eq (next : List Nat → Bool) (z cut : Nat) (part : Part) :
    boolPart next z cut part = tryPart next z cut part := by
  simp only [boolPart, tryPart, gateChoice_eq, bne]
  by_cases he : (cut ||| part.1) = pairMask <;> simp [he]

def nTagScanB (bound : Nat) (next : Nat → List Nat → Bool) (prev : Nat) (before w : List Nat) : Bool :=
  let sz := w.length
  let allowBoth := Nat.ble sz (bound + 1)
  let allowSingle := Nat.ble sz bound
  let allowAll := Nat.ble (sz + 1) bound
  w.any fun a => w.any fun b =>
    gateChoice (Nat.blt a b) (fun _ =>
      let af := w.erase a
      let bf := w.erase b
      let rest := af.erase b
      let bothMask := nUnion rest
      let maskA := nEither a ||| bothMask
      let maskB := nEither b ||| bothMask
      let maskAB := nEither a ||| maskB
      let test z :=
        forceNat z fun z =>
          gateChoice (z == 0 || z == fullMask || w.contains z ||
            (Nat.blt z prev && !before.contains z && a != prev && b != prev))
            (fun _ => false) (fun _ =>
              forceNat (nEither z) fun cut =>
                (allowBoth && boolPart (next z) z cut (bothMask, rest)) ||
                (allowSingle && boolPart (next z) z cut (maskB, af)) ||
                (allowSingle && boolPart (next z) z cut (maskA, bf)) ||
                (allowAll && boolPart (next z) z cut (maskAB, w)))
      test (a &&& b) || test (a ||| b) || test (a &&& (fullMask - b)) || test ((fullMask-a) &&& b))
    (fun _ => false)

theorem nTagScanB_eq (bound : Nat) (next : Nat → List Nat → Bool) (prev : Nat) (before w : List Nat) :
    nTagScanB bound next prev before w = nTagScanT bound next prev before w := by
  simp only [nTagScanB, nTagScanT, gateChoice_eq, blt_decide, ble_decide,
    decide_eq_true_eq, boolPart_eq]

def nCanTagB (goal : Nat) : Nat → Nat → List Nat → List Nat → Bool :=
  Nat.rec (fun _ _ w => w.contains goal) fun k next prev before w =>
    gateChoice (w.contains goal) (fun _ => true) (fun _ =>
      gateChoice (k == 0) (fun _ => nLast goal w) (fun _ =>
        gateChoice (Nat.blt (k+2) w.length) (fun _ => false) (fun _ =>
          gateChoice (w.length == k+2 && !boolSignCover (signKeys w) 0) (fun _ => false) (fun _ =>
            nTagScanB (k+1) (fun z v => next z w v) prev before w))))

theorem nCanTagB_eq (goal budget prev : Nat) (before w : List Nat) :
    nCanTagB goal budget prev before w = nCanTagT goal budget prev before w := by
  induction budget generalizing prev before w with
  | zero => rfl
  | succ k ih =>
    have e : (fun z v => nCanTagB goal k z w v) = fun z v => nCanTagT goal k z w v := by
      funext z v
      exact ih z w v
    change gateChoice (w.contains goal) (fun _ => true) (fun _ =>
      gateChoice (k == 0) (fun _ => nLast goal w) (fun _ =>
        gateChoice (Nat.blt (k+2) w.length) (fun _ => false) (fun _ =>
          gateChoice (w.length == k+2 && !boolSignCover (signKeys w) 0) (fun _ => false) (fun _ =>
            nTagScanB (k+1) (fun z v => nCanTagB goal k z w v) prev before w)))) =
      (if w.contains goal then true
      else if k = 0 then nLast goal w
      else if w.length > k+2 then false
      else if w.length == k+2 && !signFast (signKeys w) 0 then false
      else nTagScanT (k+1) (fun z v => nCanTagT goal k z w v) prev before w)
    simp only [gateChoice_eq, beq_iff_eq, blt_decide, decide_eq_true_eq,
      boolSignCover_eq, nTagScanB_eq, e]

end PEqualNP.Outside.V_meta_127312__k13

namespace PEqualNP.Outside.V_meta_127312__k13

abbrev Frame := Sig × List Sig

def frameChoices (prev : Sig) (before w : List Sig) (a b : Sig) (d : Nat) : List Frame :=
  let z := bin d a b
  if z == zero || z == one || w.contains z ||
    (z.toNat < prev.toNat && !before.contains z && a != prev && b != prev) then []
  else
    let c := w.erase a
    let e := w.erase b
    [(z, (z :: c.erase b)), (z, (z :: c)), (z, (z :: e)), (z, (z :: w))]

def frameChildren (prev : Sig) (before w : List Sig) : List Frame :=
  w.flatMap fun a => w.flatMap fun b =>
    if a.toNat < b.toNat then [0,1,2,3].flatMap (frameChoices prev before w a b) else []

theorem tagScan_frames (next : Sig → List Sig → Bool) (prev : Sig) (before w : List Sig) :
    tagScan next prev before w = (frameChildren prev before w).any (fun v => next v.1 v.2) := by
  have hc (a b : Sig) (d : Nat) :
      (frameChoices prev before w a b d).any (fun v => next v.1 v.2) =
        (let z := bin d a b
         if z == zero || z == one || w.contains z ||
            (z.toNat < prev.toNat && !before.contains z && a != prev && b != prev) then false else
           next z (z :: (w.erase a).erase b) || next z (z :: w.erase a) ||
           next z (z :: w.erase b) || next z (z :: w)) := by
    simp only [frameChoices]
    split_ifs <;> simp [Bool.or_assoc]
  simp only [tagScan, frameChildren, List.any_flatMap]
  congr 1
  funext a
  congr 1
  funext b
  split_ifs <;> simp only [List.any_flatMap, hc, List.any_nil]

def branchRows (goal : Sig) (budget : Nat) (prev : Sig) (before w : List Sig) : List Frame :=
  (((frameChildren prev before w).map (fun v => (v.1, canonical v.2))).filter
    (fun v => isViable goal budget v.2)).eraseDups

theorem tagChild {goal : Sig} {k budget : Nat} {prev : Sig} {before w : List Sig}
    (hg : ∀ r, rises true goal r = true) (hk : k ≤ budget)
    (h : Tagged goal (k+1) w.toFinset prev before.toFinset) (hn : w.Nodup) :
    ∃ v ∈ branchRows goal budget prev before w,
      v.2.Nodup ∧ Tagged goal k v.2.toFinset v.1 w.toFinset := by
  classical
  let valid (z : Sig) (v : List Sig) :=
    decide (v.Nodup ∧ Tagged goal k v.toFinset z w.toFinset)
  have ok := tagScan_complete h hn valid (fun z v hv ht => by simp [valid,hv,ht])
  rw [tagScan_frames, List.any_eq_true] at ok
  obtain ⟨v, hv, hvok⟩ := ok
  have good : v.2.Nodup ∧ Tagged goal k v.2.toFinset v.1 w.toFinset := by
    simpa [valid] using hvok
  have nd := canonical_nodup good.1
  have tagged : Tagged goal k (canonical v.2).toFinset v.1 w.toFinset := by
    rw [canonical_finset]
    exact good.2
  refine ⟨(v.1, canonical v.2), ?_, nd, tagged⟩
  simp only [branchRows, List.mem_eraseDups, List.mem_filter, List.mem_map]
  exact ⟨⟨v, hv, rfl⟩, viable_of_live hg hk nd (tagged_live _ _ _ _ tagged)⟩

theorem closeTagged {goal : Sig} {budget : Nat} {prev : Sig} {before w : List Sig}
    (hg : ∀ r, rises true goal r = true) (ht : w.contains goal = false)
    (tail : ∀ v ∈ branchRows goal budget prev before w, ∀ n ≤ budget, v.2.Nodup →
      ¬ Tagged goal n v.2.toFinset v.1 w.toFinset)
    (k : Nat) (hk : k ≤ budget+1) (hn : w.Nodup) :
    ¬ Tagged goal k w.toFinset prev before.toFinset := by
  intro run
  cases k with
  | zero =>
    obtain ⟨e, _⟩ := run
    have hm : goal ∈ w := List.mem_toFinset.mp (by simp [e])
    simp [hm] at ht
  | succ k =>
    obtain ⟨v,hv,hnd,hlv⟩ := tagChild (budget := budget) hg (by omega) run hn
    exact tail v hv k (by omega) hnd hlv

def fastRejected (goal : Sig) (budget : Nat) (before : List Sig) (states : List Frame) : Bool :=
  states.all (fun v => !nCanTagB goal.toNat budget v.1.toNat (before.map BitVec.toNat)
    (v.2.map BitVec.toNat))

theorem closeTaggedLeaf {goal : Sig} {budget : Nat} {before : List Sig} {states : List Frame}
    (hg : ∀ r, rises true goal r = true) (closed : fastRejected goal budget before states = true)
    (v : Frame) (hv : v ∈ states) (k : Nat) (hk : k ≤ budget) (hn : v.2.Nodup) :
    ¬Tagged goal k v.2.toFinset v.1 before.toFinset := by
  intro run
  have yes := nCanTagP_complete hg budget k v.1 before v.2 hk hn run
  have no := List.all_eq_true.mp closed v hv
  rw [nCanTagB_eq, nCanTagT_eq, nCanTagQ_eq, yes] at no
  exact Bool.noConfusion no

theorem fastRejected_append (goal : Sig) (k : Nat) (before : List Sig) (l r : List Frame) :
    fastRejected goal k before (l ++ r) =
      (fastRejected goal k before l && fastRejected goal k before r) := by
  simp only [fastRejected, List.all_append]

end PEqualNP.Outside.V_meta_127312__k13
namespace PEqualNP.Outside.V_meta_127312__k13

def wire000 : Sig := word 0x10031d0
def wire001 : Sig := word 0x4040408
def wire002 : Sig := word 0x14180624
def wire003 : Sig := word 0x4a46000a
def wire004 : Sig := word 0x220050004c0
def wire005 : Sig := word 0x32014000620
def wire006 : Sig := word 0x4140826480a
def wire007 : Sig := word 0x41410204a20
def wire008 : Sig := word 0x41414040628
def wire009 : Sig := word 0x842011800c4
def wire010 : Sig := word 0x8c2010031d0
def wire011 : Sig := word 0x94210180224
def wire012 : Sig := word 0xb62010000c0
def wire013 : Sig := word 0xb62151806e4
def wire014 : Sig := word 0x48c200000000
def wire015 : Sig := word 0x851410000220
def wire016 : Sig := word 0x89c200000000
def wire017 : Sig := word 0x2000800043118
def wire018 : Sig := word 0x20228010031d0
def wire019 : Sig := word 0x2022804040408
def wire020 : Sig := word 0x20228050435d8
def wire021 : Sig := word 0x20b6a151c37fc
def wire022 : Sig := word 0x2808800003110
def wire023 : Sig := word 0x2832800000000
def wire024 : Sig := word 0x2841c00040008
def wire025 : Sig := word 0x2873c14040628
def wire026 : Sig := word 0x2873c150437f8
def wire027 : Sig := word 0x28bea010031d0
def wire028 : Sig := word 0x28bea050435d8
def wire029 : Sig := word 0x28bea151837f4
def wire030 : Sig := word 0x28f7e151c06ec
def wire031 : Sig := word 0x28ffe150437f8
def wire032 : Sig := word 0x4000010180224
def wire033 : Sig := word 0x4084200180004
def wire034 : Sig := word 0x8000000180004
def wire035 : Sig := word 0x8008000003110
def wire036 : Sig := word 0x8041400040008
def wire037 : Sig := word 0x8041410180224
def wire038 : Sig := word 0x80414141c062c
def wire039 : Sig := word 0x808c200180004
def wire040 : Sig := word 0x808c2011831d4
def wire041 : Sig := word 0x80be2151837f4
def wire042 : Sig := word 0x80cd6151c37fc
def wire043 : Sig := word 0x80f76151c06ec
def wire044 : Sig := word 0x8849400000000
def wire045 : Sig := word 0x88dd610180224
def wire046 : Sig := word 0x88dd6111833f4
def wire047 : Sig := word 0x88dd6141c062c
def wire048 : Sig := word 0x88ff6151806e4
def wire049 : Sig := word 0xa063c151c37fc
def wire050 : Sig := word 0xa0aea051c35dc
def wire051 : Sig := word 0xa849c00043118
def wire052 : Sig := word 0xa849c141c373c
def wire053 : Sig := word 0xa86bc050435d8
def wire054 : Sig := word 0xa873c141c062c
def wire055 : Sig := word 0xa87bc14043738
def wire056 : Sig := word 0xa8bea011831d4
def wire057 : Sig := word 0xa8cde011c31dc
def wire058 : Sig := word 0xa8dde101c333c
def wire059 : Sig := word 0xa8ffe010431d8
def wire060 : Sig := word 0xa8ffe111833f4
def wire061 : Sig := word 0xa8ffe141c062c
def wire062 : Sig := word 0xa8ffe151c37fc
def wire063 : Sig := word 0x20000142400000
def wire064 : Sig := word 0x24000100180004
def wire065 : Sig := word 0x800220010000c0
def wire066 : Sig := word 0x800842010000c0
def wire067 : Sig := word 0xa00001010000c0
def wire068 : Sig := word 0xa4000100000000
def wire069 : Sig := word 0xa40843011800c4
def wire070 : Sig := word 0xa40b63151806e4
def wire071 : Sig := word 0xac08c3011831d4
def wire072 : Sig := word 0xae8fff151c37fc
def wire073 : Sig := word 0x140100042403110
def wire074 : Sig := word 0x140508000003110
def wire075 : Sig := word 0x1c01000010031d0
def wire076 : Sig := word 0x1c0500000000000
def wire077 : Sig := word 0x1c058c2010031d0
def wire078 : Sig := word 0x1c2dbea010031d0
def wire079 : Sig := word 0x1c858c2011831d4
def wire080 : Sig := word 0x1cadffe151c37fc
def wire081 : Sig := word 0x1e0100142400000
def wire082 : Sig := word 0x1e01001434031d0
def wire083 : Sig := word 0x1e058c3434031d0
def wire084 : Sig := word 0x1e21229474435d8
def wire085 : Sig := word 0x1e41843435831d4
def wire086 : Sig := word 0x1e458c3011831d4
def wire087 : Sig := word 0x1e818c3435831d4
def wire088 : Sig := word 0x1ea9fff575c37fc
def wire089 : Sig := word 0x600000008224802
def wire090 : Sig := word 0x60000000c06040a
def wire091 : Sig := word 0x600000014000620
def wire092 : Sig := word 0x600022004000400
def wire093 : Sig := word 0x60004141c264e2a
def wire094 : Sig := word 0x602873c1c264e2a
def wire095 : Sig := word 0x60804141c3e4e2e
def wire096 : Sig := word 0x60a8ffe1d3e7ffe
def wire097 : Sig := word 0x620000104000400
def wire098 : Sig := word 0x62000014a420002
def wire099 : Sig := word 0x62000014e46040a
def wire100 : Sig := word 0x62004155e664e2a
def wire101 : Sig := word 0x62202294f4635da
def wire102 : Sig := word 0x624000100000000
def wire103 : Sig := word 0x624000114180624
def wire104 : Sig := word 0x62400015e5e062e
def wire105 : Sig := word 0x62404151c3e4e2e
def wire106 : Sig := word 0x6240b63151806e4
def wire107 : Sig := word 0x62804155e5e062e
def wire108 : Sig := word 0x62a8fff5f5e37fe
def wire109 : Sig := word 0x62c0415141c062c
def wire110 : Sig := word 0x62e8fff151c37fc
def wire111 : Sig := word 0x6a0000100000000
def wire112 : Sig := word 0x6a00221050004c0
def wire113 : Sig := word 0x6a002214f4604ca
def wire114 : Sig := word 0x6a00b63151806e4
def wire115 : Sig := word 0x6a20229050435d8
def wire116 : Sig := word 0x6a40221151806e4
def wire117 : Sig := word 0x6a40843151806e4
def wire118 : Sig := word 0x6a40a63051804c4
def wire119 : Sig := word 0x6aa8fff151c37fc
def wire120 : Sig := word 0x7e010014f4635da
def wire121 : Sig := word 0x7e01221474035d0
def wire122 : Sig := word 0x800210090000220
def wire123 : Sig := word 0x800232080000000
def wire124 : Sig := word 0x800294280000000
def wire125 : Sig := word 0x804200080000000
def wire126 : Sig := word 0x804294290180224
def wire127 : Sig := word 0x8042b62951806e4
def wire128 : Sig := word 0x80cadd690180224
def wire129 : Sig := word 0x80eaffe951c37fc
def wire130 : Sig := word 0x880200080000000
def wire131 : Sig := word 0x8802b62810000c0
def wire132 : Sig := word 0x8802b62951806e4
def wire133 : Sig := word 0x882abea810031d0
def wire134 : Sig := word 0x8842b62911802e4
def wire135 : Sig := word 0x88aaffe951c37fc
def wire136 : Sig := word 0x8a42943911802e4
def wire137 : Sig := word 0x8a42b63811800c4
def wire138 : Sig := word 0x9c07be2810031d0
def wire139 : Sig := word 0xe00200080000000
def wire140 : Sig := word 0xe00232094000620
def wire141 : Sig := word 0xe0027349c264e2a
def wire142 : Sig := word 0xe002b62951806e4
def wire143 : Sig := word 0xe02a73c94040628
def wire144 : Sig := word 0xe042b6294180624
def wire145 : Sig := word 0xe0aaffe951c37fc
def wire146 : Sig := word 0xe24232194180624
def wire147 : Sig := word 0xe24294394180624
def wire148 : Sig := word 0xe802b62950006e0
def wire149 : Sig := word 0xea02321950006e0
def wire150 : Sig := word 0xea02b63850004c0
def wire151 : Sig := word 0xea4200180000000
def wire152 : Sig := word 0xea4200194180624
def wire153 : Sig := word 0xea42221850004c0
def wire154 : Sig := word 0xea4232194000620
def wire155 : Sig := word 0xea42843811800c4
def wire156 : Sig := word 0xea4294390180224
def wire157 : Sig := word 0xea42b63810000c0
def wire158 : Sig := word 0xea42b63951806e4
def wire159 : Sig := word 0xea42b63df5e06ee
def wire160 : Sig := word 0xea42f779d3e4eee
def wire161 : Sig := word 0xea62b6b951c37fc
def wire162 : Sig := word 0xea6abeb951837f4
def wire163 : Sig := word 0xea6af7f951c06ec
def wire164 : Sig := word 0xeac2be3951837f4
def wire165 : Sig := word 0xeac2f77951c06ec
def wire166 : Sig := word 0xeacaff7951806e4
def wire167 : Sig := word 0xeaeafff951c37fc
def wire168 : Sig := word 0xfe43b63d75837f4
def wire169 : Sig := word 0xfe47be3951837f4
def wire170 : Sig := word 0x100300080806000a
def wire171 : Sig := word 0x1003022800000000
def wire172 : Sig := word 0x114110004a420002
def wire173 : Sig := word 0x1143100800003110
def wire174 : Sig := word 0x114310084a46311a
def wire175 : Sig := word 0x114312284f4635da
def wire176 : Sig := word 0x114b949c4a46311a
def wire177 : Sig := word 0x114b9ffe5f5e37fe
def wire178 : Sig := word 0x11c1100000000000
def wire179 : Sig := word 0x11c31228010031d0
def wire180 : Sig := word 0x11c31228050435d8
def wire181 : Sig := word 0x11c312284b4631da
def wire182 : Sig := word 0x11c35aea010031d0
def wire183 : Sig := word 0x11c39bea010031d0
def wire184 : Sig := word 0x11cb9ffe151c37fc
def wire185 : Sig := word 0x11e310094b4631da
def wire186 : Sig := word 0x11e31229434031d0
def wire187 : Sig := word 0x1601000008020002
def wire188 : Sig := word 0x160302280c06040a
def wire189 : Sig := word 0x160302280d0635da
def wire190 : Sig := word 0x1603063c1c264e2a
def wire191 : Sig := word 0x1603873c1c06062a
def wire192 : Sig := word 0x160b8ffe1d1e37fe
def wire193 : Sig := word 0x162302294e46040a
def wire194 : Sig := word 0x16a302290d0604ca
def wire195 : Sig := word 0x174312284e46351a
def wire196 : Sig := word 0x176310094e46351a
def wire197 : Sig := word 0x17c312280d0635da
def wire198 : Sig := word 0x17e110014a420002
def wire199 : Sig := word 0x17e110014b4231d2
def wire200 : Sig := word 0x17e110014e46040a
def wire201 : Sig := word 0x17e112214f4204c2
def wire202 : Sig := word 0x17e310094a46311a
def wire203 : Sig := word 0x17e31229050035d0
def wire204 : Sig := word 0x17e312294b4231d2
def wire205 : Sig := word 0x17e312294e46040a
def wire206 : Sig := word 0x17e312294f4635da
def wire207 : Sig := word 0x17e3163d5f667ffa
def wire208 : Sig := word 0x17e31b6b5f5e37fe
def wire209 : Sig := word 0x17e35aeb4f4635da
def wire210 : Sig := word 0x17e3973d5f4637fa
def wire211 : Sig := word 0x17e39beb4f4635da
def wire212 : Sig := word 0x17e712295f5e37fe
def wire213 : Sig := word 0x17e71a6b4f5e35de
def wire214 : Sig := word 0x17eb163d5f5e37fe
def wire215 : Sig := word 0x17eb1aeb4f5e35de
def wire216 : Sig := word 0x17eb96bd4f4635da
def wire217 : Sig := word 0x17eb9fff5f5e37fe
def wire218 : Sig := word 0x19c33b6a810031d0
def wire219 : Sig := word 0x1e0323289c06062a
def wire220 : Sig := word 0x1ea72b6b9d1e06ee
def wire221 : Sig := word 0x1fe33329df4637fa
def wire222 : Sig := word 0x1fe33b6bcf4635da
def wire223 : Sig := word 0x1fe53001ca420002
def wire224 : Sig := word 0x1fe53b63df5a06e6
def wire225 : Sig := word 0x1fe73229cf4635da
def wire226 : Sig := word 0x1fe73b6b951837f4
def wire227 : Sig := word 0x1fe73b6bdf5e37fe
def wire228 : Sig := word 0x1fefbfffdf5e37fe
def wire229 : Sig := word 0x201000004a624802
def wire230 : Sig := word 0x2014000000204800
def wire231 : Sig := word 0x2014400000000000
def wire232 : Sig := word 0x2018000042400000
def wire233 : Sig := word 0x2018041400204800
def wire234 : Sig := word 0x201804144a66480a
def wire235 : Sig := word 0x201804145e7e4e2e
def wire236 : Sig := word 0x2018408000000000
def wire237 : Sig := word 0x201a849c4a66791a
def wire238 : Sig := word 0x201a8ffe5f7e7ffe
def wire239 : Sig := word 0x201c000000180004
def wire240 : Sig := word 0x201c041410384a24
def wire241 : Sig := word 0x201c0414143c4e2c
def wire242 : Sig := word 0x201c04145a7e4a2e
def wire243 : Sig := word 0x201c48c200180004
def wire244 : Sig := word 0x201c48c2011831d4
def wire245 : Sig := word 0x201c4cd610384a24
def wire246 : Sig := word 0x201c8dd610384a24
def wire247 : Sig := word 0x201ccdd610180224
def wire248 : Sig := word 0x201e8ffe153c7ffc
def wire249 : Sig := word 0x201ecffe151c37fc
def wire250 : Sig := word 0x2034000142400000
def wire251 : Sig := word 0x203c000142580004
def wire252 : Sig := word 0x203c04154a7e480e
def wire253 : Sig := word 0x203c041552784a24
def wire254 : Sig := word 0x203c0415565c062c
def wire255 : Sig := word 0x203c08c3435831d4
def wire256 : Sig := word 0x203c48c342580004
def wire257 : Sig := word 0x203e8fff575c37fc
def wire258 : Sig := word 0x20bc0843435800c4
def wire259 : Sig := word 0x20bc48c3011800c4
def wire260 : Sig := word 0x2150500042400000
def wire261 : Sig := word 0x2158508042403110
def wire262 : Sig := word 0x215854944a66791a
def wire263 : Sig := word 0x215858c2435831d4
def wire264 : Sig := word 0x215ad49c42443118
def wire265 : Sig := word 0x215adffe575c37fc
def wire266 : Sig := word 0x215c58c242583114
def wire267 : Sig := word 0x217c508142583114
def wire268 : Sig := word 0x21d858c2434031d0
def wire269 : Sig := word 0x21dc58c2011831d4
def wire270 : Sig := word 0x21f4500142400000
def wire271 : Sig := word 0x21f45001434031d0
def wire272 : Sig := word 0x21f45843435800c4
def wire273 : Sig := word 0x21f458c3434031d0
def wire274 : Sig := word 0x21f85081434031d0
def wire275 : Sig := word 0x21fc1001435831d4
def wire276 : Sig := word 0x21fc500142580004
def wire277 : Sig := word 0x21fc508142403110
def wire278 : Sig := word 0x21fc58c342580004
def wire279 : Sig := word 0x21fc58c3435831d4
def wire280 : Sig := word 0x21fc5be3575837f4
def wire281 : Sig := word 0x21fc5cd74b7e79de
def wire282 : Sig := word 0x21fc5cd753787bf4
def wire283 : Sig := word 0x21fc5cd7575c37fc
def wire284 : Sig := word 0x21fcddd7535833f4
def wire285 : Sig := word 0x21fe5aeb475c35dc
def wire286 : Sig := word 0x21fedbeb435831d4
def wire287 : Sig := word 0x21fedcdf435c31dc
def wire288 : Sig := word 0x21fedfff575c37fc
def wire289 : Sig := word 0x261804145e664e2a
def wire290 : Sig := word 0x261c04141c3e4e2e
def wire291 : Sig := word 0x263400014a624802
def wire292 : Sig := word 0x263400014e664c0a
def wire293 : Sig := word 0x263400015e7a4e26
def wire294 : Sig := word 0x263404155e664e2a
def wire295 : Sig := word 0x263804154e664c0a
def wire296 : Sig := word 0x263c00014a7a4806
def wire297 : Sig := word 0x263c00014e5e040e
def wire298 : Sig := word 0x263c000156580624
def wire299 : Sig := word 0x263c041514384e24
def wire300 : Sig := word 0x263c04154a66480a
def wire301 : Sig := word 0x263c04155a7a4a26
def wire302 : Sig := word 0x263c04155e7e4e2e
def wire303 : Sig := word 0x263c0cd75f7e7ffe
def wire304 : Sig := word 0x263c0f775f7e4eee
def wire305 : Sig := word 0x263c4cd75e7e4e2e
def wire306 : Sig := word 0x263c8dd75e7e4e2e
def wire307 : Sig := word 0x263e063d5f7e7ffe
def wire308 : Sig := word 0x263e849d5e7e7f3e
def wire309 : Sig := word 0x263e873d5e7e4e2e
def wire310 : Sig := word 0x263e8fff5f7e7ffe
def wire311 : Sig := word 0x26bc06355f7e4eee
def wire312 : Sig := word 0x26bc0c575f7e4eee
def wire313 : Sig := word 0x277c54955e7e7f3e
def wire314 : Sig := word 0x27f450014a624802
def wire315 : Sig := word 0x27fc14155f7e7ffe
def wire316 : Sig := word 0x27fc54155e7e4e2e
def wire317 : Sig := word 0x27fc58c34b7a79d6
def wire318 : Sig := word 0x27fc58c34f5e35de
def wire319 : Sig := word 0x27fc58c3575837f4
def wire320 : Sig := word 0x27fc5ae3475835d4
def wire321 : Sig := word 0x27fc5cd75f7e7ffe
def wire322 : Sig := word 0x27fedfff5f7e7ffe
def wire323 : Sig := word 0x281c2d5690384a24
def wire324 : Sig := word 0x281c69c290180224
def wire325 : Sig := word 0x29fc79c3d35833f4
def wire326 : Sig := word 0x29fc7be3c35831d4
def wire327 : Sig := word 0x2e3c2735de7e4e2e
def wire328 : Sig := word 0x2e3c2d57de7e4e2e
def wire329 : Sig := word 0x2eb42001ca624802
def wire330 : Sig := word 0x2eb42b63df7a4ee6
def wire331 : Sig := word 0x2ebc2415de7e4e2e
def wire332 : Sig := word 0x2ebc2b63d75806e4
def wire333 : Sig := word 0x2ebc2f7795384ee4
def wire334 : Sig := word 0x2ebc2f77df7e4eee
def wire335 : Sig := word 0x2ebc6be3951806e4
def wire336 : Sig := word 0x2ebeafffdf7e7ffe
def wire337 : Sig := word 0x2ff47001c2400000
def wire338 : Sig := word 0x2ff47b63d75806e4
def wire339 : Sig := word 0x2ffc78c3c35831d4
def wire340 : Sig := word 0x2ffc7be3d75837f4
def wire341 : Sig := word 0x2ffc7ff7df7e7ffe
def wire342 : Sig := word 0x2ffeffffd75c37fc
def wire343 : Sig := word 0x315b141c4a66791a
def wire344 : Sig := word 0x315b50884a46311a
def wire345 : Sig := word 0x31ff58cb4b5e31de
def wire346 : Sig := word 0x31ff5aeb435831d4
def wire347 : Sig := word 0x363f063d5e7e4e2e
def wire348 : Sig := word 0x377f141d5e7e7f3e
def wire349 : Sig := word 0x37f510014a624802
def wire350 : Sig := word 0x37f550014a420002
def wire351 : Sig := word 0x37f712294f667dda
def wire352 : Sig := word 0x37f752294f4635da
def wire353 : Sig := word 0x37fb163d4f667dda
def wire354 : Sig := word 0x37fb52a94f4635da
def wire355 : Sig := word 0x37fd14155e7e4e2e
def wire356 : Sig := word 0x37fd58c34b5a31d6
def wire357 : Sig := word 0x37ff12294f5e35de
def wire358 : Sig := word 0x37ff163d5f7e7ffe
def wire359 : Sig := word 0x37ff5aeb4f5e35de
def wire360 : Sig := word 0x37ff5eff5f7e7ffe
def wire361 : Sig := word 0x37ff9fff5f7e7ffe
def wire362 : Sig := word 0x37ffdfff5f5e37fe
def wire363 : Sig := word 0x3fff3f7fdf7e7ffe
def wire364 : Sig := word 0x3fff7bebdf5e37fe

def frame00 : Frame := (wire069, [wire062, wire069, wire158, wire206, wire279, wire302])

def block00_00 : List Frame := [
  (wire009, [wire009, wire062, wire158, wire206, wire279, wire302]),
  (wire009, [wire009, wire062, wire069, wire158, wire206, wire279, wire302]),
  (wire072, [wire062, wire072, wire158, wire206, wire279, wire302]),
  (wire072, [wire062, wire069, wire072, wire158, wire206, wire279, wire302]),
  (wire055, [wire055, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject00_00 : fastRejected smallTarget 7 frame00.2 block00_00 = true := by
  decide +kernel

def block00_01 : List Frame := [
  (wire055, [wire055, wire062, wire069, wire158, wire206, wire279, wire302]),
  (wire068, [wire062, wire068, wire158, wire206, wire279, wire302]),
  (wire068, [wire062, wire068, wire069, wire158, wire206, wire279, wire302]),
  (wire167, [wire062, wire069, wire158, wire167, wire206, wire279, wire302]),
  (wire151, [wire062, wire069, wire151, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject00_01 : fastRejected smallTarget 7 frame00.2 block00_01 = true := by
  decide +kernel

def block00_02 : List Frame := [
  (wire217, [wire062, wire069, wire158, wire206, wire217, wire279, wire302]),
  (wire198, [wire062, wire069, wire158, wire198, wire206, wire279, wire302]),
  (wire288, [wire062, wire069, wire158, wire206, wire279, wire288, wire302]),
  (wire270, [wire062, wire069, wire158, wire206, wire270, wire279, wire302]),
  (wire310, [wire062, wire069, wire158, wire206, wire279, wire302, wire310])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject00_02 : fastRejected smallTarget 7 frame00.2 block00_02 = true := by
  decide +kernel

def block00_03 : List Frame := [
  (wire291, [wire062, wire069, wire158, wire206, wire279, wire291, wire302]),
  (wire140, [wire062, wire140, wire158, wire206, wire279, wire302]),
  (wire140, [wire062, wire069, wire140, wire206, wire279, wire302]),
  (wire140, [wire062, wire069, wire140, wire158, wire206, wire279, wire302]),
  (wire067, [wire062, wire067, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject00_03 : fastRejected smallTarget 7 frame00.2 block00_03 = true := by
  decide +kernel

def block00_04 : List Frame := [
  (wire067, [wire062, wire067, wire069, wire158, wire206, wire279, wire302]),
  (wire213, [wire062, wire158, wire206, wire213, wire279, wire302]),
  (wire213, [wire062, wire069, wire158, wire206, wire213, wire279, wire302]),
  (wire033, [wire033, wire062, wire158, wire206, wire279, wire302]),
  (wire033, [wire033, wire062, wire069, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject00_04 : fastRejected smallTarget 7 frame00.2 block00_04 = true := by
  decide +kernel

def block00_05 : List Frame := [
  (wire195, [wire062, wire158, wire195, wire206, wire279, wire302]),
  (wire195, [wire062, wire069, wire158, wire195, wire206, wire279, wire302]),
  (wire261, [wire062, wire158, wire206, wire261, wire279, wire302]),
  (wire261, [wire062, wire069, wire158, wire206, wire261, wire302]),
  (wire261, [wire062, wire069, wire158, wire206, wire261, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject00_05 : fastRejected smallTarget 7 frame00.2 block00_05 = true := by
  decide +kernel

def block00_06 : List Frame := [
  (wire064, [wire062, wire064, wire158, wire206, wire279, wire302]),
  (wire064, [wire062, wire064, wire069, wire158, wire206, wire279, wire302]),
  (wire312, [wire062, wire158, wire206, wire279, wire302, wire312]),
  (wire312, [wire062, wire069, wire158, wire206, wire279, wire302, wire312]),
  (wire066, [wire062, wire066, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject00_06 : fastRejected smallTarget 7 frame00.2 block00_06 = true := by
  decide +kernel

def block00_07 : List Frame := [
  (wire066, [wire062, wire066, wire069, wire158, wire206, wire279, wire302]),
  (wire289, [wire062, wire158, wire206, wire279, wire289, wire302]),
  (wire289, [wire062, wire069, wire158, wire206, wire279, wire289, wire302]),
  (wire112, [wire062, wire069, wire112, wire158, wire206, wire279, wire302]),
  (wire227, [wire062, wire069, wire158, wire206, wire227, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject00_07 : fastRejected smallTarget 7 frame00.2 block00_07 = true := by
  decide +kernel

def block00_08 : List Frame := [
  (wire126, [wire062, wire069, wire126, wire158, wire206, wire279, wire302]),
  (wire174, [wire062, wire069, wire158, wire174, wire206, wire279, wire302]),
  (wire340, [wire062, wire069, wire206, wire302, wire340]),
  (wire340, [wire062, wire069, wire206, wire279, wire302, wire340]),
  (wire340, [wire062, wire069, wire158, wire206, wire302, wire340])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject00_08 : fastRejected smallTarget 7 frame00.2 block00_08 = true := by
  decide +kernel

def block00_09 : List Frame := [
  (wire340, [wire062, wire069, wire158, wire206, wire279, wire302, wire340]),
  (wire103, [wire062, wire069, wire103, wire158, wire206, wire279, wire302]),
  (wire334, [wire062, wire069, wire158, wire206, wire279, wire302, wire334]),
  (wire131, [wire062, wire069, wire131, wire158, wire206, wire279, wire302]),
  (wire234, [wire062, wire069, wire158, wire206, wire234, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject00_09 : fastRejected smallTarget 7 frame00.2 block00_09 = true := by
  decide +kernel

def block00_10 : List Frame := [
  (wire082, [wire062, wire069, wire082, wire158, wire206, wire279, wire302]),
  (wire359, [wire062, wire069, wire158, wire206, wire279, wire302, wire359]),
  (wire188, [wire062, wire069, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire062, wire069, wire158, wire206, wire243, wire279, wire302]),
  (wire099, [wire062, wire069, wire099, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject00_10 : fastRejected smallTarget 7 frame00.2 block00_10 = true := by
  decide +kernel

def block00_11 : List Frame := [
  (wire358, [wire062, wire069, wire158, wire206, wire279, wire302, wire358]),
  (wire179, [wire062, wire069, wire158, wire179, wire206, wire279, wire302]),
  (wire240, [wire062, wire069, wire158, wire206, wire240, wire279, wire302]),
  (wire251, [wire062, wire069, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire062, wire069, wire158, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject00_11 : fastRejected smallTarget 7 frame00.2 block00_11 = true := by
  decide +kernel

def block00_12 : List Frame := [
  (wire077, [wire062, wire069, wire077, wire158, wire206, wire279, wire302]),
  (wire093, [wire062, wire069, wire093, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject00_12 : fastRejected smallTarget 7 frame00.2 block00_12 = true := by
  decide +kernel

def children00 : List Frame := ([block00_00, block00_01, block00_02, block00_03, block00_04, block00_05, block00_06, block00_07, block00_08, block00_09, block00_10, block00_11, block00_12] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match00 :
    branchRows smallTarget 7 frame00.1 smallRaw frame00.2 = children00 := by decide +kernel

theorem rejected00 : fastRejected smallTarget 7 frame00.2 children00 = true := by
  simp only [children00, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject00_00, reject00_01, reject00_02, reject00_03, reject00_04, reject00_05, reject00_06, reject00_07, reject00_08, reject00_09, reject00_10, reject00_11, reject00_12] <;> rfl

theorem close00 (k : Nat) (hk : k ≤ 8) (hn : frame00.2.Nodup) :
    ¬Tagged smallTarget k frame00.2.toFinset frame00.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame00.1) (w := frame00.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match00] at hv
  exact closeTaggedLeaf smallRise rejected00 v hv l hle hnd

def frame01 : Frame := (wire340, [wire062, wire158, wire206, wire279, wire302, wire340])

def block01_00 : List Frame := [
  (wire041, [wire041, wire062, wire158, wire206, wire279, wire302]),
  (wire041, [wire041, wire062, wire158, wire206, wire279, wire302, wire340]),
  (wire342, [wire062, wire158, wire206, wire279, wire302, wire342]),
  (wire342, [wire062, wire158, wire206, wire279, wire302, wire340, wire342]),
  (wire024, [wire024, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject01_00 : fastRejected smallTarget 7 frame01.2 block01_00 = true := by
  decide +kernel

def block01_01 : List Frame := [
  (wire024, [wire024, wire062, wire158, wire206, wire279, wire302, wire340]),
  (wire337, [wire062, wire158, wire206, wire279, wire302, wire337]),
  (wire337, [wire062, wire158, wire206, wire279, wire302, wire337, wire340]),
  (wire261, [wire062, wire206, wire261, wire279, wire302, wire340]),
  (wire261, [wire062, wire158, wire206, wire261, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject01_01 : fastRejected smallTarget 7 frame01.2 block01_01 = true := by
  decide +kernel

def block01_02 : List Frame := [
  (wire261, [wire062, wire158, wire206, wire261, wire279, wire302, wire340]),
  (wire359, [wire062, wire158, wire206, wire279, wire302, wire340, wire359]),
  (wire358, [wire062, wire158, wire206, wire279, wire302, wire340, wire358]),
  (wire121, [wire062, wire121, wire158, wire206, wire279, wire302]),
  (wire121, [wire062, wire121, wire158, wire206, wire279, wire302, wire340])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject01_02 : fastRejected smallTarget 7 frame01.2 block01_02 = true := by
  decide +kernel

def block01_03 : List Frame := [
  (wire364, [wire062, wire158, wire206, wire279, wire302, wire364]),
  (wire364, [wire062, wire158, wire206, wire279, wire302, wire340, wire364]),
  (wire170, [wire062, wire158, wire170, wire206, wire279, wire302]),
  (wire170, [wire062, wire158, wire170, wire206, wire279, wire302, wire340]),
  (wire324, [wire062, wire158, wire206, wire279, wire302, wire324])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject01_03 : fastRejected smallTarget 7 frame01.2 block01_03 = true := by
  decide +kernel

def block01_04 : List Frame := [
  (wire324, [wire062, wire158, wire206, wire279, wire302, wire324, wire340]),
  (wire140, [wire062, wire140, wire158, wire206, wire302, wire340]),
  (wire140, [wire062, wire140, wire158, wire206, wire279, wire302]),
  (wire140, [wire062, wire140, wire158, wire206, wire279, wire302, wire340]),
  (wire298, [wire062, wire158, wire206, wire279, wire298, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject01_04 : fastRejected smallTarget 7 frame01.2 block01_04 = true := by
  decide +kernel

def block01_05 : List Frame := [
  (wire298, [wire062, wire158, wire206, wire279, wire298, wire302, wire340]),
  (wire341, [wire062, wire158, wire206, wire279, wire302, wire341]),
  (wire341, [wire062, wire158, wire206, wire279, wire302, wire340, wire341]),
  (wire006, [wire006, wire062, wire158, wire206, wire279, wire302]),
  (wire006, [wire006, wire062, wire158, wire206, wire279, wire302, wire340])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject01_05 : fastRejected smallTarget 7 frame01.2 block01_05 = true := by
  decide +kernel

def block01_06 : List Frame := [
  (wire138, [wire062, wire138, wire158, wire206, wire279, wire302]),
  (wire138, [wire062, wire138, wire158, wire206, wire279, wire302, wire340])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject01_06 : fastRejected smallTarget 7 frame01.2 block01_06 = true := by
  decide +kernel

def children01 : List Frame := ([block01_00, block01_01, block01_02, block01_03, block01_04, block01_05, block01_06] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match01 :
    branchRows smallTarget 7 frame01.1 smallRaw frame01.2 = children01 := by decide +kernel

theorem rejected01 : fastRejected smallTarget 7 frame01.2 children01 = true := by
  simp only [children01, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject01_00, reject01_01, reject01_02, reject01_03, reject01_04, reject01_05, reject01_06] <;> rfl

theorem close01 (k : Nat) (hk : k ≤ 8) (hn : frame01.2.Nodup) :
    ¬Tagged smallTarget k frame01.2.toFinset frame01.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame01.1) (w := frame01.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match01] at hv
  exact closeTaggedLeaf smallRise rejected01 v hv l hle hnd

def frame02 : Frame := (wire140, [wire062, wire140, wire158, wire206, wire279, wire302])

def block02_00 : List Frame := [
  (wire005, [wire005, wire062, wire158, wire206, wire279, wire302]),
  (wire005, [wire005, wire062, wire140, wire158, wire206, wire279, wire302]),
  (wire145, [wire062, wire145, wire158, wire206, wire279, wire302]),
  (wire145, [wire062, wire140, wire145, wire158, wire206, wire279, wire302]),
  (wire057, [wire057, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject02_00 : fastRejected smallTarget 7 frame02.2 block02_00 = true := by
  decide +kernel

def block02_01 : List Frame := [
  (wire057, [wire057, wire062, wire140, wire158, wire206, wire279, wire302]),
  (wire139, [wire062, wire139, wire158, wire206, wire279, wire302]),
  (wire139, [wire062, wire139, wire140, wire158, wire206, wire279, wire302]),
  (wire167, [wire062, wire140, wire158, wire167, wire206, wire279, wire302]),
  (wire151, [wire062, wire140, wire151, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject02_01 : fastRejected smallTarget 7 frame02.2 block02_01 = true := by
  decide +kernel

def block02_02 : List Frame := [
  (wire217, [wire062, wire140, wire158, wire206, wire217, wire279, wire302]),
  (wire198, [wire062, wire140, wire158, wire198, wire206, wire279, wire302]),
  (wire288, [wire062, wire140, wire158, wire206, wire279, wire288, wire302]),
  (wire270, [wire062, wire140, wire158, wire206, wire270, wire279, wire302]),
  (wire310, [wire062, wire140, wire158, wire206, wire279, wire302, wire310])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject02_02 : fastRejected smallTarget 7 frame02.2 block02_02 = true := by
  decide +kernel

def block02_03 : List Frame := [
  (wire291, [wire062, wire140, wire158, wire206, wire279, wire291, wire302]),
  (wire069, [wire062, wire069, wire158, wire206, wire279, wire302]),
  (wire069, [wire062, wire069, wire140, wire206, wire279, wire302]),
  (wire069, [wire062, wire069, wire140, wire158, wire206, wire279, wire302]),
  (wire092, [wire062, wire092, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject02_03 : fastRejected smallTarget 7 frame02.2 block02_03 = true := by
  decide +kernel

def block02_04 : List Frame := [
  (wire092, [wire062, wire092, wire140, wire158, wire206, wire279, wire302]),
  (wire221, [wire062, wire158, wire221, wire279, wire302]),
  (wire221, [wire062, wire158, wire206, wire221, wire279, wire302]),
  (wire221, [wire062, wire140, wire158, wire221, wire279, wire302]),
  (wire221, [wire062, wire140, wire158, wire206, wire221, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject02_04 : fastRejected smallTarget 7 frame02.2 block02_04 = true := by
  decide +kernel

def block02_05 : List Frame := [
  (wire122, [wire062, wire122, wire158, wire206, wire279, wire302]),
  (wire122, [wire062, wire122, wire140, wire158, wire206, wire279, wire302]),
  (wire185, [wire062, wire158, wire185, wire279, wire302]),
  (wire185, [wire062, wire158, wire185, wire206, wire279, wire302]),
  (wire185, [wire062, wire140, wire158, wire185, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject02_05 : fastRejected smallTarget 7 frame02.2 block02_05 = true := by
  decide +kernel

def block02_06 : List Frame := [
  (wire185, [wire062, wire140, wire158, wire185, wire206, wire279, wire302]),
  (wire340, [wire062, wire158, wire206, wire279, wire302, wire340]),
  (wire340, [wire062, wire140, wire158, wire206, wire302, wire340]),
  (wire340, [wire062, wire140, wire158, wire206, wire279, wire302, wire340]),
  (wire091, [wire062, wire091, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject02_06 : fastRejected smallTarget 7 frame02.2 block02_06 = true := by
  decide +kernel

def block02_07 : List Frame := [
  (wire091, [wire062, wire091, wire140, wire158, wire206, wire279, wire302]),
  (wire327, [wire062, wire158, wire206, wire279, wire302, wire327]),
  (wire327, [wire062, wire140, wire158, wire206, wire279, wire302, wire327]),
  (wire123, [wire062, wire123, wire158, wire206, wire279, wire302]),
  (wire123, [wire062, wire123, wire140, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject02_07 : fastRejected smallTarget 7 frame02.2 block02_07 = true := by
  decide +kernel

def block02_08 : List Frame := [
  (wire252, [wire062, wire158, wire206, wire252, wire279, wire302]),
  (wire252, [wire062, wire140, wire158, wire206, wire252, wire279, wire302]),
  (wire227, [wire062, wire140, wire158, wire206, wire227, wire279, wire302]),
  (wire174, [wire062, wire140, wire158, wire174, wire206, wire279, wire302]),
  (wire261, [wire062, wire140, wire206, wire261, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject02_08 : fastRejected smallTarget 7 frame02.2 block02_08 = true := by
  decide +kernel

def block02_09 : List Frame := [
  (wire261, [wire062, wire140, wire158, wire206, wire261, wire302]),
  (wire261, [wire062, wire140, wire158, wire206, wire261, wire279, wire302]),
  (wire334, [wire062, wire140, wire158, wire206, wire279, wire302, wire334]),
  (wire234, [wire062, wire140, wire206, wire234, wire279, wire302]),
  (wire234, [wire062, wire140, wire158, wire206, wire234, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject02_09 : fastRejected smallTarget 7 frame02.2 block02_09 = true := by
  decide +kernel

def block02_10 : List Frame := [
  (wire359, [wire062, wire140, wire158, wire206, wire279, wire302, wire359]),
  (wire188, [wire062, wire140, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire062, wire140, wire158, wire206, wire243, wire279, wire302]),
  (wire358, [wire062, wire140, wire158, wire206, wire279, wire302, wire358]),
  (wire179, [wire062, wire140, wire158, wire179, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject02_10 : fastRejected smallTarget 7 frame02.2 block02_10 = true := by
  decide +kernel

def block02_11 : List Frame := [
  (wire240, [wire062, wire140, wire158, wire206, wire240, wire279, wire302]),
  (wire251, [wire062, wire140, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire062, wire140, wire158, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject02_11 : fastRejected smallTarget 7 frame02.2 block02_11 = true := by
  decide +kernel

def children02 : List Frame := ([block02_00, block02_01, block02_02, block02_03, block02_04, block02_05, block02_06, block02_07, block02_08, block02_09, block02_10, block02_11] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match02 :
    branchRows smallTarget 7 frame02.1 smallRaw frame02.2 = children02 := by decide +kernel

theorem rejected02 : fastRejected smallTarget 7 frame02.2 children02 = true := by
  simp only [children02, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject02_00, reject02_01, reject02_02, reject02_03, reject02_04, reject02_05, reject02_06, reject02_07, reject02_08, reject02_09, reject02_10, reject02_11] <;> rfl

theorem close02 (k : Nat) (hk : k ≤ 8) (hn : frame02.2.Nodup) :
    ¬Tagged smallTarget k frame02.2.toFinset frame02.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame02.1) (w := frame02.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match02] at hv
  exact closeTaggedLeaf smallRise rejected02 v hv l hle hnd

def frame03 : Frame := (wire261, [wire062, wire158, wire206, wire261, wire279, wire302])

def block03_00 : List Frame := [
  (wire035, [wire035, wire062, wire158, wire206, wire279, wire302]),
  (wire035, [wire035, wire062, wire158, wire206, wire261, wire279, wire302]),
  (wire265, [wire062, wire158, wire206, wire265, wire279, wire302]),
  (wire265, [wire062, wire158, wire206, wire261, wire265, wire279, wire302]),
  (wire030, [wire030, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject03_00 : fastRejected smallTarget 7 frame03.2 block03_00 = true := by
  decide +kernel

def block03_01 : List Frame := [
  (wire030, [wire030, wire062, wire158, wire206, wire261, wire279, wire302]),
  (wire260, [wire062, wire158, wire206, wire260, wire279, wire302]),
  (wire260, [wire062, wire158, wire206, wire260, wire261, wire279, wire302]),
  (wire288, [wire062, wire158, wire206, wire261, wire279, wire288, wire302]),
  (wire270, [wire062, wire158, wire206, wire261, wire270, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject03_01 : fastRejected smallTarget 7 frame03.2 block03_01 = true := by
  decide +kernel

def block03_02 : List Frame := [
  (wire310, [wire062, wire158, wire206, wire261, wire279, wire302, wire310]),
  (wire291, [wire062, wire158, wire206, wire261, wire279, wire291, wire302]),
  (wire340, [wire062, wire206, wire261, wire279, wire302, wire340]),
  (wire340, [wire062, wire158, wire206, wire279, wire302, wire340]),
  (wire340, [wire062, wire158, wire206, wire261, wire279, wire302, wire340])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject03_02 : fastRejected smallTarget 7 frame03.2 block03_02 = true := by
  decide +kernel

def block03_03 : List Frame := [
  (wire334, [wire062, wire158, wire206, wire261, wire279, wire302, wire334]),
  (wire073, [wire062, wire073, wire158, wire206, wire279, wire302]),
  (wire073, [wire062, wire073, wire158, wire206, wire261, wire279, wire302]),
  (wire354, [wire062, wire158, wire206, wire279, wire302, wire354]),
  (wire354, [wire062, wire158, wire206, wire261, wire279, wire302, wire354])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject03_03 : fastRejected smallTarget 7 frame03.2 block03_03 = true := by
  decide +kernel

def block03_04 : List Frame := [
  (wire194, [wire062, wire158, wire194, wire206, wire279, wire302]),
  (wire194, [wire062, wire158, wire194, wire206, wire261, wire279, wire302]),
  (wire236, [wire062, wire158, wire206, wire236, wire279, wire302]),
  (wire236, [wire062, wire158, wire206, wire236, wire261, wire279, wire302]),
  (wire359, [wire062, wire158, wire206, wire261, wire279, wire302, wire359])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject03_04 : fastRejected smallTarget 7 frame03.2 block03_04 = true := by
  decide +kernel

def block03_05 : List Frame := [
  (wire358, [wire062, wire158, wire206, wire261, wire279, wire302, wire358]),
  (wire069, [wire062, wire069, wire158, wire206, wire279, wire302]),
  (wire069, [wire062, wire069, wire158, wire206, wire261, wire302]),
  (wire069, [wire062, wire069, wire158, wire206, wire261, wire279, wire302]),
  (wire232, [wire062, wire158, wire206, wire232, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject03_05 : fastRejected smallTarget 7 frame03.2 block03_05 = true := by
  decide +kernel

def block03_06 : List Frame := [
  (wire232, [wire062, wire158, wire206, wire232, wire261, wire279, wire302]),
  (wire313, [wire062, wire158, wire206, wire279, wire302, wire313]),
  (wire313, [wire062, wire158, wire206, wire261, wire279, wire302, wire313]),
  (wire074, [wire062, wire074, wire158, wire206, wire279, wire302]),
  (wire074, [wire062, wire074, wire158, wire206, wire261, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject03_06 : fastRejected smallTarget 7 frame03.2 block03_06 = true := by
  decide +kernel

def block03_07 : List Frame := [
  (wire105, [wire062, wire105, wire158, wire206, wire279, wire302]),
  (wire105, [wire062, wire105, wire158, wire206, wire261, wire279, wire302]),
  (wire321, [wire062, wire158, wire206, wire261, wire302, wire321]),
  (wire321, [wire062, wire158, wire206, wire261, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject03_07 : fastRejected smallTarget 7 frame03.2 block03_07 = true := by
  decide +kernel

def children03 : List Frame := ([block03_00, block03_01, block03_02, block03_03, block03_04, block03_05, block03_06, block03_07] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match03 :
    branchRows smallTarget 7 frame03.1 smallRaw frame03.2 = children03 := by decide +kernel

theorem rejected03 : fastRejected smallTarget 7 frame03.2 children03 = true := by
  simp only [children03, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject03_00, reject03_01, reject03_02, reject03_03, reject03_04, reject03_05, reject03_06, reject03_07] <;> rfl

theorem close03 (k : Nat) (hk : k ≤ 8) (hn : frame03.2.Nodup) :
    ¬Tagged smallTarget k frame03.2.toFinset frame03.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame03.1) (w := frame03.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match03] at hv
  exact closeTaggedLeaf smallRise rejected03 v hv l hle hnd

def frame04 : Frame := (wire103, [wire062, wire103, wire158, wire206, wire279, wire302])

def block04_00 : List Frame := [
  (wire002, [wire002, wire062, wire158, wire206, wire279, wire302]),
  (wire002, [wire002, wire062, wire103, wire158, wire206, wire279, wire302]),
  (wire110, [wire062, wire110, wire158, wire206, wire279, wire302]),
  (wire110, [wire062, wire103, wire110, wire158, wire206, wire279, wire302]),
  (wire059, [wire059, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject04_00 : fastRejected smallTarget 7 frame04.2 block04_00 = true := by
  decide +kernel

def block04_01 : List Frame := [
  (wire059, [wire059, wire062, wire103, wire158, wire206, wire279, wire302]),
  (wire102, [wire062, wire102, wire158, wire206, wire279, wire302]),
  (wire102, [wire062, wire102, wire103, wire158, wire206, wire279, wire302]),
  (wire167, [wire062, wire103, wire167, wire206, wire279, wire302]),
  (wire167, [wire062, wire103, wire158, wire167, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject04_01 : fastRejected smallTarget 7 frame04.2 block04_01 = true := by
  decide +kernel

def block04_02 : List Frame := [
  (wire151, [wire062, wire103, wire151, wire206, wire279, wire302]),
  (wire151, [wire062, wire103, wire151, wire158, wire206, wire279, wire302]),
  (wire217, [wire062, wire103, wire158, wire206, wire217, wire279, wire302]),
  (wire198, [wire062, wire103, wire158, wire198, wire206, wire279, wire302]),
  (wire288, [wire062, wire103, wire158, wire206, wire279, wire288, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject04_02 : fastRejected smallTarget 7 frame04.2 block04_02 = true := by
  decide +kernel

def block04_03 : List Frame := [
  (wire270, [wire062, wire103, wire158, wire206, wire270, wire279, wire302]),
  (wire310, [wire062, wire103, wire158, wire206, wire279, wire302, wire310]),
  (wire291, [wire062, wire103, wire158, wire206, wire279, wire291, wire302]),
  (wire131, [wire062, wire131, wire158, wire206, wire279, wire302]),
  (wire131, [wire062, wire103, wire131, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject04_03 : fastRejected smallTarget 7 frame04.2 block04_03 = true := by
  decide +kernel

def block04_04 : List Frame := [
  (wire131, [wire062, wire103, wire131, wire158, wire206, wire279, wire302]),
  (wire097, [wire062, wire097, wire158, wire206, wire279, wire302]),
  (wire097, [wire062, wire097, wire103, wire158, wire206, wire279, wire302]),
  (wire212, [wire062, wire158, wire212, wire279, wire302]),
  (wire212, [wire062, wire158, wire206, wire212, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject04_04 : fastRejected smallTarget 7 frame04.2 block04_04 = true := by
  decide +kernel

def block04_05 : List Frame := [
  (wire212, [wire062, wire103, wire158, wire212, wire279, wire302]),
  (wire212, [wire062, wire103, wire158, wire206, wire212, wire279, wire302]),
  (wire032, [wire032, wire062, wire158, wire206, wire279, wire302]),
  (wire032, [wire032, wire062, wire103, wire158, wire206, wire279, wire302]),
  (wire181, [wire062, wire158, wire181, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject04_05 : fastRejected smallTarget 7 frame04.2 block04_05 = true := by
  decide +kernel

def block04_06 : List Frame := [
  (wire181, [wire062, wire158, wire181, wire206, wire279, wire302]),
  (wire181, [wire062, wire103, wire158, wire181, wire279, wire302]),
  (wire181, [wire062, wire103, wire158, wire181, wire206, wire279, wire302]),
  (wire064, [wire062, wire064, wire158, wire206, wire279, wire302]),
  (wire064, [wire062, wire064, wire103, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject04_06 : fastRejected smallTarget 7 frame04.2 block04_06 = true := by
  decide +kernel

def block04_07 : List Frame := [
  (wire319, [wire062, wire158, wire206, wire302, wire319]),
  (wire319, [wire062, wire158, wire206, wire279, wire302, wire319]),
  (wire319, [wire062, wire103, wire158, wire206, wire302, wire319]),
  (wire319, [wire062, wire103, wire158, wire206, wire279, wire302, wire319]),
  (wire091, [wire062, wire091, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject04_07 : fastRejected smallTarget 7 frame04.2 block04_07 = true := by
  decide +kernel

def block04_08 : List Frame := [
  (wire091, [wire062, wire091, wire103, wire158, wire206, wire279, wire302]),
  (wire268, [wire062, wire158, wire206, wire268, wire302]),
  (wire268, [wire062, wire158, wire206, wire268, wire279, wire302]),
  (wire268, [wire062, wire103, wire158, wire206, wire268, wire302]),
  (wire268, [wire062, wire103, wire158, wire206, wire268, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject04_08 : fastRejected smallTarget 7 frame04.2 block04_08 = true := by
  decide +kernel

def block04_09 : List Frame := [
  (wire234, [wire062, wire158, wire206, wire234, wire279, wire302]),
  (wire234, [wire062, wire103, wire158, wire206, wire234, wire279]),
  (wire234, [wire062, wire103, wire158, wire206, wire234, wire279, wire302]),
  (wire112, [wire062, wire103, wire112, wire158, wire206, wire279, wire302]),
  (wire227, [wire062, wire103, wire206, wire227, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject04_09 : fastRejected smallTarget 7 frame04.2 block04_09 = true := by
  decide +kernel

def block04_10 : List Frame := [
  (wire227, [wire062, wire103, wire158, wire206, wire227, wire279, wire302]),
  (wire126, [wire062, wire103, wire126, wire206, wire279, wire302]),
  (wire126, [wire062, wire103, wire126, wire158, wire206, wire279, wire302]),
  (wire174, [wire062, wire103, wire158, wire174, wire206, wire279, wire302]),
  (wire340, [wire062, wire103, wire206, wire279, wire302, wire340])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject04_10 : fastRejected smallTarget 7 frame04.2 block04_10 = true := by
  decide +kernel

def block04_11 : List Frame := [
  (wire340, [wire062, wire103, wire158, wire206, wire279, wire302, wire340]),
  (wire140, [wire062, wire103, wire140, wire206, wire279, wire302]),
  (wire140, [wire062, wire103, wire140, wire158, wire206, wire279, wire302]),
  (wire261, [wire062, wire103, wire158, wire206, wire261, wire279, wire302]),
  (wire334, [wire062, wire103, wire206, wire279, wire302, wire334])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject04_11 : fastRejected smallTarget 7 frame04.2 block04_11 = true := by
  decide +kernel

def block04_12 : List Frame := [
  (wire334, [wire062, wire103, wire158, wire206, wire279, wire334]),
  (wire334, [wire062, wire103, wire158, wire206, wire279, wire302, wire334]),
  (wire359, [wire062, wire103, wire158, wire206, wire279, wire302, wire359]),
  (wire188, [wire062, wire103, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire062, wire103, wire158, wire206, wire243, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject04_12 : fastRejected smallTarget 7 frame04.2 block04_12 = true := by
  decide +kernel

def block04_13 : List Frame := [
  (wire358, [wire062, wire103, wire158, wire206, wire279, wire302, wire358]),
  (wire179, [wire062, wire103, wire158, wire179, wire206, wire279]),
  (wire179, [wire062, wire103, wire158, wire179, wire206, wire279, wire302]),
  (wire240, [wire062, wire103, wire158, wire206, wire240, wire279, wire302]),
  (wire251, [wire062, wire103, wire158, wire206, wire251, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject04_13 : fastRejected smallTarget 7 frame04.2 block04_13 = true := by
  decide +kernel

def block04_14 : List Frame := [
  (wire321, [wire062, wire103, wire158, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject04_14 : fastRejected smallTarget 7 frame04.2 block04_14 = true := by
  decide +kernel

def children04 : List Frame := ([block04_00, block04_01, block04_02, block04_03, block04_04, block04_05, block04_06, block04_07, block04_08, block04_09, block04_10, block04_11, block04_12, block04_13, block04_14] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match04 :
    branchRows smallTarget 7 frame04.1 smallRaw frame04.2 = children04 := by decide +kernel

theorem rejected04 : fastRejected smallTarget 7 frame04.2 children04 = true := by
  simp only [children04, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject04_00, reject04_01, reject04_02, reject04_03, reject04_04, reject04_05, reject04_06, reject04_07, reject04_08, reject04_09, reject04_10, reject04_11, reject04_12, reject04_13, reject04_14] <;> rfl

theorem close04 (k : Nat) (hk : k ≤ 8) (hn : frame04.2.Nodup) :
    ¬Tagged smallTarget k frame04.2.toFinset frame04.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame04.1) (w := frame04.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match04] at hv
  exact closeTaggedLeaf smallRise rejected04 v hv l hle hnd

def frame05 : Frame := (wire334, [wire062, wire158, wire206, wire279, wire302, wire334])

def block05_00 : List Frame := [
  (wire043, [wire043, wire062, wire158, wire206, wire279, wire302]),
  (wire043, [wire043, wire062, wire158, wire206, wire279, wire302, wire334]),
  (wire336, [wire062, wire158, wire206, wire279, wire302, wire336]),
  (wire336, [wire062, wire158, wire206, wire279, wire302, wire334, wire336]),
  (wire022, [wire022, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject05_00 : fastRejected smallTarget 7 frame05.2 block05_00 = true := by
  decide +kernel

def block05_01 : List Frame := [
  (wire022, [wire022, wire062, wire158, wire206, wire279, wire302, wire334]),
  (wire329, [wire062, wire158, wire206, wire279, wire302, wire329]),
  (wire329, [wire062, wire158, wire206, wire279, wire302, wire329, wire334]),
  (wire340, [wire062, wire158, wire206, wire279, wire302, wire334, wire340]),
  (wire234, [wire062, wire206, wire234, wire279, wire302, wire334])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject05_01 : fastRejected smallTarget 7 frame05.2 block05_01 = true := by
  decide +kernel

def block05_02 : List Frame := [
  (wire234, [wire062, wire158, wire206, wire234, wire279, wire302]),
  (wire234, [wire062, wire158, wire206, wire234, wire279, wire302, wire334]),
  (wire359, [wire062, wire158, wire206, wire279, wire302, wire334, wire359]),
  (wire358, [wire062, wire158, wire206, wire279, wire302, wire334, wire358]),
  (wire113, [wire062, wire113, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject05_02 : fastRejected smallTarget 7 frame05.2 block05_02 = true := by
  decide +kernel

def block05_03 : List Frame := [
  (wire113, [wire062, wire113, wire158, wire206, wire279, wire302, wire334]),
  (wire363, [wire062, wire158, wire206, wire279, wire302, wire363]),
  (wire363, [wire062, wire158, wire206, wire279, wire302, wire334, wire363]),
  (wire173, [wire062, wire158, wire173, wire206, wire279, wire302]),
  (wire173, [wire062, wire158, wire173, wire206, wire279, wire302, wire334])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject05_03 : fastRejected smallTarget 7 frame05.2 block05_03 = true := by
  decide +kernel

def block05_04 : List Frame := [
  (wire323, [wire062, wire158, wire206, wire279, wire302, wire323]),
  (wire323, [wire062, wire158, wire206, wire279, wire302, wire323, wire334]),
  (wire258, [wire062, wire158, wire206, wire258, wire279, wire302]),
  (wire258, [wire062, wire158, wire206, wire258, wire279, wire302, wire334]),
  (wire341, [wire062, wire158, wire206, wire279, wire302, wire341])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject05_04 : fastRejected smallTarget 7 frame05.2 block05_04 = true := by
  decide +kernel

def block05_05 : List Frame := [
  (wire341, [wire062, wire158, wire206, wire279, wire302, wire334, wire341]),
  (wire074, [wire062, wire074, wire158, wire206, wire279, wire302]),
  (wire074, [wire062, wire074, wire158, wire206, wire279, wire302, wire334]),
  (wire141, [wire062, wire141, wire158, wire206, wire279, wire302]),
  (wire141, [wire062, wire141, wire158, wire206, wire279, wire302, wire334])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject05_05 : fastRejected smallTarget 7 frame05.2 block05_05 = true := by
  decide +kernel

def block05_06 : List Frame := [
  (wire131, [wire062, wire131, wire158, wire206, wire279, wire334]),
  (wire131, [wire062, wire131, wire158, wire206, wire279, wire302]),
  (wire131, [wire062, wire131, wire158, wire206, wire279, wire302, wire334])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject05_06 : fastRejected smallTarget 7 frame05.2 block05_06 = true := by
  decide +kernel

def children05 : List Frame := ([block05_00, block05_01, block05_02, block05_03, block05_04, block05_05, block05_06] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match05 :
    branchRows smallTarget 7 frame05.1 smallRaw frame05.2 = children05 := by decide +kernel

theorem rejected05 : fastRejected smallTarget 7 frame05.2 children05 = true := by
  simp only [children05, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject05_00, reject05_01, reject05_02, reject05_03, reject05_04, reject05_05, reject05_06] <;> rfl

theorem close05 (k : Nat) (hk : k ≤ 8) (hn : frame05.2.Nodup) :
    ¬Tagged smallTarget k frame05.2.toFinset frame05.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame05.1) (w := frame05.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match05] at hv
  exact closeTaggedLeaf smallRise rejected05 v hv l hle hnd

def frame06 : Frame := (wire131, [wire062, wire131, wire158, wire206, wire279, wire302])

def block06_00 : List Frame := [
  (wire012, [wire012, wire062, wire158, wire206, wire279, wire302]),
  (wire012, [wire012, wire062, wire131, wire158, wire206, wire279, wire302]),
  (wire135, [wire062, wire135, wire158, wire206, wire279, wire302]),
  (wire135, [wire062, wire131, wire135, wire158, wire206, wire279, wire302]),
  (wire052, [wire052, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject06_00 : fastRejected smallTarget 7 frame06.2 block06_00 = true := by
  decide +kernel

def block06_01 : List Frame := [
  (wire052, [wire052, wire062, wire131, wire158, wire206, wire279, wire302]),
  (wire130, [wire062, wire130, wire158, wire206, wire279, wire302]),
  (wire130, [wire062, wire130, wire131, wire158, wire206, wire279, wire302]),
  (wire167, [wire062, wire131, wire158, wire167, wire206, wire279, wire302]),
  (wire151, [wire062, wire131, wire151, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject06_01 : fastRejected smallTarget 7 frame06.2 block06_01 = true := by
  decide +kernel

def block06_02 : List Frame := [
  (wire217, [wire062, wire131, wire158, wire206, wire217, wire279, wire302]),
  (wire198, [wire062, wire131, wire158, wire198, wire206, wire279, wire302]),
  (wire288, [wire062, wire131, wire158, wire206, wire279, wire288, wire302]),
  (wire270, [wire062, wire131, wire158, wire206, wire270, wire279, wire302]),
  (wire310, [wire062, wire131, wire158, wire206, wire279, wire302, wire310])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject06_02 : fastRejected smallTarget 7 frame06.2 block06_02 = true := by
  decide +kernel

def block06_03 : List Frame := [
  (wire291, [wire062, wire131, wire158, wire206, wire279, wire291, wire302]),
  (wire103, [wire062, wire103, wire158, wire206, wire279, wire302]),
  (wire103, [wire062, wire103, wire131, wire206, wire279, wire302]),
  (wire103, [wire062, wire103, wire131, wire158, wire206, wire279, wire302]),
  (wire065, [wire062, wire065, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject06_03 : fastRejected smallTarget 7 frame06.2 block06_03 = true := by
  decide +kernel

def block06_04 : List Frame := [
  (wire065, [wire062, wire065, wire131, wire158, wire206, wire279, wire302]),
  (wire222, [wire062, wire158, wire206, wire222, wire279, wire302]),
  (wire222, [wire062, wire131, wire158, wire206, wire222, wire279, wire302]),
  (wire124, [wire062, wire124, wire158, wire206, wire279, wire302]),
  (wire124, [wire062, wire124, wire131, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject06_04 : fastRejected smallTarget 7 frame06.2 block06_04 = true := by
  decide +kernel

def block06_05 : List Frame := [
  (wire196, [wire062, wire158, wire196, wire206, wire279, wire302]),
  (wire196, [wire062, wire131, wire158, wire196, wire206, wire279, wire302]),
  (wire066, [wire062, wire066, wire158, wire206, wire279, wire302]),
  (wire066, [wire062, wire066, wire131, wire158, wire206, wire279, wire302]),
  (wire326, [wire062, wire158, wire206, wire279, wire302, wire326])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject06_05 : fastRejected smallTarget 7 frame06.2 block06_05 = true := by
  decide +kernel

def block06_06 : List Frame := [
  (wire326, [wire062, wire131, wire158, wire206, wire279, wire302, wire326]),
  (wire123, [wire062, wire123, wire158, wire206, wire279, wire302]),
  (wire123, [wire062, wire123, wire131, wire158, wire206, wire279, wire302]),
  (wire267, [wire062, wire158, wire206, wire267, wire279, wire302]),
  (wire267, [wire062, wire131, wire158, wire206, wire267, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject06_06 : fastRejected smallTarget 7 frame06.2 block06_06 = true := by
  decide +kernel

def block06_07 : List Frame := [
  (wire334, [wire062, wire158, wire206, wire279, wire302, wire334]),
  (wire334, [wire062, wire131, wire158, wire206, wire279, wire334]),
  (wire334, [wire062, wire131, wire158, wire206, wire279, wire302, wire334]),
  (wire227, [wire062, wire131, wire158, wire206, wire227, wire279, wire302]),
  (wire174, [wire062, wire131, wire158, wire174, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject06_07 : fastRejected smallTarget 7 frame06.2 block06_07 = true := by
  decide +kernel

def block06_08 : List Frame := [
  (wire340, [wire062, wire131, wire158, wire206, wire279, wire302, wire340]),
  (wire140, [wire062, wire131, wire140, wire158, wire206, wire279, wire302]),
  (wire261, [wire062, wire131, wire158, wire206, wire261, wire279, wire302]),
  (wire234, [wire062, wire131, wire206, wire234, wire279]),
  (wire234, [wire062, wire131, wire206, wire234, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject06_08 : fastRejected smallTarget 7 frame06.2 block06_08 = true := by
  decide +kernel

def block06_09 : List Frame := [
  (wire234, [wire062, wire131, wire158, wire206, wire234, wire279]),
  (wire234, [wire062, wire131, wire158, wire206, wire234, wire279, wire302]),
  (wire359, [wire062, wire131, wire158, wire206, wire279, wire302, wire359]),
  (wire188, [wire062, wire131, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire062, wire131, wire158, wire206, wire243, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject06_09 : fastRejected smallTarget 7 frame06.2 block06_09 = true := by
  decide +kernel

def block06_10 : List Frame := [
  (wire358, [wire062, wire131, wire158, wire206, wire279, wire302, wire358]),
  (wire179, [wire062, wire131, wire158, wire179, wire206, wire279]),
  (wire179, [wire062, wire131, wire158, wire179, wire206, wire279, wire302]),
  (wire240, [wire062, wire131, wire158, wire206, wire240, wire279, wire302]),
  (wire251, [wire062, wire131, wire158, wire206, wire251, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject06_10 : fastRejected smallTarget 7 frame06.2 block06_10 = true := by
  decide +kernel

def block06_11 : List Frame := [
  (wire321, [wire062, wire131, wire158, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject06_11 : fastRejected smallTarget 7 frame06.2 block06_11 = true := by
  decide +kernel

def children06 : List Frame := ([block06_00, block06_01, block06_02, block06_03, block06_04, block06_05, block06_06, block06_07, block06_08, block06_09, block06_10, block06_11] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match06 :
    branchRows smallTarget 7 frame06.1 smallRaw frame06.2 = children06 := by decide +kernel

theorem rejected06 : fastRejected smallTarget 7 frame06.2 children06 = true := by
  simp only [children06, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject06_00, reject06_01, reject06_02, reject06_03, reject06_04, reject06_05, reject06_06, reject06_07, reject06_08, reject06_09, reject06_10, reject06_11] <;> rfl

theorem close06 (k : Nat) (hk : k ≤ 8) (hn : frame06.2.Nodup) :
    ¬Tagged smallTarget k frame06.2.toFinset frame06.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame06.1) (w := frame06.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match06] at hv
  exact closeTaggedLeaf smallRise rejected06 v hv l hle hnd

def frame07 : Frame := (wire234, [wire062, wire158, wire206, wire234, wire279, wire302])

def block07_00 : List Frame := [
  (wire036, [wire036, wire062, wire158, wire206, wire279, wire302]),
  (wire036, [wire036, wire062, wire158, wire206, wire234, wire279, wire302]),
  (wire238, [wire062, wire158, wire206, wire238, wire279, wire302]),
  (wire238, [wire062, wire158, wire206, wire234, wire238, wire279, wire302]),
  (wire029, [wire029, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject07_00 : fastRejected smallTarget 7 frame07.2 block07_00 = true := by
  decide +kernel

def block07_01 : List Frame := [
  (wire029, [wire029, wire062, wire158, wire206, wire234, wire279, wire302]),
  (wire229, [wire062, wire158, wire206, wire229, wire279, wire302]),
  (wire229, [wire062, wire158, wire206, wire229, wire234, wire279, wire302]),
  (wire288, [wire062, wire158, wire206, wire234, wire279, wire288, wire302]),
  (wire270, [wire062, wire158, wire206, wire234, wire270, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject07_01 : fastRejected smallTarget 7 frame07.2 block07_01 = true := by
  decide +kernel

def block07_02 : List Frame := [
  (wire310, [wire062, wire158, wire206, wire234, wire279, wire302, wire310]),
  (wire291, [wire062, wire158, wire206, wire234, wire279, wire291, wire302]),
  (wire334, [wire062, wire206, wire234, wire279, wire302, wire334]),
  (wire334, [wire062, wire158, wire206, wire279, wire302, wire334]),
  (wire334, [wire062, wire158, wire206, wire234, wire279, wire302, wire334])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject07_02 : fastRejected smallTarget 7 frame07.2 block07_02 = true := by
  decide +kernel

def block07_03 : List Frame := [
  (wire340, [wire062, wire206, wire234, wire279, wire302, wire340]),
  (wire340, [wire062, wire158, wire206, wire234, wire279, wire302, wire340]),
  (wire261, [wire062, wire158, wire206, wire234, wire261, wire279, wire302]),
  (wire003, [wire003, wire062, wire158, wire206, wire279, wire302]),
  (wire003, [wire003, wire062, wire158, wire206, wire234, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject07_03 : fastRejected smallTarget 7 frame07.2 block07_03 = true := by
  decide +kernel

def block07_04 : List Frame := [
  (wire353, [wire062, wire158, wire206, wire279, wire302, wire353]),
  (wire353, [wire062, wire158, wire206, wire234, wire279, wire302, wire353]),
  (wire203, [wire062, wire158, wire203, wire206, wire279, wire302]),
  (wire203, [wire062, wire158, wire203, wire206, wire234, wire279, wire302]),
  (wire233, [wire062, wire158, wire206, wire233, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject07_04 : fastRejected smallTarget 7 frame07.2 block07_04 = true := by
  decide +kernel

def block07_05 : List Frame := [
  (wire233, [wire062, wire158, wire206, wire233, wire234, wire279, wire302]),
  (wire359, [wire062, wire158, wire206, wire234, wire279, wire302, wire359]),
  (wire243, [wire062, wire158, wire206, wire234, wire243, wire279, wire302]),
  (wire358, [wire062, wire158, wire206, wire234, wire279, wire302, wire358]),
  (wire240, [wire062, wire158, wire206, wire234, wire240, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject07_05 : fastRejected smallTarget 7 frame07.2 block07_05 = true := by
  decide +kernel

def block07_06 : List Frame := [
  (wire232, [wire062, wire158, wire206, wire232, wire279, wire302]),
  (wire232, [wire062, wire158, wire206, wire232, wire234, wire279, wire302]),
  (wire281, [wire062, wire158, wire206, wire279, wire281, wire302]),
  (wire281, [wire062, wire158, wire206, wire234, wire279, wire281, wire302]),
  (wire006, [wire006, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject07_06 : fastRejected smallTarget 7 frame07.2 block07_06 = true := by
  decide +kernel

def block07_07 : List Frame := [
  (wire006, [wire006, wire062, wire158, wire206, wire234, wire279, wire302]),
  (wire086, [wire062, wire086, wire158, wire206, wire279, wire302]),
  (wire086, [wire062, wire086, wire158, wire206, wire234, wire279, wire302]),
  (wire103, [wire062, wire103, wire158, wire206, wire279, wire302]),
  (wire103, [wire062, wire103, wire158, wire206, wire234, wire279])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject07_07 : fastRejected smallTarget 7 frame07.2 block07_07 = true := by
  decide +kernel

def block07_08 : List Frame := [
  (wire103, [wire062, wire103, wire158, wire206, wire234, wire279, wire302]),
  (wire251, [wire062, wire158, wire206, wire234, wire251, wire279, wire302]),
  (wire321, [wire062, wire158, wire206, wire234, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject07_08 : fastRejected smallTarget 7 frame07.2 block07_08 = true := by
  decide +kernel

def children07 : List Frame := ([block07_00, block07_01, block07_02, block07_03, block07_04, block07_05, block07_06, block07_07, block07_08] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match07 :
    branchRows smallTarget 7 frame07.1 smallRaw frame07.2 = children07 := by decide +kernel

theorem rejected07 : fastRejected smallTarget 7 frame07.2 children07 = true := by
  simp only [children07, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject07_00, reject07_01, reject07_02, reject07_03, reject07_04, reject07_05, reject07_06, reject07_07, reject07_08] <;> rfl

theorem close07 (k : Nat) (hk : k ≤ 8) (hn : frame07.2.Nodup) :
    ¬Tagged smallTarget k frame07.2.toFinset frame07.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame07.1) (w := frame07.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match07] at hv
  exact closeTaggedLeaf smallRise rejected07 v hv l hle hnd

def frame08 : Frame := (wire112, [wire062, wire112, wire158, wire206, wire279, wire302])

def block08_00 : List Frame := [
  (wire004, [wire004, wire062, wire158, wire206, wire279, wire302]),
  (wire004, [wire004, wire062, wire112, wire158, wire206, wire279, wire302]),
  (wire119, [wire062, wire119, wire158, wire206, wire279, wire302]),
  (wire119, [wire062, wire112, wire119, wire158, wire206, wire279, wire302]),
  (wire058, [wire058, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject08_00 : fastRejected smallTarget 7 frame08.2 block08_00 = true := by
  decide +kernel

def block08_01 : List Frame := [
  (wire058, [wire058, wire062, wire112, wire158, wire206, wire279, wire302]),
  (wire111, [wire062, wire111, wire158, wire206, wire279, wire302]),
  (wire111, [wire062, wire111, wire112, wire158, wire206, wire279, wire302]),
  (wire167, [wire062, wire112, wire158, wire167, wire206, wire279, wire302]),
  (wire151, [wire062, wire112, wire151, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject08_01 : fastRejected smallTarget 7 frame08.2 block08_01 = true := by
  decide +kernel

def block08_02 : List Frame := [
  (wire217, [wire062, wire112, wire158, wire206, wire217, wire279, wire302]),
  (wire198, [wire062, wire112, wire158, wire198, wire206, wire279, wire302]),
  (wire288, [wire062, wire112, wire158, wire206, wire279, wire288, wire302]),
  (wire270, [wire062, wire112, wire158, wire206, wire270, wire279, wire302]),
  (wire310, [wire062, wire112, wire158, wire206, wire279, wire302, wire310])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject08_02 : fastRejected smallTarget 7 frame08.2 block08_02 = true := by
  decide +kernel

def block08_03 : List Frame := [
  (wire291, [wire062, wire112, wire158, wire206, wire279, wire291, wire302]),
  (wire126, [wire062, wire126, wire158, wire206, wire279, wire302]),
  (wire126, [wire062, wire112, wire126, wire206, wire279, wire302]),
  (wire126, [wire062, wire112, wire126, wire158, wire206, wire279, wire302]),
  (wire174, [wire062, wire158, wire174, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject08_03 : fastRejected smallTarget 7 frame08.2 block08_03 = true := by
  decide +kernel

def block08_04 : List Frame := [
  (wire174, [wire062, wire112, wire158, wire174, wire279, wire302]),
  (wire174, [wire062, wire112, wire158, wire174, wire206, wire279, wire302]),
  (wire067, [wire062, wire067, wire158, wire206, wire279, wire302]),
  (wire067, [wire062, wire067, wire112, wire158, wire206, wire279, wire302]),
  (wire320, [wire062, wire158, wire206, wire279, wire302, wire320])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject08_04 : fastRejected smallTarget 7 frame08.2 block08_04 = true := by
  decide +kernel

def block08_05 : List Frame := [
  (wire320, [wire062, wire112, wire158, wire206, wire279, wire302, wire320]),
  (wire092, [wire062, wire092, wire158, wire206, wire279, wire302]),
  (wire092, [wire062, wire092, wire112, wire158, wire206, wire279, wire302]),
  (wire266, [wire062, wire158, wire206, wire266, wire279, wire302]),
  (wire266, [wire062, wire112, wire158, wire206, wire266, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject08_05 : fastRejected smallTarget 7 frame08.2 block08_05 = true := by
  decide +kernel

def block08_06 : List Frame := [
  (wire097, [wire062, wire097, wire158, wire206, wire279, wire302]),
  (wire097, [wire062, wire097, wire112, wire158, wire206, wire279, wire302]),
  (wire311, [wire062, wire158, wire206, wire279, wire302, wire311]),
  (wire311, [wire062, wire112, wire158, wire206, wire279, wire302, wire311]),
  (wire065, [wire062, wire065, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject08_06 : fastRejected smallTarget 7 frame08.2 block08_06 = true := by
  decide +kernel

def block08_07 : List Frame := [
  (wire065, [wire062, wire065, wire112, wire158, wire206, wire279, wire302]),
  (wire242, [wire062, wire158, wire206, wire242, wire279, wire302]),
  (wire242, [wire062, wire112, wire158, wire206, wire242, wire279, wire302]),
  (wire227, [wire062, wire112, wire206, wire227, wire279, wire302]),
  (wire227, [wire062, wire112, wire158, wire227, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject08_07 : fastRejected smallTarget 7 frame08.2 block08_07 = true := by
  decide +kernel

def block08_08 : List Frame := [
  (wire227, [wire062, wire112, wire158, wire206, wire227, wire279, wire302]),
  (wire340, [wire062, wire112, wire158, wire206, wire279, wire302, wire340]),
  (wire140, [wire062, wire112, wire140, wire158, wire206, wire279, wire302]),
  (wire261, [wire062, wire112, wire158, wire206, wire261, wire279, wire302]),
  (wire334, [wire062, wire112, wire158, wire206, wire279, wire302, wire334])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject08_08 : fastRejected smallTarget 7 frame08.2 block08_08 = true := by
  decide +kernel

def block08_09 : List Frame := [
  (wire131, [wire062, wire112, wire131, wire158, wire206, wire279, wire302]),
  (wire234, [wire062, wire112, wire158, wire206, wire234, wire279, wire302]),
  (wire359, [wire062, wire112, wire158, wire206, wire279, wire302, wire359]),
  (wire188, [wire062, wire112, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire062, wire112, wire158, wire206, wire243, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject08_09 : fastRejected smallTarget 7 frame08.2 block08_09 = true := by
  decide +kernel

def block08_10 : List Frame := [
  (wire358, [wire062, wire112, wire158, wire206, wire279, wire302, wire358]),
  (wire179, [wire062, wire112, wire158, wire179, wire206, wire279, wire302]),
  (wire240, [wire062, wire112, wire158, wire206, wire240, wire279, wire302]),
  (wire251, [wire062, wire112, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire062, wire112, wire158, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject08_10 : fastRejected smallTarget 7 frame08.2 block08_10 = true := by
  decide +kernel

def children08 : List Frame := ([block08_00, block08_01, block08_02, block08_03, block08_04, block08_05, block08_06, block08_07, block08_08, block08_09, block08_10] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match08 :
    branchRows smallTarget 7 frame08.1 smallRaw frame08.2 = children08 := by decide +kernel

theorem rejected08 : fastRejected smallTarget 7 frame08.2 children08 = true := by
  simp only [children08, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject08_00, reject08_01, reject08_02, reject08_03, reject08_04, reject08_05, reject08_06, reject08_07, reject08_08, reject08_09, reject08_10] <;> rfl

theorem close08 (k : Nat) (hk : k ≤ 8) (hn : frame08.2.Nodup) :
    ¬Tagged smallTarget k frame08.2.toFinset frame08.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame08.1) (w := frame08.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match08] at hv
  exact closeTaggedLeaf smallRise rejected08 v hv l hle hnd

def frame09 : Frame := (wire227, [wire062, wire158, wire206, wire227, wire279, wire302])

def block09_00 : List Frame := [
  (wire021, [wire021, wire062, wire158, wire206, wire279, wire302]),
  (wire021, [wire021, wire062, wire158, wire206, wire227, wire279, wire302]),
  (wire228, [wire062, wire158, wire206, wire228, wire279, wire302]),
  (wire228, [wire062, wire158, wire206, wire227, wire228, wire279, wire302]),
  (wire044, [wire044, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject09_00 : fastRejected smallTarget 7 frame09.2 block09_00 = true := by
  decide +kernel

def block09_01 : List Frame := [
  (wire044, [wire044, wire062, wire158, wire206, wire227, wire279, wire302]),
  (wire223, [wire062, wire158, wire206, wire223, wire279, wire302]),
  (wire223, [wire062, wire158, wire206, wire223, wire227, wire279, wire302]),
  (wire288, [wire062, wire158, wire206, wire227, wire279, wire288, wire302]),
  (wire270, [wire062, wire158, wire206, wire227, wire270, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject09_01 : fastRejected smallTarget 7 frame09.2 block09_01 = true := by
  decide +kernel

def block09_02 : List Frame := [
  (wire310, [wire062, wire158, wire206, wire227, wire279, wire302, wire310]),
  (wire291, [wire062, wire158, wire206, wire227, wire279, wire291, wire302]),
  (wire174, [wire062, wire174, wire206, wire227, wire279, wire302]),
  (wire174, [wire062, wire158, wire174, wire206, wire279, wire302]),
  (wire174, [wire062, wire158, wire174, wire206, wire227, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject09_02 : fastRejected smallTarget 7 frame09.2 block09_02 = true := by
  decide +kernel

def block09_03 : List Frame := [
  (wire340, [wire062, wire158, wire206, wire227, wire279, wire302, wire340]),
  (wire261, [wire062, wire158, wire206, wire227, wire261, wire279, wire302]),
  (wire334, [wire062, wire158, wire206, wire227, wire279, wire302, wire334]),
  (wire234, [wire062, wire206, wire227, wire234, wire279, wire302]),
  (wire234, [wire062, wire158, wire206, wire227, wire234, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject09_03 : fastRejected smallTarget 7 frame09.2 block09_03 = true := by
  decide +kernel

def block09_04 : List Frame := [
  (wire126, [wire062, wire126, wire158, wire227, wire279, wire302]),
  (wire126, [wire062, wire126, wire158, wire206, wire279, wire302]),
  (wire126, [wire062, wire126, wire158, wire206, wire227, wire279, wire302]),
  (wire359, [wire062, wire158, wire206, wire227, wire279, wire302, wire359]),
  (wire243, [wire062, wire158, wire227, wire243, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject09_04 : fastRejected smallTarget 7 frame09.2 block09_04 = true := by
  decide +kernel

def block09_05 : List Frame := [
  (wire243, [wire062, wire158, wire206, wire227, wire243, wire279, wire302]),
  (wire358, [wire062, wire158, wire227, wire279, wire302, wire358]),
  (wire358, [wire062, wire158, wire206, wire227, wire279, wire302, wire358]),
  (wire240, [wire062, wire158, wire206, wire227, wire240, wire279, wire302]),
  (wire085, [wire062, wire085, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject09_05 : fastRejected smallTarget 7 frame09.2 block09_05 = true := by
  decide +kernel

def block09_06 : List Frame := [
  (wire085, [wire062, wire085, wire158, wire206, wire227, wire279, wire302]),
  (wire364, [wire062, wire158, wire206, wire279, wire302, wire364]),
  (wire364, [wire062, wire158, wire206, wire227, wire279, wire302, wire364]),
  (wire219, [wire062, wire158, wire206, wire219, wire279, wire302]),
  (wire219, [wire062, wire158, wire206, wire219, wire227, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject09_06 : fastRejected smallTarget 7 frame09.2 block09_06 = true := by
  decide +kernel

def block09_07 : List Frame := [
  (wire236, [wire062, wire158, wire206, wire236, wire279, wire302]),
  (wire236, [wire062, wire158, wire206, wire227, wire236, wire279, wire302]),
  (wire104, [wire062, wire104, wire158, wire206, wire279]),
  (wire104, [wire062, wire104, wire158, wire206, wire279, wire302]),
  (wire104, [wire062, wire104, wire158, wire206, wire227, wire279])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject09_07 : fastRejected smallTarget 7 frame09.2 block09_07 = true := by
  decide +kernel

def block09_08 : List Frame := [
  (wire104, [wire062, wire104, wire158, wire206, wire227, wire279, wire302]),
  (wire363, [wire062, wire158, wire206, wire279, wire302, wire363]),
  (wire363, [wire062, wire158, wire206, wire227, wire279, wire302, wire363]),
  (wire218, [wire062, wire158, wire206, wire218, wire279]),
  (wire218, [wire062, wire158, wire206, wire218, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject09_08 : fastRejected smallTarget 7 frame09.2 block09_08 = true := by
  decide +kernel

def block09_09 : List Frame := [
  (wire218, [wire062, wire158, wire206, wire218, wire227, wire279]),
  (wire218, [wire062, wire158, wire206, wire218, wire227, wire279, wire302]),
  (wire233, [wire062, wire158, wire206, wire233, wire279, wire302]),
  (wire233, [wire062, wire158, wire206, wire227, wire233, wire279, wire302]),
  (wire251, [wire062, wire158, wire206, wire227, wire251, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject09_09 : fastRejected smallTarget 7 frame09.2 block09_09 = true := by
  decide +kernel

def block09_10 : List Frame := [
  (wire321, [wire062, wire158, wire206, wire227, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject09_10 : fastRejected smallTarget 7 frame09.2 block09_10 = true := by
  decide +kernel

def children09 : List Frame := ([block09_00, block09_01, block09_02, block09_03, block09_04, block09_05, block09_06, block09_07, block09_08, block09_09, block09_10] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match09 :
    branchRows smallTarget 7 frame09.1 smallRaw frame09.2 = children09 := by decide +kernel

theorem rejected09 : fastRejected smallTarget 7 frame09.2 children09 = true := by
  simp only [children09, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject09_00, reject09_01, reject09_02, reject09_03, reject09_04, reject09_05, reject09_06, reject09_07, reject09_08, reject09_09, reject09_10] <;> rfl

theorem close09 (k : Nat) (hk : k ≤ 8) (hn : frame09.2.Nodup) :
    ¬Tagged smallTarget k frame09.2.toFinset frame09.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame09.1) (w := frame09.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match09] at hv
  exact closeTaggedLeaf smallRise rejected09 v hv l hle hnd

def frame10 : Frame := (wire126, [wire062, wire126, wire158, wire206, wire279, wire302])

def block10_00 : List Frame := [
  (wire011, [wire011, wire062, wire158, wire206, wire279, wire302]),
  (wire011, [wire011, wire062, wire126, wire158, wire206, wire279, wire302]),
  (wire129, [wire062, wire129, wire158, wire206, wire279, wire302]),
  (wire129, [wire062, wire126, wire129, wire158, wire206, wire279, wire302]),
  (wire053, [wire053, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject10_00 : fastRejected smallTarget 7 frame10.2 block10_00 = true := by
  decide +kernel

def block10_01 : List Frame := [
  (wire053, [wire053, wire062, wire126, wire158, wire206, wire279, wire302]),
  (wire125, [wire062, wire125, wire158, wire206, wire279, wire302]),
  (wire125, [wire062, wire125, wire126, wire158, wire206, wire279, wire302]),
  (wire167, [wire062, wire126, wire167, wire206, wire279, wire302]),
  (wire167, [wire062, wire126, wire158, wire167, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject10_01 : fastRejected smallTarget 7 frame10.2 block10_01 = true := by
  decide +kernel

def block10_02 : List Frame := [
  (wire151, [wire062, wire126, wire151, wire206, wire279, wire302]),
  (wire151, [wire062, wire126, wire151, wire158, wire206, wire279, wire302]),
  (wire217, [wire062, wire126, wire158, wire206, wire217, wire279, wire302]),
  (wire198, [wire062, wire126, wire158, wire198, wire206, wire279, wire302]),
  (wire288, [wire062, wire126, wire158, wire206, wire279, wire288, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject10_02 : fastRejected smallTarget 7 frame10.2 block10_02 = true := by
  decide +kernel

def block10_03 : List Frame := [
  (wire270, [wire062, wire126, wire158, wire206, wire270, wire279, wire302]),
  (wire310, [wire062, wire126, wire158, wire206, wire279, wire302, wire310]),
  (wire291, [wire062, wire126, wire158, wire206, wire279, wire291, wire302]),
  (wire112, [wire062, wire112, wire158, wire206, wire279, wire302]),
  (wire112, [wire062, wire112, wire126, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject10_03 : fastRejected smallTarget 7 frame10.2 block10_03 = true := by
  decide +kernel

def block10_04 : List Frame := [
  (wire112, [wire062, wire112, wire126, wire158, wire206, wire279, wire302]),
  (wire227, [wire062, wire158, wire206, wire227, wire279, wire302]),
  (wire227, [wire062, wire126, wire158, wire227, wire279, wire302]),
  (wire227, [wire062, wire126, wire158, wire206, wire227, wire279, wire302]),
  (wire033, [wire033, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject10_04 : fastRejected smallTarget 7 frame10.2 block10_04 = true := by
  decide +kernel

def block10_05 : List Frame := [
  (wire033, [wire033, wire062, wire126, wire158, wire206, wire279, wire302]),
  (wire325, [wire062, wire158, wire206, wire302, wire325]),
  (wire325, [wire062, wire158, wire206, wire279, wire302, wire325]),
  (wire325, [wire062, wire126, wire158, wire206, wire302, wire325]),
  (wire325, [wire062, wire126, wire158, wire206, wire279, wire302, wire325])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject10_05 : fastRejected smallTarget 7 frame10.2 block10_05 = true := by
  decide +kernel

def block10_06 : List Frame := [
  (wire122, [wire062, wire122, wire158, wire206, wire279, wire302]),
  (wire122, [wire062, wire122, wire126, wire158, wire206, wire279, wire302]),
  (wire274, [wire062, wire158, wire206, wire274, wire302]),
  (wire274, [wire062, wire158, wire206, wire274, wire279, wire302]),
  (wire274, [wire062, wire126, wire158, wire206, wire274, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject10_06 : fastRejected smallTarget 7 frame10.2 block10_06 = true := by
  decide +kernel

def block10_07 : List Frame := [
  (wire274, [wire062, wire126, wire158, wire206, wire274, wire279, wire302]),
  (wire032, [wire032, wire062, wire158, wire206, wire279, wire302]),
  (wire032, [wire032, wire062, wire126, wire158, wire206, wire279, wire302]),
  (wire328, [wire062, wire158, wire206, wire279, wire302, wire328]),
  (wire328, [wire062, wire126, wire158, wire206, wire279, wire302, wire328])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject10_07 : fastRejected smallTarget 7 frame10.2 block10_07 = true := by
  decide +kernel

def block10_08 : List Frame := [
  (wire124, [wire062, wire124, wire158, wire206, wire279, wire302]),
  (wire124, [wire062, wire124, wire126, wire158, wire206, wire279, wire302]),
  (wire295, [wire062, wire158, wire206, wire279, wire295, wire302]),
  (wire295, [wire062, wire126, wire158, wire206, wire279, wire295, wire302]),
  (wire174, [wire062, wire126, wire174, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject10_08 : fastRejected smallTarget 7 frame10.2 block10_08 = true := by
  decide +kernel

def block10_09 : List Frame := [
  (wire174, [wire062, wire126, wire174, wire206, wire279, wire302]),
  (wire174, [wire062, wire126, wire158, wire174, wire279, wire302]),
  (wire174, [wire062, wire126, wire158, wire174, wire206, wire279, wire302]),
  (wire340, [wire062, wire126, wire158, wire206, wire279, wire302, wire340]),
  (wire140, [wire062, wire126, wire140, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject10_09 : fastRejected smallTarget 7 frame10.2 block10_09 = true := by
  decide +kernel

def block10_10 : List Frame := [
  (wire261, [wire062, wire126, wire158, wire206, wire261, wire279, wire302]),
  (wire334, [wire062, wire126, wire158, wire206, wire279, wire302, wire334]),
  (wire131, [wire062, wire126, wire131, wire158, wire206, wire279, wire302]),
  (wire234, [wire062, wire126, wire206, wire234, wire279, wire302]),
  (wire234, [wire062, wire126, wire158, wire206, wire234, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject10_10 : fastRejected smallTarget 7 frame10.2 block10_10 = true := by
  decide +kernel

def block10_11 : List Frame := [
  (wire359, [wire062, wire126, wire158, wire206, wire279, wire302, wire359]),
  (wire188, [wire062, wire126, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire062, wire126, wire158, wire206, wire243, wire279, wire302]),
  (wire358, [wire062, wire126, wire158, wire206, wire279, wire302, wire358]),
  (wire179, [wire062, wire126, wire158, wire179, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject10_11 : fastRejected smallTarget 7 frame10.2 block10_11 = true := by
  decide +kernel

def block10_12 : List Frame := [
  (wire240, [wire062, wire126, wire158, wire206, wire240, wire279, wire302]),
  (wire251, [wire062, wire126, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire062, wire126, wire158, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject10_12 : fastRejected smallTarget 7 frame10.2 block10_12 = true := by
  decide +kernel

def children10 : List Frame := ([block10_00, block10_01, block10_02, block10_03, block10_04, block10_05, block10_06, block10_07, block10_08, block10_09, block10_10, block10_11, block10_12] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match10 :
    branchRows smallTarget 7 frame10.1 smallRaw frame10.2 = children10 := by decide +kernel

theorem rejected10 : fastRejected smallTarget 7 frame10.2 children10 = true := by
  simp only [children10, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject10_00, reject10_01, reject10_02, reject10_03, reject10_04, reject10_05, reject10_06, reject10_07, reject10_08, reject10_09, reject10_10, reject10_11, reject10_12] <;> rfl

theorem close10 (k : Nat) (hk : k ≤ 8) (hn : frame10.2.Nodup) :
    ¬Tagged smallTarget k frame10.2.toFinset frame10.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame10.1) (w := frame10.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match10] at hv
  exact closeTaggedLeaf smallRise rejected10 v hv l hle hnd

def frame11 : Frame := (wire174, [wire062, wire158, wire174, wire206, wire279, wire302])

def block11_00 : List Frame := [
  (wire017, [wire017, wire062, wire158, wire206, wire279, wire302]),
  (wire017, [wire017, wire062, wire158, wire174, wire206, wire279, wire302]),
  (wire177, [wire062, wire158, wire177, wire206, wire279, wire302]),
  (wire177, [wire062, wire158, wire174, wire177, wire206, wire279, wire302]),
  (wire048, [wire048, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject11_00 : fastRejected smallTarget 7 frame11.2 block11_00 = true := by
  decide +kernel

def block11_01 : List Frame := [
  (wire048, [wire048, wire062, wire158, wire174, wire206, wire279, wire302]),
  (wire172, [wire062, wire158, wire172, wire206, wire279, wire302]),
  (wire172, [wire062, wire158, wire172, wire174, wire206, wire279, wire302]),
  (wire217, [wire062, wire158, wire174, wire206, wire217, wire279, wire302]),
  (wire198, [wire062, wire158, wire174, wire198, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject11_01 : fastRejected smallTarget 7 frame11.2 block11_01 = true := by
  decide +kernel

def block11_02 : List Frame := [
  (wire288, [wire062, wire158, wire174, wire206, wire279, wire288, wire302]),
  (wire270, [wire062, wire158, wire174, wire206, wire270, wire279, wire302]),
  (wire310, [wire062, wire158, wire174, wire206, wire279, wire302, wire310]),
  (wire291, [wire062, wire158, wire174, wire206, wire279, wire291, wire302]),
  (wire227, [wire062, wire174, wire206, wire227, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject11_02 : fastRejected smallTarget 7 frame11.2 block11_02 = true := by
  decide +kernel

def block11_03 : List Frame := [
  (wire227, [wire062, wire158, wire206, wire227, wire279, wire302]),
  (wire227, [wire062, wire158, wire174, wire206, wire227, wire279, wire302]),
  (wire340, [wire062, wire158, wire174, wire206, wire279, wire302, wire340]),
  (wire261, [wire062, wire158, wire174, wire206, wire261, wire279, wire302]),
  (wire334, [wire062, wire158, wire174, wire206, wire279, wire302, wire334])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject11_03 : fastRejected smallTarget 7 frame11.2 block11_03 = true := by
  decide +kernel

def block11_04 : List Frame := [
  (wire234, [wire062, wire158, wire174, wire206, wire234, wire279, wire302]),
  (wire112, [wire062, wire112, wire158, wire206, wire279, wire302]),
  (wire112, [wire062, wire112, wire158, wire174, wire279, wire302]),
  (wire112, [wire062, wire112, wire158, wire174, wire206, wire279, wire302]),
  (wire073, [wire062, wire073, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject11_04 : fastRejected smallTarget 7 frame11.2 block11_04 = true := by
  decide +kernel

def block11_05 : List Frame := [
  (wire073, [wire062, wire073, wire158, wire174, wire206, wire279, wire302]),
  (wire345, [wire062, wire158, wire206, wire279, wire302, wire345]),
  (wire345, [wire062, wire158, wire174, wire206, wire279, wire302, wire345]),
  (wire170, [wire062, wire158, wire170, wire206, wire279, wire302]),
  (wire170, [wire062, wire158, wire170, wire174, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject11_05 : fastRejected smallTarget 7 frame11.2 block11_05 = true := by
  decide +kernel

def block11_06 : List Frame := [
  (wire259, [wire062, wire158, wire206, wire259, wire279, wire302]),
  (wire259, [wire062, wire158, wire174, wire206, wire259, wire279, wire302]),
  (wire003, [wire003, wire062, wire158, wire206, wire279, wire302]),
  (wire003, [wire003, wire062, wire158, wire174, wire206, wire279, wire302]),
  (wire348, [wire062, wire158, wire206, wire279, wire302, wire348])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject11_06 : fastRejected smallTarget 7 frame11.2 block11_06 = true := by
  decide +kernel

def block11_07 : List Frame := [
  (wire348, [wire062, wire158, wire174, wire206, wire279, wire302, wire348]),
  (wire173, [wire062, wire158, wire173, wire206, wire279, wire302]),
  (wire173, [wire062, wire158, wire173, wire174, wire206, wire279, wire302]),
  (wire299, [wire062, wire158, wire206, wire279, wire299, wire302]),
  (wire299, [wire062, wire158, wire174, wire206, wire279, wire299, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject11_07 : fastRejected smallTarget 7 frame11.2 block11_07 = true := by
  decide +kernel

def block11_08 : List Frame := [
  (wire359, [wire062, wire158, wire174, wire206, wire279, wire302, wire359]),
  (wire188, [wire062, wire158, wire174, wire188, wire206, wire279, wire302]),
  (wire243, [wire062, wire158, wire174, wire243, wire279, wire302]),
  (wire243, [wire062, wire158, wire174, wire206, wire243, wire279, wire302]),
  (wire358, [wire062, wire158, wire174, wire279, wire302, wire358])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject11_08 : fastRejected smallTarget 7 frame11.2 block11_08 = true := by
  decide +kernel

def block11_09 : List Frame := [
  (wire358, [wire062, wire158, wire174, wire206, wire279, wire302, wire358]),
  (wire179, [wire062, wire158, wire174, wire179, wire279, wire302]),
  (wire179, [wire062, wire158, wire174, wire179, wire206, wire279, wire302]),
  (wire240, [wire062, wire158, wire174, wire206, wire240, wire279, wire302]),
  (wire251, [wire062, wire158, wire174, wire206, wire251, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject11_09 : fastRejected smallTarget 7 frame11.2 block11_09 = true := by
  decide +kernel

def block11_10 : List Frame := [
  (wire321, [wire062, wire158, wire174, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject11_10 : fastRejected smallTarget 7 frame11.2 block11_10 = true := by
  decide +kernel

def children11 : List Frame := ([block11_00, block11_01, block11_02, block11_03, block11_04, block11_05, block11_06, block11_07, block11_08, block11_09, block11_10] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match11 :
    branchRows smallTarget 7 frame11.1 smallRaw frame11.2 = children11 := by decide +kernel

theorem rejected11 : fastRejected smallTarget 7 frame11.2 children11 = true := by
  simp only [children11, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject11_00, reject11_01, reject11_02, reject11_03, reject11_04, reject11_05, reject11_06, reject11_07, reject11_08, reject11_09, reject11_10] <;> rfl

theorem close11 (k : Nat) (hk : k ≤ 8) (hn : frame11.2.Nodup) :
    ¬Tagged smallTarget k frame11.2.toFinset frame11.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame11.1) (w := frame11.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match11] at hv
  exact closeTaggedLeaf smallRise rejected11 v hv l hle hnd

def frame12 : Frame := (wire251, [wire062, wire158, wire206, wire251, wire279, wire302])

def block12_00 : List Frame := [
  (wire034, [wire034, wire062, wire158, wire206, wire279, wire302]),
  (wire034, [wire034, wire062, wire158, wire206, wire251, wire279, wire302]),
  (wire257, [wire062, wire158, wire206, wire257, wire279, wire302]),
  (wire257, [wire062, wire158, wire206, wire251, wire257, wire279, wire302]),
  (wire031, [wire031, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject12_00 : fastRejected smallTarget 7 frame12.2 block12_00 = true := by
  decide +kernel

def block12_01 : List Frame := [
  (wire031, [wire031, wire062, wire158, wire206, wire251, wire279, wire302]),
  (wire250, [wire062, wire158, wire206, wire250, wire279, wire302]),
  (wire250, [wire062, wire158, wire206, wire250, wire251, wire279, wire302]),
  (wire288, [wire062, wire158, wire206, wire251, wire279, wire288, wire302]),
  (wire270, [wire062, wire158, wire206, wire251, wire270, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject12_01 : fastRejected smallTarget 7 frame12.2 block12_01 = true := by
  decide +kernel

def block12_02 : List Frame := [
  (wire310, [wire062, wire158, wire206, wire251, wire279, wire302, wire310]),
  (wire291, [wire062, wire158, wire206, wire251, wire279, wire291, wire302]),
  (wire064, [wire062, wire064, wire158, wire206, wire279, wire302]),
  (wire064, [wire062, wire064, wire158, wire206, wire251, wire279, wire302]),
  (wire332, [wire062, wire158, wire206, wire279, wire302, wire332])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject12_02 : fastRejected smallTarget 7 frame12.2 block12_02 = true := by
  decide +kernel

def block12_03 : List Frame := [
  (wire332, [wire062, wire158, wire206, wire251, wire279, wire302, wire332]),
  (wire148, [wire062, wire148, wire158, wire206, wire279, wire302]),
  (wire148, [wire062, wire148, wire158, wire206, wire251, wire279, wire302]),
  (wire232, [wire062, wire158, wire206, wire232, wire279, wire302]),
  (wire232, [wire062, wire158, wire206, wire232, wire251, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject12_03 : fastRejected smallTarget 7 frame12.2 block12_03 = true := by
  decide +kernel

def block12_04 : List Frame := [
  (wire340, [wire062, wire158, wire206, wire251, wire279, wire302, wire340]),
  (wire261, [wire062, wire158, wire206, wire251, wire261, wire279, wire302]),
  (wire334, [wire062, wire158, wire206, wire251, wire279, wire302, wire334]),
  (wire063, [wire062, wire063, wire158, wire206, wire279, wire302]),
  (wire063, [wire062, wire063, wire158, wire206, wire251, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject12_04 : fastRejected smallTarget 7 frame12.2 block12_04 = true := by
  decide +kernel

def block12_05 : List Frame := [
  (wire357, [wire062, wire158, wire206, wire279, wire302, wire357]),
  (wire357, [wire062, wire158, wire206, wire251, wire279, wire302, wire357]),
  (wire197, [wire062, wire158, wire197, wire206, wire279, wire302]),
  (wire197, [wire062, wire158, wire197, wire206, wire251, wire279, wire302]),
  (wire239, [wire062, wire158, wire206, wire239, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject12_05 : fastRejected smallTarget 7 frame12.2 block12_05 = true := by
  decide +kernel

def block12_06 : List Frame := [
  (wire239, [wire062, wire158, wire206, wire239, wire251, wire279, wire302]),
  (wire359, [wire062, wire158, wire206, wire251, wire279, wire302, wire359]),
  (wire358, [wire062, wire158, wire206, wire251, wire279, wire302, wire358]),
  (wire077, [wire062, wire077, wire158, wire206, wire279, wire302]),
  (wire077, [wire062, wire077, wire158, wire206, wire251, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject12_06 : fastRejected smallTarget 7 frame12.2 block12_06 = true := by
  decide +kernel

def block12_07 : List Frame := [
  (wire077, [wire062, wire077, wire158, wire206, wire251, wire279, wire302]),
  (wire093, [wire062, wire093, wire158, wire206, wire279, wire302]),
  (wire093, [wire062, wire093, wire158, wire206, wire251, wire279]),
  (wire093, [wire062, wire093, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire062, wire158, wire206, wire251, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject12_07 : fastRejected smallTarget 7 frame12.2 block12_07 = true := by
  decide +kernel

def block12_08 : List Frame := [
  (wire321, [wire062, wire158, wire206, wire251, wire302, wire321]),
  (wire321, [wire062, wire158, wire206, wire251, wire279, wire321]),
  (wire321, [wire062, wire158, wire206, wire251, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject12_08 : fastRejected smallTarget 7 frame12.2 block12_08 = true := by
  decide +kernel

def children12 : List Frame := ([block12_00, block12_01, block12_02, block12_03, block12_04, block12_05, block12_06, block12_07, block12_08] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match12 :
    branchRows smallTarget 7 frame12.1 smallRaw frame12.2 = children12 := by decide +kernel

theorem rejected12 : fastRejected smallTarget 7 frame12.2 children12 = true := by
  simp only [children12, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject12_00, reject12_01, reject12_02, reject12_03, reject12_04, reject12_05, reject12_06, reject12_07, reject12_08] <;> rfl

theorem close12 (k : Nat) (hk : k ≤ 8) (hn : frame12.2.Nodup) :
    ¬Tagged smallTarget k frame12.2.toFinset frame12.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame12.1) (w := frame12.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match12] at hv
  exact closeTaggedLeaf smallRise rejected12 v hv l hle hnd

def frame13 : Frame := (wire321, [wire062, wire158, wire206, wire279, wire302, wire321])

def block13_00 : List Frame := [
  (wire042, [wire042, wire062, wire158, wire206, wire279, wire302]),
  (wire042, [wire042, wire062, wire158, wire206, wire279, wire302, wire321]),
  (wire322, [wire062, wire158, wire206, wire279, wire302, wire322]),
  (wire322, [wire062, wire158, wire206, wire279, wire302, wire321, wire322]),
  (wire023, [wire023, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject13_00 : fastRejected smallTarget 7 frame13.2 block13_00 = true := by
  decide +kernel

def block13_01 : List Frame := [
  (wire023, [wire023, wire062, wire158, wire206, wire279, wire302, wire321]),
  (wire314, [wire062, wire158, wire206, wire279, wire302, wire314]),
  (wire314, [wire062, wire158, wire206, wire279, wire302, wire314, wire321]),
  (wire340, [wire062, wire158, wire206, wire302, wire321, wire340]),
  (wire340, [wire062, wire158, wire206, wire279, wire302, wire321, wire340])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject13_01 : fastRejected smallTarget 7 frame13.2 block13_01 = true := by
  decide +kernel

def block13_02 : List Frame := [
  (wire334, [wire062, wire158, wire206, wire279, wire302, wire321, wire334]),
  (wire117, [wire062, wire117, wire158, wire206, wire279, wire302]),
  (wire117, [wire062, wire117, wire158, wire206, wire279, wire302, wire321]),
  (wire341, [wire062, wire158, wire206, wire279, wire302, wire341]),
  (wire341, [wire062, wire158, wire206, wire279, wire302, wire321, wire341])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject13_02 : fastRejected smallTarget 7 frame13.2 block13_02 = true := by
  decide +kernel

def block13_03 : List Frame := [
  (wire123, [wire062, wire123, wire158, wire206, wire279, wire302]),
  (wire123, [wire062, wire123, wire158, wire206, wire279, wire302, wire321]),
  (wire262, [wire062, wire158, wire206, wire262, wire279, wire302]),
  (wire262, [wire062, wire158, wire206, wire262, wire279, wire302, wire321]),
  (wire359, [wire062, wire158, wire206, wire302, wire321, wire359])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject13_03 : fastRejected smallTarget 7 frame13.2 block13_03 = true := by
  decide +kernel

def block13_04 : List Frame := [
  (wire359, [wire062, wire158, wire206, wire279, wire302, wire321, wire359]),
  (wire358, [wire062, wire158, wire206, wire279, wire302, wire321, wire358]),
  (wire120, [wire062, wire120, wire158, wire206, wire279, wire302]),
  (wire120, [wire062, wire120, wire158, wire206, wire279, wire302, wire321]),
  (wire360, [wire062, wire158, wire206, wire279, wire302, wire360])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject13_04 : fastRejected smallTarget 7 frame13.2 block13_04 = true := by
  decide +kernel

def block13_05 : List Frame := [
  (wire360, [wire062, wire158, wire206, wire279, wire302, wire321, wire360]),
  (wire171, [wire062, wire158, wire171, wire206, wire279, wire302]),
  (wire171, [wire062, wire158, wire171, wire206, wire279, wire302, wire321]),
  (wire245, [wire062, wire158, wire206, wire245, wire279, wire302]),
  (wire245, [wire062, wire158, wire206, wire245, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject13_05 : fastRejected smallTarget 7 frame13.2 block13_05 = true := by
  decide +kernel

def block13_06 : List Frame := [
  (wire093, [wire062, wire093, wire158, wire206, wire302, wire321]),
  (wire093, [wire062, wire093, wire158, wire206, wire279, wire302]),
  (wire093, [wire062, wire093, wire158, wire206, wire279, wire302, wire321]),
  (wire077, [wire062, wire077, wire158, wire206, wire279, wire321]),
  (wire077, [wire062, wire077, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject13_06 : fastRejected smallTarget 7 frame13.2 block13_06 = true := by
  decide +kernel

def block13_07 : List Frame := [
  (wire077, [wire062, wire077, wire158, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject13_07 : fastRejected smallTarget 7 frame13.2 block13_07 = true := by
  decide +kernel

def children13 : List Frame := ([block13_00, block13_01, block13_02, block13_03, block13_04, block13_05, block13_06, block13_07] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match13 :
    branchRows smallTarget 7 frame13.1 smallRaw frame13.2 = children13 := by decide +kernel

theorem rejected13 : fastRejected smallTarget 7 frame13.2 children13 = true := by
  simp only [children13, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject13_00, reject13_01, reject13_02, reject13_03, reject13_04, reject13_05, reject13_06, reject13_07] <;> rfl

theorem close13 (k : Nat) (hk : k ≤ 8) (hn : frame13.2.Nodup) :
    ¬Tagged smallTarget k frame13.2.toFinset frame13.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame13.1) (w := frame13.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match13] at hv
  exact closeTaggedLeaf smallRise rejected13 v hv l hle hnd

def frame14 : Frame := (wire077, [wire062, wire077, wire158, wire206, wire279, wire302])

def block14_00 : List Frame := [
  (wire010, [wire010, wire062, wire158, wire206, wire279, wire302]),
  (wire010, [wire010, wire062, wire077, wire158, wire206, wire279, wire302]),
  (wire080, [wire062, wire080, wire158, wire206, wire279, wire302]),
  (wire080, [wire062, wire077, wire080, wire158, wire206, wire279, wire302]),
  (wire054, [wire054, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject14_00 : fastRejected smallTarget 7 frame14.2 block14_00 = true := by
  decide +kernel

def block14_01 : List Frame := [
  (wire054, [wire054, wire062, wire077, wire158, wire206, wire279, wire302]),
  (wire076, [wire062, wire076, wire158, wire206, wire279, wire302]),
  (wire076, [wire062, wire076, wire077, wire158, wire206, wire279, wire302]),
  (wire167, [wire062, wire077, wire158, wire167, wire206, wire279, wire302]),
  (wire151, [wire062, wire077, wire151, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject14_01 : fastRejected smallTarget 7 frame14.2 block14_01 = true := by
  decide +kernel

def block14_02 : List Frame := [
  (wire217, [wire062, wire077, wire158, wire206, wire217, wire279, wire302]),
  (wire198, [wire062, wire077, wire158, wire198, wire206, wire279, wire302]),
  (wire288, [wire062, wire077, wire158, wire206, wire288, wire302]),
  (wire288, [wire062, wire077, wire158, wire206, wire279, wire288, wire302]),
  (wire270, [wire062, wire077, wire158, wire206, wire270, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject14_02 : fastRejected smallTarget 7 frame14.2 block14_02 = true := by
  decide +kernel

def block14_03 : List Frame := [
  (wire270, [wire062, wire077, wire158, wire206, wire270, wire279, wire302]),
  (wire310, [wire062, wire077, wire158, wire206, wire279, wire302, wire310]),
  (wire291, [wire062, wire077, wire158, wire206, wire279, wire291, wire302]),
  (wire066, [wire062, wire066, wire158, wire206, wire279, wire302]),
  (wire066, [wire062, wire066, wire077, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject14_03 : fastRejected smallTarget 7 frame14.2 block14_03 = true := by
  decide +kernel

def block14_04 : List Frame := [
  (wire169, [wire062, wire169, wire206, wire279, wire302]),
  (wire169, [wire062, wire158, wire169, wire206, wire279, wire302]),
  (wire169, [wire062, wire077, wire169, wire206, wire279, wire302]),
  (wire169, [wire062, wire077, wire158, wire169, wire206, wire279, wire302]),
  (wire074, [wire062, wire074, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject14_04 : fastRejected smallTarget 7 frame14.2 block14_04 = true := by
  decide +kernel

def block14_05 : List Frame := [
  (wire074, [wire062, wire074, wire077, wire158, wire206, wire279, wire302]),
  (wire146, [wire062, wire146, wire206, wire279, wire302]),
  (wire146, [wire062, wire146, wire158, wire206, wire279, wire302]),
  (wire146, [wire062, wire077, wire146, wire206, wire279, wire302]),
  (wire146, [wire062, wire077, wire146, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject14_05 : fastRejected smallTarget 7 frame14.2 block14_05 = true := by
  decide +kernel

def block14_06 : List Frame := [
  (wire075, [wire062, wire075, wire158, wire206, wire279, wire302]),
  (wire075, [wire062, wire075, wire077, wire158, wire206, wire279, wire302]),
  (wire209, [wire062, wire158, wire206, wire209, wire279, wire302]),
  (wire209, [wire062, wire077, wire158, wire206, wire209, wire279, wire302]),
  (wire014, [wire014, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject14_06 : fastRejected smallTarget 7 frame14.2 block14_06 = true := by
  decide +kernel

def block14_07 : List Frame := [
  (wire014, [wire014, wire062, wire077, wire158, wire206, wire279, wire302]),
  (wire193, [wire062, wire158, wire193, wire206, wire279, wire302]),
  (wire193, [wire062, wire077, wire158, wire193, wire206, wire279, wire302]),
  (wire251, [wire062, wire158, wire206, wire251, wire279, wire302]),
  (wire251, [wire062, wire077, wire158, wire206, wire251, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject14_07 : fastRejected smallTarget 7 frame14.2 block14_07 = true := by
  decide +kernel

def block14_08 : List Frame := [
  (wire251, [wire062, wire077, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire062, wire158, wire206, wire279, wire302, wire321]),
  (wire321, [wire062, wire077, wire158, wire206, wire279, wire321]),
  (wire321, [wire062, wire077, wire158, wire206, wire279, wire302, wire321]),
  (wire112, [wire062, wire077, wire112, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject14_08 : fastRejected smallTarget 7 frame14.2 block14_08 = true := by
  decide +kernel

def block14_09 : List Frame := [
  (wire227, [wire062, wire077, wire158, wire206, wire227, wire279, wire302]),
  (wire126, [wire062, wire077, wire126, wire158, wire206, wire279, wire302]),
  (wire174, [wire062, wire077, wire158, wire174, wire206, wire279, wire302]),
  (wire340, [wire062, wire077, wire158, wire206, wire302, wire340]),
  (wire340, [wire062, wire077, wire158, wire206, wire279, wire302, wire340])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject14_09 : fastRejected smallTarget 7 frame14.2 block14_09 = true := by
  decide +kernel

def block14_10 : List Frame := [
  (wire140, [wire062, wire077, wire140, wire158, wire206, wire279, wire302]),
  (wire261, [wire062, wire077, wire158, wire206, wire261, wire302]),
  (wire261, [wire062, wire077, wire158, wire206, wire261, wire279, wire302]),
  (wire103, [wire062, wire077, wire103, wire158, wire206, wire279, wire302]),
  (wire334, [wire062, wire077, wire158, wire206, wire279, wire302, wire334])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject14_10 : fastRejected smallTarget 7 frame14.2 block14_10 = true := by
  decide +kernel

def block14_11 : List Frame := [
  (wire131, [wire062, wire077, wire131, wire158, wire206, wire279, wire302]),
  (wire234, [wire062, wire077, wire158, wire206, wire234, wire279, wire302]),
  (wire082, [wire062, wire077, wire082, wire158, wire206, wire279, wire302]),
  (wire359, [wire062, wire077, wire158, wire206, wire302, wire359]),
  (wire359, [wire062, wire077, wire158, wire206, wire279, wire302, wire359])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject14_11 : fastRejected smallTarget 7 frame14.2 block14_11 = true := by
  decide +kernel

def block14_12 : List Frame := [
  (wire188, [wire062, wire077, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire062, wire077, wire158, wire206, wire243, wire302]),
  (wire243, [wire062, wire077, wire158, wire206, wire243, wire279, wire302]),
  (wire099, [wire062, wire077, wire099, wire158, wire206, wire279, wire302]),
  (wire358, [wire062, wire077, wire158, wire206, wire279, wire302, wire358])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject14_12 : fastRejected smallTarget 7 frame14.2 block14_12 = true := by
  decide +kernel

def block14_13 : List Frame := [
  (wire179, [wire062, wire077, wire158, wire179, wire206, wire279, wire302]),
  (wire240, [wire062, wire077, wire158, wire206, wire240, wire279, wire302]),
  (wire093, [wire062, wire077, wire093, wire158, wire206]),
  (wire093, [wire062, wire077, wire093, wire158, wire206, wire302]),
  (wire093, [wire062, wire077, wire093, wire158, wire206, wire279])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject14_13 : fastRejected smallTarget 7 frame14.2 block14_13 = true := by
  decide +kernel

def block14_14 : List Frame := [
  (wire093, [wire062, wire077, wire093, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject14_14 : fastRejected smallTarget 7 frame14.2 block14_14 = true := by
  decide +kernel

def children14 : List Frame := ([block14_00, block14_01, block14_02, block14_03, block14_04, block14_05, block14_06, block14_07, block14_08, block14_09, block14_10, block14_11, block14_12, block14_13, block14_14] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match14 :
    branchRows smallTarget 7 frame14.1 smallRaw frame14.2 = children14 := by decide +kernel

theorem rejected14 : fastRejected smallTarget 7 frame14.2 children14 = true := by
  simp only [children14, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject14_00, reject14_01, reject14_02, reject14_03, reject14_04, reject14_05, reject14_06, reject14_07, reject14_08, reject14_09, reject14_10, reject14_11, reject14_12, reject14_13, reject14_14] <;> rfl

theorem close14 (k : Nat) (hk : k ≤ 8) (hn : frame14.2.Nodup) :
    ¬Tagged smallTarget k frame14.2.toFinset frame14.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame14.1) (w := frame14.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match14] at hv
  exact closeTaggedLeaf smallRise rejected14 v hv l hle hnd

def frame15 : Frame := (wire093, [wire062, wire093, wire158, wire206, wire279, wire302])

def block15_00 : List Frame := [
  (wire008, [wire008, wire062, wire158, wire206, wire279, wire302]),
  (wire008, [wire008, wire062, wire093, wire158, wire206, wire279, wire302]),
  (wire096, [wire062, wire096, wire158, wire206, wire279, wire302]),
  (wire096, [wire062, wire093, wire096, wire158, wire206, wire279, wire302]),
  (wire056, [wire056, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject15_00 : fastRejected smallTarget 7 frame15.2 block15_00 = true := by
  decide +kernel

def block15_01 : List Frame := [
  (wire056, [wire056, wire062, wire093, wire158, wire206, wire279, wire302]),
  (wire089, [wire062, wire089, wire158, wire206, wire279, wire302]),
  (wire089, [wire062, wire089, wire093, wire158, wire206, wire279, wire302]),
  (wire167, [wire062, wire093, wire158, wire167, wire206, wire279, wire302]),
  (wire151, [wire062, wire093, wire151, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject15_01 : fastRejected smallTarget 7 frame15.2 block15_01 = true := by
  decide +kernel

def block15_02 : List Frame := [
  (wire217, [wire062, wire093, wire158, wire206, wire217, wire279, wire302]),
  (wire198, [wire062, wire093, wire158, wire198, wire206, wire279, wire302]),
  (wire288, [wire062, wire093, wire158, wire206, wire279, wire288, wire302]),
  (wire270, [wire062, wire093, wire158, wire206, wire270, wire279, wire302]),
  (wire310, [wire062, wire093, wire158, wire206, wire279, wire302, wire310])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject15_02 : fastRejected smallTarget 7 frame15.2 block15_02 = true := by
  decide +kernel

def block15_03 : List Frame := [
  (wire291, [wire062, wire093, wire158, wire206, wire279, wire291, wire302]),
  (wire091, [wire062, wire091, wire158, wire206, wire279, wire302]),
  (wire091, [wire062, wire091, wire093, wire158, wire206, wire279, wire302]),
  (wire160, [wire062, wire158, wire160, wire206, wire279, wire302]),
  (wire160, [wire062, wire093, wire158, wire160, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject15_03 : fastRejected smallTarget 7 frame15.2 block15_03 = true := by
  decide +kernel

def block15_04 : List Frame := [
  (wire006, [wire006, wire062, wire158, wire206, wire279, wire302]),
  (wire006, [wire006, wire062, wire093, wire158, wire206, wire279, wire302]),
  (wire137, [wire062, wire137, wire158, wire206, wire279, wire302]),
  (wire137, [wire062, wire093, wire137, wire158, wire206, wire279, wire302]),
  (wire090, [wire062, wire090, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject15_04 : fastRejected smallTarget 7 frame15.2 block15_04 = true := by
  decide +kernel

def block15_05 : List Frame := [
  (wire090, [wire062, wire090, wire093, wire158, wire206, wire279, wire302]),
  (wire207, [wire062, wire158, wire206, wire207, wire279, wire302]),
  (wire207, [wire062, wire093, wire158, wire206, wire207, wire279, wire302]),
  (wire007, [wire007, wire062, wire158, wire206, wire279, wire302]),
  (wire007, [wire007, wire062, wire093, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject15_05 : fastRejected smallTarget 7 frame15.2 block15_05 = true := by
  decide +kernel

def block15_06 : List Frame := [
  (wire186, [wire062, wire158, wire186, wire206, wire279, wire302]),
  (wire186, [wire062, wire093, wire158, wire186, wire206, wire279, wire302]),
  (wire321, [wire062, wire158, wire206, wire279, wire302, wire321]),
  (wire321, [wire062, wire093, wire158, wire206, wire302, wire321]),
  (wire321, [wire062, wire093, wire158, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject15_06 : fastRejected smallTarget 7 frame15.2 block15_06 = true := by
  decide +kernel

def block15_07 : List Frame := [
  (wire251, [wire062, wire158, wire206, wire251, wire279, wire302]),
  (wire251, [wire062, wire093, wire158, wire206, wire251, wire279]),
  (wire251, [wire062, wire093, wire158, wire206, wire251, wire279, wire302]),
  (wire112, [wire062, wire093, wire112, wire158, wire206, wire279, wire302]),
  (wire227, [wire062, wire093, wire158, wire206, wire227, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject15_07 : fastRejected smallTarget 7 frame15.2 block15_07 = true := by
  decide +kernel

def block15_08 : List Frame := [
  (wire126, [wire062, wire093, wire126, wire158, wire206, wire279, wire302]),
  (wire174, [wire062, wire093, wire158, wire174, wire206, wire279, wire302]),
  (wire340, [wire062, wire093, wire158, wire206, wire279, wire302, wire340]),
  (wire140, [wire062, wire093, wire140, wire158, wire206, wire279, wire302]),
  (wire261, [wire062, wire093, wire158, wire206, wire261, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject15_08 : fastRejected smallTarget 7 frame15.2 block15_08 = true := by
  decide +kernel

def block15_09 : List Frame := [
  (wire103, [wire062, wire093, wire103, wire158, wire206, wire279, wire302]),
  (wire334, [wire062, wire093, wire158, wire206, wire279, wire302, wire334]),
  (wire131, [wire062, wire093, wire131, wire158, wire206, wire279, wire302]),
  (wire234, [wire062, wire093, wire158, wire206, wire234, wire279, wire302]),
  (wire359, [wire062, wire093, wire158, wire206, wire279, wire302, wire359])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject15_09 : fastRejected smallTarget 7 frame15.2 block15_09 = true := by
  decide +kernel

def block15_10 : List Frame := [
  (wire188, [wire062, wire093, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire062, wire093, wire158, wire206, wire243, wire279, wire302]),
  (wire099, [wire062, wire093, wire099, wire158, wire206, wire279, wire302]),
  (wire358, [wire062, wire093, wire158, wire206, wire279, wire302, wire358]),
  (wire179, [wire062, wire093, wire158, wire179, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject15_10 : fastRejected smallTarget 7 frame15.2 block15_10 = true := by
  decide +kernel

def block15_11 : List Frame := [
  (wire240, [wire062, wire093, wire158, wire206, wire240, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject15_11 : fastRejected smallTarget 7 frame15.2 block15_11 = true := by
  decide +kernel

def children15 : List Frame := ([block15_00, block15_01, block15_02, block15_03, block15_04, block15_05, block15_06, block15_07, block15_08, block15_09, block15_10, block15_11] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match15 :
    branchRows smallTarget 7 frame15.1 smallRaw frame15.2 = children15 := by decide +kernel

theorem rejected15 : fastRejected smallTarget 7 frame15.2 children15 = true := by
  simp only [children15, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject15_00, reject15_01, reject15_02, reject15_03, reject15_04, reject15_05, reject15_06, reject15_07, reject15_08, reject15_09, reject15_10, reject15_11] <;> rfl

theorem close15 (k : Nat) (hk : k ≤ 8) (hn : frame15.2.Nodup) :
    ¬Tagged smallTarget k frame15.2.toFinset frame15.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame15.1) (w := frame15.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match15] at hv
  exact closeTaggedLeaf smallRise rejected15 v hv l hle hnd

def frame16 : Frame := (wire013, [wire013, wire062, wire158, wire206, wire279, wire302])

def block16_00 : List Frame := [
  (wire051, [wire051, wire062, wire158, wire206, wire279, wire302]),
  (wire051, [wire013, wire051, wire158, wire206, wire279, wire302]),
  (wire051, [wire013, wire051, wire062, wire158, wire206, wire279, wire302]),
  (wire151, [wire062, wire151, wire158, wire206, wire279, wire302]),
  (wire151, [wire013, wire062, wire151, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject16_00 : fastRejected smallTarget 7 frame16.2 block16_00 = true := by
  decide +kernel

def block16_01 : List Frame := [
  (wire151, [wire013, wire062, wire151, wire158, wire206, wire279, wire302]),
  (wire004, [wire004, wire062, wire158, wire206, wire279, wire302]),
  (wire004, [wire004, wire013, wire062, wire158, wire206, wire279, wire302]),
  (wire208, [wire062, wire158, wire206, wire208, wire279, wire302]),
  (wire208, [wire013, wire062, wire158, wire206, wire208, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject16_01 : fastRejected smallTarget 7 frame16.2 block16_01 = true := by
  decide +kernel

def block16_02 : List Frame := [
  (wire011, [wire011, wire062, wire158, wire206, wire279, wire302]),
  (wire011, [wire011, wire013, wire062, wire158, wire206, wire279, wire302]),
  (wire202, [wire062, wire158, wire202, wire206, wire279, wire302]),
  (wire202, [wire013, wire062, wire158, wire202, wire206, wire279, wire302]),
  (wire009, [wire009, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject16_02 : fastRejected smallTarget 7 frame16.2 block16_02 = true := by
  decide +kernel

def block16_03 : List Frame := [
  (wire009, [wire009, wire013, wire062, wire158, wire206, wire279, wire302]),
  (wire280, [wire062, wire158, wire206, wire279, wire280, wire302]),
  (wire280, [wire013, wire062, wire158, wire206, wire279, wire280, wire302]),
  (wire005, [wire005, wire062, wire158, wire206, wire279, wire302]),
  (wire005, [wire005, wire013, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject16_03 : fastRejected smallTarget 7 frame16.2 block16_03 = true := by
  decide +kernel

def block16_04 : List Frame := [
  (wire277, [wire062, wire158, wire206, wire277, wire279, wire302]),
  (wire277, [wire013, wire062, wire158, wire206, wire277, wire279, wire302]),
  (wire002, [wire002, wire062, wire158, wire206, wire279, wire302]),
  (wire002, [wire002, wire013, wire062, wire158, wire206, wire279, wire302]),
  (wire304, [wire062, wire158, wire206, wire279, wire302, wire304])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject16_04 : fastRejected smallTarget 7 frame16.2 block16_04 = true := by
  decide +kernel

def block16_05 : List Frame := [
  (wire304, [wire013, wire062, wire158, wire206, wire279, wire302, wire304]),
  (wire012, [wire012, wire062, wire158, wire206, wire279, wire302]),
  (wire012, [wire012, wire013, wire062, wire158, wire206, wire279, wire302]),
  (wire300, [wire062, wire158, wire206, wire279, wire300, wire302]),
  (wire300, [wire013, wire062, wire158, wire206, wire279, wire300, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject16_05 : fastRejected smallTarget 7 frame16.2 block16_05 = true := by
  decide +kernel

def block16_06 : List Frame := [
  (wire167, [wire013, wire167, wire206, wire279, wire302]),
  (wire167, [wire013, wire158, wire167, wire206, wire279, wire302]),
  (wire167, [wire013, wire062, wire167, wire206, wire279, wire302]),
  (wire167, [wire013, wire062, wire158, wire167, wire206, wire279, wire302]),
  (wire020, [wire013, wire020, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject16_06 : fastRejected smallTarget 7 frame16.2 block16_06 = true := by
  decide +kernel

def block16_07 : List Frame := [
  (wire217, [wire013, wire062, wire158, wire206, wire217, wire279, wire302]),
  (wire045, [wire013, wire045, wire062, wire158, wire206, wire279, wire302]),
  (wire198, [wire013, wire062, wire158, wire198, wire206, wire279, wire302]),
  (wire040, [wire013, wire040, wire062, wire158, wire206, wire279, wire302]),
  (wire288, [wire013, wire062, wire158, wire206, wire279, wire288, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject16_07 : fastRejected smallTarget 7 frame16.2 block16_07 = true := by
  decide +kernel

def block16_08 : List Frame := [
  (wire025, [wire013, wire025, wire062, wire158, wire206, wire279, wire302]),
  (wire270, [wire013, wire062, wire158, wire206, wire270, wire279, wire302]),
  (wire038, [wire013, wire038, wire062, wire158, wire206, wire279, wire302]),
  (wire310, [wire013, wire062, wire158, wire206, wire279, wire302, wire310]),
  (wire027, [wire013, wire027, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject16_08 : fastRejected smallTarget 7 frame16.2 block16_08 = true := by
  decide +kernel

def block16_09 : List Frame := [
  (wire291, [wire013, wire062, wire158, wire206, wire279, wire291, wire302]),
  (wire112, [wire013, wire062, wire112, wire158, wire206, wire279, wire302]),
  (wire227, [wire013, wire062, wire158, wire206, wire227, wire279, wire302]),
  (wire126, [wire013, wire062, wire126, wire158, wire206, wire279, wire302]),
  (wire174, [wire013, wire062, wire158, wire174, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject16_09 : fastRejected smallTarget 7 frame16.2 block16_09 = true := by
  decide +kernel

def block16_10 : List Frame := [
  (wire069, [wire013, wire062, wire069, wire158, wire206, wire279, wire302]),
  (wire340, [wire013, wire062, wire158, wire206, wire279, wire302, wire340]),
  (wire140, [wire013, wire062, wire140, wire158, wire206, wire279, wire302]),
  (wire261, [wire013, wire062, wire158, wire206, wire261, wire279, wire302]),
  (wire103, [wire013, wire062, wire103, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject16_10 : fastRejected smallTarget 7 frame16.2 block16_10 = true := by
  decide +kernel

def block16_11 : List Frame := [
  (wire334, [wire013, wire062, wire158, wire206, wire279, wire302, wire334]),
  (wire131, [wire013, wire062, wire131, wire158, wire206, wire279, wire302]),
  (wire234, [wire013, wire062, wire158, wire206, wire234, wire279, wire302]),
  (wire082, [wire013, wire062, wire082, wire158, wire206, wire279, wire302]),
  (wire359, [wire013, wire062, wire158, wire206, wire279, wire302, wire359])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject16_11 : fastRejected smallTarget 7 frame16.2 block16_11 = true := by
  decide +kernel

def block16_12 : List Frame := [
  (wire188, [wire013, wire062, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire013, wire062, wire158, wire206, wire243, wire279, wire302]),
  (wire099, [wire013, wire062, wire099, wire158, wire206, wire279, wire302]),
  (wire358, [wire013, wire062, wire158, wire206, wire279, wire302, wire358]),
  (wire179, [wire013, wire062, wire158, wire179, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject16_12 : fastRejected smallTarget 7 frame16.2 block16_12 = true := by
  decide +kernel

def block16_13 : List Frame := [
  (wire240, [wire013, wire062, wire158, wire206, wire240, wire279, wire302]),
  (wire251, [wire013, wire062, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire013, wire062, wire158, wire206, wire279, wire302, wire321]),
  (wire077, [wire013, wire062, wire077, wire158, wire206, wire279, wire302]),
  (wire093, [wire013, wire062, wire093, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject16_13 : fastRejected smallTarget 7 frame16.2 block16_13 = true := by
  decide +kernel

def children16 : List Frame := ([block16_00, block16_01, block16_02, block16_03, block16_04, block16_05, block16_06, block16_07, block16_08, block16_09, block16_10, block16_11, block16_12, block16_13] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match16 :
    branchRows smallTarget 7 frame16.1 smallRaw frame16.2 = children16 := by decide +kernel

theorem rejected16 : fastRejected smallTarget 7 frame16.2 children16 = true := by
  simp only [children16, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject16_00, reject16_01, reject16_02, reject16_03, reject16_04, reject16_05, reject16_06, reject16_07, reject16_08, reject16_09, reject16_10, reject16_11, reject16_12, reject16_13] <;> rfl

theorem close16 (k : Nat) (hk : k ≤ 8) (hn : frame16.2.Nodup) :
    ¬Tagged smallTarget k frame16.2.toFinset frame16.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame16.1) (w := frame16.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match16] at hv
  exact closeTaggedLeaf smallRise rejected16 v hv l hle hnd

def frame17 : Frame := (wire167, [wire062, wire158, wire167, wire206, wire279, wire302])

def block17_00 : List Frame := [
  (wire151, [wire151, wire158, wire167, wire206, wire279, wire302]),
  (wire151, [wire062, wire151, wire158, wire206, wire279, wire302]),
  (wire151, [wire062, wire151, wire158, wire167, wire206, wire279, wire302]),
  (wire217, [wire062, wire158, wire167, wire206, wire217, wire279, wire302]),
  (wire198, [wire062, wire158, wire167, wire198, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject17_00 : fastRejected smallTarget 7 frame17.2 block17_00 = true := by
  decide +kernel

def block17_01 : List Frame := [
  (wire288, [wire062, wire158, wire167, wire206, wire279, wire288, wire302]),
  (wire270, [wire062, wire158, wire167, wire206, wire270, wire279, wire302]),
  (wire310, [wire062, wire158, wire167, wire206, wire279, wire302, wire310]),
  (wire291, [wire062, wire158, wire167, wire206, wire279, wire291, wire302]),
  (wire051, [wire051, wire062, wire167, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject17_01 : fastRejected smallTarget 7 frame17.2 block17_01 = true := by
  decide +kernel

def block17_02 : List Frame := [
  (wire051, [wire051, wire062, wire158, wire206, wire279, wire302]),
  (wire051, [wire051, wire062, wire158, wire167, wire206, wire279, wire302]),
  (wire227, [wire062, wire167, wire206, wire227, wire279, wire302]),
  (wire227, [wire062, wire158, wire167, wire206, wire227, wire279, wire302]),
  (wire174, [wire062, wire158, wire167, wire174, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject17_02 : fastRejected smallTarget 7 frame17.2 block17_02 = true := by
  decide +kernel

def block17_03 : List Frame := [
  (wire340, [wire062, wire158, wire167, wire206, wire279, wire302, wire340]),
  (wire261, [wire062, wire158, wire167, wire206, wire261, wire279, wire302]),
  (wire334, [wire062, wire158, wire167, wire206, wire279, wire302, wire334]),
  (wire234, [wire062, wire167, wire206, wire234, wire279, wire302]),
  (wire234, [wire062, wire158, wire167, wire206, wire234, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject17_03 : fastRejected smallTarget 7 frame17.2 block17_03 = true := by
  decide +kernel

def block17_04 : List Frame := [
  (wire115, [wire062, wire115, wire158, wire206, wire279, wire302]),
  (wire115, [wire062, wire115, wire158, wire167, wire206, wire279, wire302]),
  (wire228, [wire062, wire158, wire206, wire228, wire279, wire302]),
  (wire228, [wire062, wire158, wire167, wire206, wire228, wire279, wire302]),
  (wire128, [wire062, wire128, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject17_04 : fastRejected smallTarget 7 frame17.2 block17_04 = true := by
  decide +kernel

def block17_05 : List Frame := [
  (wire128, [wire062, wire128, wire158, wire167, wire206, wire279, wire302]),
  (wire172, [wire062, wire158, wire172, wire206, wire279, wire302]),
  (wire172, [wire062, wire158, wire167, wire172, wire206, wire279, wire302]),
  (wire071, [wire062, wire071, wire158, wire206, wire279, wire302]),
  (wire071, [wire062, wire071, wire158, wire167, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject17_05 : fastRejected smallTarget 7 frame17.2 block17_05 = true := by
  decide +kernel

def block17_06 : List Frame := [
  (wire342, [wire062, wire158, wire206, wire279, wire302, wire342]),
  (wire342, [wire062, wire158, wire167, wire206, wire279, wire302, wire342]),
  (wire143, [wire062, wire143, wire158, wire206, wire279, wire302]),
  (wire143, [wire062, wire143, wire158, wire167, wire206, wire279, wire302]),
  (wire260, [wire062, wire158, wire206, wire260, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject17_06 : fastRejected smallTarget 7 frame17.2 block17_06 = true := by
  decide +kernel

def block17_07 : List Frame := [
  (wire260, [wire062, wire158, wire167, wire206, wire260, wire279, wire302]),
  (wire109, [wire062, wire109, wire158, wire206, wire279, wire302]),
  (wire109, [wire062, wire109, wire158, wire167, wire206, wire279, wire302]),
  (wire336, [wire062, wire158, wire206, wire279, wire302, wire336]),
  (wire336, [wire062, wire158, wire167, wire206, wire279, wire302, wire336])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject17_07 : fastRejected smallTarget 7 frame17.2 block17_07 = true := by
  decide +kernel

def block17_08 : List Frame := [
  (wire133, [wire062, wire133, wire158, wire206, wire279, wire302]),
  (wire133, [wire062, wire133, wire158, wire167, wire206, wire279, wire302]),
  (wire229, [wire062, wire158, wire206, wire229, wire279, wire302]),
  (wire229, [wire062, wire158, wire167, wire206, wire229, wire279, wire302]),
  (wire359, [wire062, wire158, wire167, wire206, wire279, wire302, wire359])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject17_08 : fastRejected smallTarget 7 frame17.2 block17_08 = true := by
  decide +kernel

def block17_09 : List Frame := [
  (wire188, [wire062, wire158, wire167, wire188, wire206, wire279, wire302]),
  (wire243, [wire062, wire158, wire167, wire206, wire243, wire279, wire302]),
  (wire358, [wire062, wire158, wire167, wire206, wire279, wire302, wire358]),
  (wire179, [wire062, wire158, wire167, wire179, wire206, wire279, wire302]),
  (wire240, [wire062, wire158, wire167, wire206, wire240, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject17_09 : fastRejected smallTarget 7 frame17.2 block17_09 = true := by
  decide +kernel

def block17_10 : List Frame := [
  (wire251, [wire062, wire158, wire167, wire206, wire251, wire279, wire302]),
  (wire321, [wire062, wire158, wire167, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject17_10 : fastRejected smallTarget 7 frame17.2 block17_10 = true := by
  decide +kernel

def children17 : List Frame := ([block17_00, block17_01, block17_02, block17_03, block17_04, block17_05, block17_06, block17_07, block17_08, block17_09, block17_10] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match17 :
    branchRows smallTarget 7 frame17.1 smallRaw frame17.2 = children17 := by decide +kernel

theorem rejected17 : fastRejected smallTarget 7 frame17.2 children17 = true := by
  simp only [children17, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject17_00, reject17_01, reject17_02, reject17_03, reject17_04, reject17_05, reject17_06, reject17_07, reject17_08, reject17_09, reject17_10] <;> rfl

theorem close17 (k : Nat) (hk : k ≤ 8) (hn : frame17.2.Nodup) :
    ¬Tagged smallTarget k frame17.2.toFinset frame17.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame17.1) (w := frame17.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match17] at hv
  exact closeTaggedLeaf smallRise rejected17 v hv l hle hnd

def frame18 : Frame := (wire051, [wire051, wire062, wire158, wire206, wire279, wire302])

def block18_00 : List Frame := [
  (wire013, [wire013, wire062, wire158, wire206, wire279, wire302]),
  (wire013, [wire013, wire051, wire158, wire206, wire279, wire302]),
  (wire013, [wire013, wire051, wire062, wire158, wire206, wire279, wire302]),
  (wire167, [wire062, wire158, wire167, wire206, wire279, wire302]),
  (wire167, [wire051, wire062, wire167, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject18_00 : fastRejected smallTarget 7 frame18.2 block18_00 = true := by
  decide +kernel

def block18_01 : List Frame := [
  (wire167, [wire051, wire062, wire158, wire167, wire206, wire279, wire302]),
  (wire017, [wire017, wire062, wire158, wire206, wire279, wire302]),
  (wire017, [wire017, wire051, wire062, wire158, wire206, wire279, wire302]),
  (wire216, [wire062, wire158, wire206, wire216, wire279, wire302]),
  (wire216, [wire051, wire062, wire158, wire206, wire216, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject18_01 : fastRejected smallTarget 7 frame18.2 block18_01 = true := by
  decide +kernel

def block18_02 : List Frame := [
  (wire044, [wire044, wire062, wire158, wire206, wire279, wire302]),
  (wire044, [wire044, wire051, wire062, wire158, wire206, wire279, wire302]),
  (wire201, [wire062, wire158, wire201, wire206, wire279, wire302]),
  (wire201, [wire051, wire062, wire158, wire201, wire206, wire279, wire302]),
  (wire035, [wire035, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject18_02 : fastRejected smallTarget 7 frame18.2 block18_02 = true := by
  decide +kernel

def block18_03 : List Frame := [
  (wire035, [wire035, wire051, wire062, wire158, wire206, wire279, wire302]),
  (wire287, [wire062, wire158, wire206, wire279, wire287, wire302]),
  (wire287, [wire051, wire062, wire158, wire206, wire279, wire287, wire302]),
  (wire024, [wire024, wire062, wire158, wire206, wire279, wire302]),
  (wire024, [wire024, wire051, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject18_03 : fastRejected smallTarget 7 frame18.2 block18_03 = true := by
  decide +kernel

def block18_04 : List Frame := [
  (wire272, [wire062, wire158, wire206, wire272, wire279, wire302]),
  (wire272, [wire051, wire062, wire158, wire206, wire272, wire279, wire302]),
  (wire036, [wire036, wire062, wire158, wire206, wire279, wire302]),
  (wire036, [wire036, wire051, wire062, wire158, wire206, wire279, wire302]),
  (wire308, [wire062, wire158, wire206, wire279, wire302, wire308])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject18_04 : fastRejected smallTarget 7 frame18.2 block18_04 = true := by
  decide +kernel

def block18_05 : List Frame := [
  (wire308, [wire051, wire062, wire158, wire206, wire279, wire302, wire308]),
  (wire022, [wire022, wire062, wire158, wire206, wire279, wire302]),
  (wire022, [wire022, wire051, wire062, wire158, wire206, wire279, wire302]),
  (wire293, [wire062, wire158, wire206, wire279, wire293, wire302]),
  (wire293, [wire051, wire062, wire158, wire206, wire279, wire293, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject18_05 : fastRejected smallTarget 7 frame18.2 block18_05 = true := by
  decide +kernel

def block18_06 : List Frame := [
  (wire151, [wire051, wire151, wire206, wire279, wire302]),
  (wire151, [wire051, wire151, wire158, wire206, wire279, wire302]),
  (wire151, [wire051, wire062, wire151, wire206, wire279, wire302]),
  (wire151, [wire051, wire062, wire151, wire158, wire206, wire279, wire302]),
  (wire217, [wire051, wire062, wire158, wire206, wire217, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject18_06 : fastRejected smallTarget 7 frame18.2 block18_06 = true := by
  decide +kernel

def block18_07 : List Frame := [
  (wire198, [wire051, wire062, wire158, wire198, wire206, wire279, wire302]),
  (wire288, [wire051, wire062, wire158, wire206, wire279, wire288, wire302]),
  (wire270, [wire051, wire062, wire158, wire206, wire270, wire279, wire302]),
  (wire310, [wire051, wire062, wire158, wire206, wire279, wire302, wire310]),
  (wire291, [wire051, wire062, wire158, wire206, wire279, wire291, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject18_07 : fastRejected smallTarget 7 frame18.2 block18_07 = true := by
  decide +kernel

def block18_08 : List Frame := [
  (wire112, [wire051, wire062, wire112, wire158, wire206, wire279, wire302]),
  (wire227, [wire051, wire062, wire158, wire206, wire227, wire279, wire302]),
  (wire126, [wire051, wire062, wire126, wire158, wire206, wire279, wire302]),
  (wire174, [wire051, wire062, wire158, wire174, wire206, wire279, wire302]),
  (wire069, [wire051, wire062, wire069, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject18_08 : fastRejected smallTarget 7 frame18.2 block18_08 = true := by
  decide +kernel

def block18_09 : List Frame := [
  (wire340, [wire051, wire062, wire158, wire206, wire279, wire302, wire340]),
  (wire140, [wire051, wire062, wire140, wire158, wire206, wire279, wire302]),
  (wire261, [wire051, wire062, wire158, wire206, wire261, wire279, wire302]),
  (wire103, [wire051, wire062, wire103, wire158, wire206, wire279, wire302]),
  (wire334, [wire051, wire062, wire158, wire206, wire279, wire302, wire334])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject18_09 : fastRejected smallTarget 7 frame18.2 block18_09 = true := by
  decide +kernel

def block18_10 : List Frame := [
  (wire131, [wire051, wire062, wire131, wire158, wire206, wire279, wire302]),
  (wire234, [wire051, wire062, wire158, wire206, wire234, wire279, wire302]),
  (wire082, [wire051, wire062, wire082, wire158, wire206, wire279, wire302]),
  (wire359, [wire051, wire062, wire158, wire206, wire279, wire302, wire359]),
  (wire188, [wire051, wire062, wire158, wire188, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject18_10 : fastRejected smallTarget 7 frame18.2 block18_10 = true := by
  decide +kernel

def block18_11 : List Frame := [
  (wire243, [wire051, wire062, wire158, wire206, wire243, wire279, wire302]),
  (wire099, [wire051, wire062, wire099, wire158, wire206, wire279, wire302]),
  (wire358, [wire051, wire062, wire158, wire206, wire279, wire302, wire358]),
  (wire179, [wire051, wire062, wire158, wire179, wire206, wire279, wire302]),
  (wire240, [wire051, wire062, wire158, wire206, wire240, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject18_11 : fastRejected smallTarget 7 frame18.2 block18_11 = true := by
  decide +kernel

def block18_12 : List Frame := [
  (wire251, [wire051, wire062, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire051, wire062, wire158, wire206, wire279, wire302, wire321]),
  (wire077, [wire051, wire062, wire077, wire158, wire206, wire279, wire302]),
  (wire093, [wire051, wire062, wire093, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject18_12 : fastRejected smallTarget 7 frame18.2 block18_12 = true := by
  decide +kernel

def children18 : List Frame := ([block18_00, block18_01, block18_02, block18_03, block18_04, block18_05, block18_06, block18_07, block18_08, block18_09, block18_10, block18_11, block18_12] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match18 :
    branchRows smallTarget 7 frame18.1 smallRaw frame18.2 = children18 := by decide +kernel

theorem rejected18 : fastRejected smallTarget 7 frame18.2 children18 = true := by
  simp only [children18, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject18_00, reject18_01, reject18_02, reject18_03, reject18_04, reject18_05, reject18_06, reject18_07, reject18_08, reject18_09, reject18_10, reject18_11, reject18_12] <;> rfl

theorem close18 (k : Nat) (hk : k ≤ 8) (hn : frame18.2.Nodup) :
    ¬Tagged smallTarget k frame18.2.toFinset frame18.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame18.1) (w := frame18.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match18] at hv
  exact closeTaggedLeaf smallRise rejected18 v hv l hle hnd

def frame19 : Frame := (wire151, [wire062, wire151, wire158, wire206, wire279, wire302])

def block19_00 : List Frame := [
  (wire167, [wire151, wire158, wire167, wire206, wire279, wire302]),
  (wire167, [wire062, wire158, wire167, wire206, wire279, wire302]),
  (wire167, [wire062, wire151, wire158, wire167, wire206, wire279, wire302]),
  (wire217, [wire062, wire151, wire158, wire206, wire217, wire279, wire302]),
  (wire198, [wire062, wire151, wire158, wire198, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject19_00 : fastRejected smallTarget 7 frame19.2 block19_00 = true := by
  decide +kernel

def block19_01 : List Frame := [
  (wire288, [wire062, wire151, wire158, wire206, wire279, wire288, wire302]),
  (wire270, [wire062, wire151, wire158, wire206, wire270, wire279, wire302]),
  (wire310, [wire062, wire151, wire158, wire206, wire279, wire302, wire310]),
  (wire291, [wire062, wire151, wire158, wire206, wire279, wire291, wire302]),
  (wire013, [wire013, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject19_01 : fastRejected smallTarget 7 frame19.2 block19_01 = true := by
  decide +kernel

def block19_02 : List Frame := [
  (wire013, [wire013, wire062, wire151, wire206, wire279, wire302]),
  (wire013, [wire013, wire062, wire151, wire158, wire206, wire279, wire302]),
  (wire111, [wire062, wire111, wire158, wire206, wire279, wire302]),
  (wire111, [wire062, wire111, wire151, wire158, wire206, wire279, wire302]),
  (wire225, [wire062, wire158, wire225, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject19_02 : fastRejected smallTarget 7 frame19.2 block19_02 = true := by
  decide +kernel

def block19_03 : List Frame := [
  (wire225, [wire062, wire158, wire206, wire225, wire279, wire302]),
  (wire225, [wire062, wire151, wire158, wire225, wire279, wire302]),
  (wire225, [wire062, wire151, wire158, wire206, wire225, wire279, wire302]),
  (wire125, [wire062, wire125, wire158, wire206, wire279, wire302]),
  (wire125, [wire062, wire125, wire151, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject19_03 : fastRejected smallTarget 7 frame19.2 block19_03 = true := by
  decide +kernel

def block19_04 : List Frame := [
  (wire175, [wire062, wire158, wire175, wire279, wire302]),
  (wire175, [wire062, wire158, wire175, wire206, wire279, wire302]),
  (wire175, [wire062, wire151, wire158, wire175, wire279, wire302]),
  (wire175, [wire062, wire151, wire158, wire175, wire206, wire279, wire302]),
  (wire068, [wire062, wire068, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject19_04 : fastRejected smallTarget 7 frame19.2 block19_04 = true := by
  decide +kernel

def block19_05 : List Frame := [
  (wire068, [wire062, wire068, wire151, wire158, wire206, wire279, wire302]),
  (wire339, [wire062, wire158, wire206, wire302, wire339]),
  (wire339, [wire062, wire158, wire206, wire279, wire302, wire339]),
  (wire339, [wire062, wire151, wire158, wire206, wire302, wire339]),
  (wire339, [wire062, wire151, wire158, wire206, wire279, wire302, wire339])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject19_05 : fastRejected smallTarget 7 frame19.2 block19_05 = true := by
  decide +kernel

def block19_06 : List Frame := [
  (wire139, [wire062, wire139, wire158, wire206, wire279, wire302]),
  (wire139, [wire062, wire139, wire151, wire158, wire206, wire279, wire302]),
  (wire263, [wire062, wire158, wire206, wire263, wire302]),
  (wire263, [wire062, wire158, wire206, wire263, wire279, wire302]),
  (wire263, [wire062, wire151, wire158, wire206, wire263, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject19_06 : fastRejected smallTarget 7 frame19.2 block19_06 = true := by
  decide +kernel

def block19_07 : List Frame := [
  (wire263, [wire062, wire151, wire158, wire206, wire263, wire279, wire302]),
  (wire102, [wire062, wire102, wire158, wire206, wire279, wire302]),
  (wire102, [wire062, wire102, wire151, wire158, wire206, wire279, wire302]),
  (wire331, [wire062, wire158, wire206, wire279, wire331]),
  (wire331, [wire062, wire158, wire206, wire279, wire302, wire331])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject19_07 : fastRejected smallTarget 7 frame19.2 block19_07 = true := by
  decide +kernel

def block19_08 : List Frame := [
  (wire331, [wire062, wire151, wire158, wire206, wire279, wire331]),
  (wire331, [wire062, wire151, wire158, wire206, wire279, wire302, wire331]),
  (wire130, [wire062, wire130, wire158, wire206, wire279, wire302]),
  (wire130, [wire062, wire130, wire151, wire158, wire206, wire279, wire302]),
  (wire235, [wire062, wire158, wire206, wire235, wire279])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject19_08 : fastRejected smallTarget 7 frame19.2 block19_08 = true := by
  decide +kernel

def block19_09 : List Frame := [
  (wire235, [wire062, wire158, wire206, wire235, wire279, wire302]),
  (wire235, [wire062, wire151, wire158, wire206, wire235, wire279]),
  (wire235, [wire062, wire151, wire158, wire206, wire235, wire279, wire302]),
  (wire227, [wire062, wire151, wire206, wire227, wire279, wire302]),
  (wire227, [wire062, wire151, wire158, wire206, wire227, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject19_09 : fastRejected smallTarget 7 frame19.2 block19_09 = true := by
  decide +kernel

def block19_10 : List Frame := [
  (wire174, [wire062, wire151, wire158, wire174, wire206, wire279, wire302]),
  (wire340, [wire062, wire151, wire158, wire206, wire279, wire302, wire340]),
  (wire261, [wire062, wire151, wire158, wire206, wire261, wire279, wire302]),
  (wire334, [wire062, wire151, wire158, wire206, wire279, wire302, wire334]),
  (wire234, [wire062, wire151, wire206, wire234, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject19_10 : fastRejected smallTarget 7 frame19.2 block19_10 = true := by
  decide +kernel

def block19_11 : List Frame := [
  (wire234, [wire062, wire151, wire158, wire206, wire234, wire279, wire302]),
  (wire359, [wire062, wire151, wire158, wire206, wire279, wire302, wire359]),
  (wire188, [wire062, wire151, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire062, wire151, wire158, wire206, wire243, wire279, wire302]),
  (wire358, [wire062, wire151, wire158, wire206, wire279, wire302, wire358])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject19_11 : fastRejected smallTarget 7 frame19.2 block19_11 = true := by
  decide +kernel

def block19_12 : List Frame := [
  (wire179, [wire062, wire151, wire158, wire179, wire206, wire279, wire302]),
  (wire240, [wire062, wire151, wire158, wire206, wire240, wire279, wire302]),
  (wire251, [wire062, wire151, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire062, wire151, wire158, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject19_12 : fastRejected smallTarget 7 frame19.2 block19_12 = true := by
  decide +kernel

def children19 : List Frame := ([block19_00, block19_01, block19_02, block19_03, block19_04, block19_05, block19_06, block19_07, block19_08, block19_09, block19_10, block19_11, block19_12] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match19 :
    branchRows smallTarget 7 frame19.1 smallRaw frame19.2 = children19 := by decide +kernel

theorem rejected19 : fastRejected smallTarget 7 frame19.2 children19 = true := by
  simp only [children19, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject19_00, reject19_01, reject19_02, reject19_03, reject19_04, reject19_05, reject19_06, reject19_07, reject19_08, reject19_09, reject19_10, reject19_11, reject19_12] <;> rfl

theorem close19 (k : Nat) (hk : k ≤ 8) (hn : frame19.2.Nodup) :
    ¬Tagged smallTarget k frame19.2.toFinset frame19.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame19.1) (w := frame19.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match19] at hv
  exact closeTaggedLeaf smallRise rejected19 v hv l hle hnd

def frame20 : Frame := (wire040, [wire040, wire062, wire158, wire206, wire279, wire302])

def block20_00 : List Frame := [
  (wire025, [wire025, wire062, wire158, wire206, wire279, wire302]),
  (wire025, [wire025, wire040, wire158, wire206, wire279, wire302]),
  (wire025, [wire025, wire040, wire062, wire158, wire206, wire279, wire302]),
  (wire009, [wire009, wire062, wire158, wire206, wire279, wire302]),
  (wire009, [wire009, wire040, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject20_00 : fastRejected smallTarget 7 frame20.2 block20_00 = true := by
  decide +kernel

def block20_01 : List Frame := [
  (wire164, [wire062, wire158, wire164, wire206, wire279, wire302]),
  (wire164, [wire040, wire062, wire158, wire164, wire206, wire279, wire302]),
  (wire035, [wire035, wire062, wire158, wire206, wire279, wire302]),
  (wire035, [wire035, wire040, wire062, wire158, wire206, wire279, wire302]),
  (wire154, [wire062, wire154, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject20_01 : fastRejected smallTarget 7 frame20.2 block20_01 = true := by
  decide +kernel

def block20_02 : List Frame := [
  (wire154, [wire040, wire062, wire154, wire158, wire206, wire279, wire302]),
  (wire000, [wire000, wire062, wire158, wire206, wire279, wire302]),
  (wire000, [wire000, wire040, wire062, wire158, wire206, wire279, wire302]),
  (wire215, [wire062, wire158, wire206, wire215, wire279, wire302]),
  (wire215, [wire040, wire062, wire158, wire206, wire215, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject20_02 : fastRejected smallTarget 7 frame20.2 block20_02 = true := by
  decide +kernel

def block20_03 : List Frame := [
  (wire039, [wire039, wire062, wire158, wire206, wire279, wire302]),
  (wire039, [wire039, wire040, wire062, wire158, wire206, wire279, wire302]),
  (wire205, [wire062, wire158, wire205, wire206, wire279, wire302]),
  (wire205, [wire040, wire062, wire158, wire205, wire206, wire279, wire302]),
  (wire270, [wire062, wire158, wire206, wire270, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject20_03 : fastRejected smallTarget 7 frame20.2 block20_03 = true := by
  decide +kernel

def block20_04 : List Frame := [
  (wire270, [wire040, wire062, wire158, wire206, wire270, wire302]),
  (wire270, [wire040, wire062, wire158, wire206, wire270, wire279, wire302]),
  (wire034, [wire034, wire062, wire158, wire206, wire279, wire302]),
  (wire034, [wire034, wire040, wire062, wire158, wire206, wire279, wire302]),
  (wire303, [wire062, wire158, wire206, wire279, wire302, wire303])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject20_04 : fastRejected smallTarget 7 frame20.2 block20_04 = true := by
  decide +kernel

def block20_05 : List Frame := [
  (wire303, [wire040, wire062, wire158, wire206, wire279, wire302, wire303]),
  (wire010, [wire010, wire062, wire158, wire206, wire279, wire302]),
  (wire010, [wire010, wire040, wire062, wire158, wire206, wire279, wire302]),
  (wire294, [wire062, wire158, wire206, wire279, wire294, wire302]),
  (wire294, [wire040, wire062, wire158, wire206, wire279, wire294, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject20_05 : fastRejected smallTarget 7 frame20.2 block20_05 = true := by
  decide +kernel

def block20_06 : List Frame := [
  (wire167, [wire040, wire062, wire158, wire167, wire206, wire279, wire302]),
  (wire051, [wire040, wire051, wire062, wire158, wire206, wire279, wire302]),
  (wire151, [wire040, wire062, wire151, wire158, wire206, wire279, wire302]),
  (wire217, [wire040, wire062, wire158, wire206, wire217, wire279, wire302]),
  (wire045, [wire040, wire045, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject20_06 : fastRejected smallTarget 7 frame20.2 block20_06 = true := by
  decide +kernel

def block20_07 : List Frame := [
  (wire198, [wire040, wire062, wire158, wire198, wire206, wire279, wire302]),
  (wire288, [wire040, wire158, wire206, wire288, wire302]),
  (wire288, [wire040, wire158, wire206, wire279, wire288, wire302]),
  (wire288, [wire040, wire062, wire158, wire206, wire288, wire302]),
  (wire288, [wire040, wire062, wire158, wire206, wire279, wire288, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject20_07 : fastRejected smallTarget 7 frame20.2 block20_07 = true := by
  decide +kernel

def block20_08 : List Frame := [
  (wire310, [wire040, wire062, wire158, wire206, wire279, wire302, wire310]),
  (wire291, [wire040, wire062, wire158, wire206, wire279, wire291, wire302]),
  (wire112, [wire040, wire062, wire112, wire158, wire206, wire279, wire302]),
  (wire227, [wire040, wire062, wire158, wire206, wire227, wire279, wire302]),
  (wire126, [wire040, wire062, wire126, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject20_08 : fastRejected smallTarget 7 frame20.2 block20_08 = true := by
  decide +kernel

def block20_09 : List Frame := [
  (wire174, [wire040, wire062, wire158, wire174, wire206, wire279, wire302]),
  (wire069, [wire040, wire062, wire069, wire158, wire206, wire279, wire302]),
  (wire340, [wire040, wire062, wire158, wire206, wire302, wire340]),
  (wire340, [wire040, wire062, wire158, wire206, wire279, wire302, wire340]),
  (wire140, [wire040, wire062, wire140, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject20_09 : fastRejected smallTarget 7 frame20.2 block20_09 = true := by
  decide +kernel

def block20_10 : List Frame := [
  (wire261, [wire040, wire062, wire158, wire206, wire261, wire302]),
  (wire261, [wire040, wire062, wire158, wire206, wire261, wire279, wire302]),
  (wire103, [wire040, wire062, wire103, wire158, wire206, wire279, wire302]),
  (wire334, [wire040, wire062, wire158, wire206, wire279, wire302, wire334]),
  (wire131, [wire040, wire062, wire131, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject20_10 : fastRejected smallTarget 7 frame20.2 block20_10 = true := by
  decide +kernel

def block20_11 : List Frame := [
  (wire234, [wire040, wire062, wire158, wire206, wire234, wire279, wire302]),
  (wire082, [wire040, wire062, wire082, wire158, wire206, wire279, wire302]),
  (wire359, [wire040, wire062, wire158, wire206, wire302, wire359]),
  (wire359, [wire040, wire062, wire158, wire206, wire279, wire302, wire359]),
  (wire188, [wire040, wire062, wire158, wire188, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject20_11 : fastRejected smallTarget 7 frame20.2 block20_11 = true := by
  decide +kernel

def block20_12 : List Frame := [
  (wire243, [wire040, wire062, wire158, wire206, wire243, wire302]),
  (wire243, [wire040, wire062, wire158, wire206, wire243, wire279, wire302]),
  (wire099, [wire040, wire062, wire099, wire158, wire206, wire279, wire302]),
  (wire358, [wire040, wire062, wire158, wire206, wire279, wire302, wire358]),
  (wire179, [wire040, wire062, wire158, wire179, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject20_12 : fastRejected smallTarget 7 frame20.2 block20_12 = true := by
  decide +kernel

def block20_13 : List Frame := [
  (wire240, [wire040, wire062, wire158, wire206, wire240, wire279, wire302]),
  (wire251, [wire040, wire062, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire040, wire062, wire158, wire206, wire279, wire302, wire321]),
  (wire077, [wire040, wire062, wire077, wire158, wire206, wire279, wire302]),
  (wire093, [wire040, wire062, wire093, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject20_13 : fastRejected smallTarget 7 frame20.2 block20_13 = true := by
  decide +kernel

def children20 : List Frame := ([block20_00, block20_01, block20_02, block20_03, block20_04, block20_05, block20_06, block20_07, block20_08, block20_09, block20_10, block20_11, block20_12, block20_13] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match20 :
    branchRows smallTarget 7 frame20.1 smallRaw frame20.2 = children20 := by decide +kernel

theorem rejected20 : fastRejected smallTarget 7 frame20.2 children20 = true := by
  simp only [children20, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject20_00, reject20_01, reject20_02, reject20_03, reject20_04, reject20_05, reject20_06, reject20_07, reject20_08, reject20_09, reject20_10, reject20_11, reject20_12, reject20_13] <;> rfl

theorem close20 (k : Nat) (hk : k ≤ 8) (hn : frame20.2.Nodup) :
    ¬Tagged smallTarget k frame20.2.toFinset frame20.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame20.1) (w := frame20.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match20] at hv
  exact closeTaggedLeaf smallRise rejected20 v hv l hle hnd

def frame21 : Frame := (wire288, [wire062, wire158, wire206, wire279, wire288, wire302])

def block21_00 : List Frame := [
  (wire270, [wire158, wire206, wire270, wire279, wire288, wire302]),
  (wire270, [wire062, wire158, wire206, wire270, wire279, wire302]),
  (wire270, [wire062, wire158, wire206, wire270, wire279, wire288, wire302]),
  (wire310, [wire062, wire158, wire206, wire279, wire288, wire302, wire310]),
  (wire291, [wire062, wire158, wire206, wire279, wire288, wire291, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject21_00 : fastRejected smallTarget 7 frame21.2 block21_00 = true := by
  decide +kernel

def block21_01 : List Frame := [
  (wire340, [wire062, wire158, wire206, wire279, wire288, wire302, wire340]),
  (wire070, [wire062, wire070, wire158, wire206, wire279, wire302]),
  (wire070, [wire062, wire070, wire158, wire206, wire279, wire288, wire302]),
  (wire342, [wire062, wire158, wire206, wire279, wire302, wire342]),
  (wire342, [wire062, wire158, wire206, wire279, wire288, wire302, wire342])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject21_01 : fastRejected smallTarget 7 frame21.2 block21_01 = true := by
  decide +kernel

def block21_02 : List Frame := [
  (wire139, [wire062, wire139, wire158, wire206, wire279, wire302]),
  (wire139, [wire062, wire139, wire158, wire206, wire279, wire288, wire302]),
  (wire264, [wire062, wire158, wire206, wire264, wire279, wire302]),
  (wire264, [wire062, wire158, wire206, wire264, wire279, wire288, wire302]),
  (wire334, [wire062, wire158, wire206, wire279, wire288, wire302, wire334])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject21_02 : fastRejected smallTarget 7 frame21.2 block21_02 = true := by
  decide +kernel

def block21_03 : List Frame := [
  (wire359, [wire062, wire158, wire206, wire279, wire288, wire302, wire359]),
  (wire084, [wire062, wire084, wire158, wire206, wire279, wire302]),
  (wire084, [wire062, wire084, wire158, wire206, wire279, wire288, wire302]),
  (wire362, [wire062, wire158, wire206, wire279, wire302, wire362]),
  (wire362, [wire062, wire158, wire206, wire279, wire288, wire302, wire362])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject21_03 : fastRejected smallTarget 7 frame21.2 block21_03 = true := by
  decide +kernel

def block21_04 : List Frame := [
  (wire187, [wire062, wire158, wire187, wire206, wire279, wire302]),
  (wire187, [wire062, wire158, wire187, wire206, wire279, wire288, wire302]),
  (wire247, [wire062, wire158, wire206, wire247, wire279, wire302]),
  (wire247, [wire062, wire158, wire206, wire247, wire279, wire288, wire302]),
  (wire358, [wire062, wire158, wire206, wire279, wire288, wire302, wire358])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject21_04 : fastRejected smallTarget 7 frame21.2 block21_04 = true := by
  decide +kernel

def block21_05 : List Frame := [
  (wire025, [wire025, wire062, wire158, wire206, wire288, wire302]),
  (wire025, [wire025, wire062, wire158, wire206, wire279, wire302]),
  (wire025, [wire025, wire062, wire158, wire206, wire279, wire288, wire302]),
  (wire321, [wire062, wire158, wire206, wire288, wire302, wire321]),
  (wire321, [wire062, wire158, wire206, wire279, wire288, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject21_05 : fastRejected smallTarget 7 frame21.2 block21_05 = true := by
  decide +kernel

def block21_06 : List Frame := [
  (wire254, [wire062, wire158, wire206, wire254, wire279, wire302]),
  (wire254, [wire062, wire158, wire206, wire254, wire279, wire288, wire302]),
  (wire322, [wire062, wire158, wire206, wire279, wire302, wire322]),
  (wire322, [wire062, wire158, wire206, wire279, wire288, wire302, wire322]),
  (wire078, [wire062, wire078, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject21_06 : fastRejected smallTarget 7 frame21.2 block21_06 = true := by
  decide +kernel

def block21_07 : List Frame := [
  (wire078, [wire062, wire078, wire158, wire206, wire279, wire288, wire302]),
  (wire089, [wire062, wire089, wire158, wire206, wire279, wire302]),
  (wire089, [wire062, wire089, wire158, wire206, wire279, wire288, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject21_07 : fastRejected smallTarget 7 frame21.2 block21_07 = true := by
  decide +kernel

def children21 : List Frame := ([block21_00, block21_01, block21_02, block21_03, block21_04, block21_05, block21_06, block21_07] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match21 :
    branchRows smallTarget 7 frame21.1 smallRaw frame21.2 = children21 := by decide +kernel

theorem rejected21 : fastRejected smallTarget 7 frame21.2 children21 = true := by
  simp only [children21, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject21_00, reject21_01, reject21_02, reject21_03, reject21_04, reject21_05, reject21_06, reject21_07] <;> rfl

theorem close21 (k : Nat) (hk : k ≤ 8) (hn : frame21.2.Nodup) :
    ¬Tagged smallTarget k frame21.2.toFinset frame21.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame21.1) (w := frame21.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match21] at hv
  exact closeTaggedLeaf smallRise rejected21 v hv l hle hnd

def frame22 : Frame := (wire025, [wire025, wire062, wire158, wire206, wire279, wire302])

def block22_00 : List Frame := [
  (wire040, [wire040, wire062, wire158, wire206, wire279, wire302]),
  (wire040, [wire025, wire040, wire158, wire206, wire279, wire302]),
  (wire040, [wire025, wire040, wire062, wire158, wire206, wire279, wire302]),
  (wire005, [wire005, wire062, wire158, wire206, wire279, wire302]),
  (wire005, [wire005, wire025, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject22_00 : fastRejected smallTarget 7 frame22.2 block22_00 = true := by
  decide +kernel

def block22_01 : List Frame := [
  (wire163, [wire062, wire158, wire163, wire206, wire279, wire302]),
  (wire163, [wire025, wire062, wire158, wire163, wire206, wire279, wire302]),
  (wire024, [wire024, wire062, wire158, wire206, wire279, wire302]),
  (wire024, [wire024, wire025, wire062, wire158, wire206, wire279, wire302]),
  (wire155, [wire062, wire155, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject22_01 : fastRejected smallTarget 7 frame22.2 block22_01 = true := by
  decide +kernel

def block22_02 : List Frame := [
  (wire155, [wire025, wire062, wire155, wire158, wire206, wire279, wire302]),
  (wire019, [wire019, wire062, wire158, wire206, wire279, wire302]),
  (wire019, [wire019, wire025, wire062, wire158, wire206, wire279, wire302]),
  (wire210, [wire062, wire158, wire206, wire210, wire279, wire302]),
  (wire210, [wire025, wire062, wire158, wire206, wire210, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject22_02 : fastRejected smallTarget 7 frame22.2 block22_02 = true := by
  decide +kernel

def block22_03 : List Frame := [
  (wire015, [wire015, wire062, wire158, wire206, wire279, wire302]),
  (wire015, [wire015, wire025, wire062, wire158, wire206, wire279, wire302]),
  (wire199, [wire062, wire158, wire199, wire206, wire279, wire302]),
  (wire199, [wire025, wire062, wire158, wire199, wire206, wire279, wire302]),
  (wire288, [wire062, wire158, wire206, wire279, wire288, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject22_03 : fastRejected smallTarget 7 frame22.2 block22_03 = true := by
  decide +kernel

def block22_04 : List Frame := [
  (wire288, [wire025, wire062, wire158, wire206, wire288, wire302]),
  (wire288, [wire025, wire062, wire158, wire206, wire279, wire288, wire302]),
  (wire008, [wire008, wire062, wire158, wire206, wire279, wire302]),
  (wire008, [wire008, wire025, wire062, wire158, wire206, wire279, wire302]),
  (wire309, [wire062, wire158, wire206, wire279, wire302, wire309])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject22_04 : fastRejected smallTarget 7 frame22.2 block22_04 = true := by
  decide +kernel

def block22_05 : List Frame := [
  (wire309, [wire025, wire062, wire158, wire206, wire279, wire302, wire309]),
  (wire023, [wire023, wire062, wire158, wire206, wire279, wire302]),
  (wire023, [wire023, wire025, wire062, wire158, wire206, wire279, wire302]),
  (wire296, [wire062, wire158, wire206, wire279, wire296, wire302]),
  (wire296, [wire025, wire062, wire158, wire206, wire279, wire296, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject22_05 : fastRejected smallTarget 7 frame22.2 block22_05 = true := by
  decide +kernel

def block22_06 : List Frame := [
  (wire167, [wire025, wire062, wire158, wire167, wire206, wire279, wire302]),
  (wire051, [wire025, wire051, wire062, wire158, wire206, wire279, wire302]),
  (wire151, [wire025, wire062, wire151, wire158, wire206, wire279, wire302]),
  (wire217, [wire025, wire062, wire158, wire206, wire217, wire279, wire302]),
  (wire045, [wire025, wire045, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject22_06 : fastRejected smallTarget 7 frame22.2 block22_06 = true := by
  decide +kernel

def block22_07 : List Frame := [
  (wire198, [wire025, wire062, wire158, wire198, wire206, wire279, wire302]),
  (wire270, [wire025, wire158, wire206, wire270, wire302]),
  (wire270, [wire025, wire158, wire206, wire270, wire279, wire302]),
  (wire270, [wire025, wire062, wire158, wire206, wire270, wire302]),
  (wire270, [wire025, wire062, wire158, wire206, wire270, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject22_07 : fastRejected smallTarget 7 frame22.2 block22_07 = true := by
  decide +kernel

def block22_08 : List Frame := [
  (wire038, [wire025, wire038, wire062, wire158, wire206, wire279, wire302]),
  (wire310, [wire025, wire062, wire158, wire206, wire279, wire302, wire310]),
  (wire027, [wire025, wire027, wire062, wire158, wire206, wire279, wire302]),
  (wire291, [wire025, wire062, wire158, wire206, wire279, wire291, wire302]),
  (wire112, [wire025, wire062, wire112, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject22_08 : fastRejected smallTarget 7 frame22.2 block22_08 = true := by
  decide +kernel

def block22_09 : List Frame := [
  (wire227, [wire025, wire062, wire158, wire206, wire227, wire279, wire302]),
  (wire126, [wire025, wire062, wire126, wire158, wire206, wire279, wire302]),
  (wire174, [wire025, wire062, wire158, wire174, wire206, wire279, wire302]),
  (wire069, [wire025, wire062, wire069, wire158, wire206, wire279, wire302]),
  (wire340, [wire025, wire062, wire158, wire206, wire302, wire340])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject22_09 : fastRejected smallTarget 7 frame22.2 block22_09 = true := by
  decide +kernel

def block22_10 : List Frame := [
  (wire340, [wire025, wire062, wire158, wire206, wire279, wire302, wire340]),
  (wire140, [wire025, wire062, wire140, wire158, wire206, wire279, wire302]),
  (wire261, [wire025, wire062, wire158, wire206, wire261, wire302]),
  (wire261, [wire025, wire062, wire158, wire206, wire261, wire279, wire302]),
  (wire103, [wire025, wire062, wire103, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject22_10 : fastRejected smallTarget 7 frame22.2 block22_10 = true := by
  decide +kernel

def block22_11 : List Frame := [
  (wire334, [wire025, wire062, wire158, wire206, wire279, wire302, wire334]),
  (wire131, [wire025, wire062, wire131, wire158, wire206, wire279, wire302]),
  (wire234, [wire025, wire062, wire158, wire206, wire234, wire279, wire302]),
  (wire082, [wire025, wire062, wire082, wire158, wire206, wire279, wire302]),
  (wire359, [wire025, wire062, wire158, wire206, wire302, wire359])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject22_11 : fastRejected smallTarget 7 frame22.2 block22_11 = true := by
  decide +kernel

def block22_12 : List Frame := [
  (wire359, [wire025, wire062, wire158, wire206, wire279, wire302, wire359]),
  (wire188, [wire025, wire062, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire025, wire062, wire158, wire206, wire243, wire302]),
  (wire243, [wire025, wire062, wire158, wire206, wire243, wire279, wire302]),
  (wire099, [wire025, wire062, wire099, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject22_12 : fastRejected smallTarget 7 frame22.2 block22_12 = true := by
  decide +kernel

def block22_13 : List Frame := [
  (wire358, [wire025, wire062, wire158, wire206, wire279, wire302, wire358]),
  (wire179, [wire025, wire062, wire158, wire179, wire206, wire279, wire302]),
  (wire240, [wire025, wire062, wire158, wire206, wire240, wire279, wire302]),
  (wire251, [wire025, wire062, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire025, wire062, wire158, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject22_13 : fastRejected smallTarget 7 frame22.2 block22_13 = true := by
  decide +kernel

def block22_14 : List Frame := [
  (wire077, [wire025, wire062, wire077, wire158, wire206, wire279, wire302]),
  (wire093, [wire025, wire062, wire093, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject22_14 : fastRejected smallTarget 7 frame22.2 block22_14 = true := by
  decide +kernel

def children22 : List Frame := ([block22_00, block22_01, block22_02, block22_03, block22_04, block22_05, block22_06, block22_07, block22_08, block22_09, block22_10, block22_11, block22_12, block22_13, block22_14] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match22 :
    branchRows smallTarget 7 frame22.1 smallRaw frame22.2 = children22 := by decide +kernel

theorem rejected22 : fastRejected smallTarget 7 frame22.2 children22 = true := by
  simp only [children22, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject22_00, reject22_01, reject22_02, reject22_03, reject22_04, reject22_05, reject22_06, reject22_07, reject22_08, reject22_09, reject22_10, reject22_11, reject22_12, reject22_13, reject22_14] <;> rfl

theorem close22 (k : Nat) (hk : k ≤ 8) (hn : frame22.2.Nodup) :
    ¬Tagged smallTarget k frame22.2.toFinset frame22.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame22.1) (w := frame22.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match22] at hv
  exact closeTaggedLeaf smallRise rejected22 v hv l hle hnd

def frame23 : Frame := (wire270, [wire062, wire158, wire206, wire270, wire279, wire302])

def block23_00 : List Frame := [
  (wire288, [wire158, wire206, wire270, wire279, wire288, wire302]),
  (wire288, [wire062, wire158, wire206, wire279, wire288, wire302]),
  (wire288, [wire062, wire158, wire206, wire270, wire279, wire288, wire302]),
  (wire310, [wire062, wire158, wire206, wire270, wire279, wire302, wire310]),
  (wire291, [wire062, wire158, wire206, wire270, wire279, wire291, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject23_00 : fastRejected smallTarget 7 frame23.2 block23_00 = true := by
  decide +kernel

def block23_01 : List Frame := [
  (wire068, [wire062, wire068, wire158, wire206, wire279, wire302]),
  (wire068, [wire062, wire068, wire158, wire206, wire270, wire279, wire302]),
  (wire338, [wire062, wire158, wire206, wire279, wire302, wire338]),
  (wire338, [wire062, wire158, wire206, wire270, wire279, wire302, wire338]),
  (wire142, [wire062, wire142, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject23_01 : fastRejected smallTarget 7 frame23.2 block23_01 = true := by
  decide +kernel

def block23_02 : List Frame := [
  (wire142, [wire062, wire142, wire158, wire206, wire270, wire279, wire302]),
  (wire260, [wire062, wire158, wire206, wire260, wire279, wire302]),
  (wire260, [wire062, wire158, wire206, wire260, wire270, wire279, wire302]),
  (wire340, [wire062, wire158, wire206, wire270, wire279, wire302, wire340]),
  (wire334, [wire062, wire158, wire206, wire270, wire279, wire302, wire334])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject23_02 : fastRejected smallTarget 7 frame23.2 block23_02 = true := by
  decide +kernel

def block23_03 : List Frame := [
  (wire081, [wire062, wire081, wire158, wire206, wire279, wire302]),
  (wire081, [wire062, wire081, wire158, wire206, wire270, wire279, wire302]),
  (wire352, [wire062, wire158, wire206, wire279, wire302, wire352]),
  (wire352, [wire062, wire158, wire206, wire270, wire279, wire302, wire352]),
  (wire189, [wire062, wire158, wire189, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject23_03 : fastRejected smallTarget 7 frame23.2 block23_03 = true := by
  decide +kernel

def block23_04 : List Frame := [
  (wire189, [wire062, wire158, wire189, wire206, wire270, wire279, wire302]),
  (wire231, [wire062, wire158, wire206, wire231, wire279, wire302]),
  (wire231, [wire062, wire158, wire206, wire231, wire270, wire279, wire302]),
  (wire359, [wire062, wire158, wire206, wire270, wire279, wire302, wire359]),
  (wire358, [wire062, wire158, wire206, wire270, wire279, wire302, wire358])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject23_04 : fastRejected smallTarget 7 frame23.2 block23_04 = true := by
  decide +kernel

def block23_05 : List Frame := [
  (wire040, [wire040, wire062, wire158, wire206, wire279, wire302]),
  (wire040, [wire040, wire062, wire158, wire206, wire270, wire302]),
  (wire040, [wire040, wire062, wire158, wire206, wire270, wire279, wire302]),
  (wire250, [wire062, wire158, wire206, wire250, wire279, wire302]),
  (wire250, [wire062, wire158, wire206, wire250, wire270, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject23_05 : fastRejected smallTarget 7 frame23.2 block23_05 = true := by
  decide +kernel

def block23_06 : List Frame := [
  (wire316, [wire062, wire158, wire206, wire279, wire302, wire316]),
  (wire316, [wire062, wire158, wire206, wire270, wire279, wire302, wire316]),
  (wire076, [wire062, wire076, wire158, wire206, wire279, wire302]),
  (wire076, [wire062, wire076, wire158, wire206, wire270, wire279, wire302]),
  (wire095, [wire062, wire095, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject23_06 : fastRejected smallTarget 7 frame23.2 block23_06 = true := by
  decide +kernel

def block23_07 : List Frame := [
  (wire095, [wire062, wire095, wire158, wire206, wire270, wire279, wire302]),
  (wire321, [wire062, wire158, wire206, wire270, wire302, wire321]),
  (wire321, [wire062, wire158, wire206, wire270, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject23_07 : fastRejected smallTarget 7 frame23.2 block23_07 = true := by
  decide +kernel

def children23 : List Frame := ([block23_00, block23_01, block23_02, block23_03, block23_04, block23_05, block23_06, block23_07] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match23 :
    branchRows smallTarget 7 frame23.1 smallRaw frame23.2 = children23 := by decide +kernel

theorem rejected23 : fastRejected smallTarget 7 frame23.2 children23 = true := by
  simp only [children23, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject23_00, reject23_01, reject23_02, reject23_03, reject23_04, reject23_05, reject23_06, reject23_07] <;> rfl

theorem close23 (k : Nat) (hk : k ≤ 8) (hn : frame23.2.Nodup) :
    ¬Tagged smallTarget k frame23.2.toFinset frame23.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame23.1) (w := frame23.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match23] at hv
  exact closeTaggedLeaf smallRise rejected23 v hv l hle hnd

def frame24 : Frame := (wire038, [wire038, wire062, wire158, wire206, wire279, wire302])

def block24_00 : List Frame := [
  (wire027, [wire027, wire062, wire158, wire206, wire279, wire302]),
  (wire027, [wire027, wire038, wire158, wire206, wire279, wire302]),
  (wire027, [wire027, wire038, wire062, wire158, wire206, wire279, wire302]),
  (wire002, [wire002, wire062, wire158, wire206, wire279, wire302]),
  (wire002, [wire002, wire038, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject24_00 : fastRejected smallTarget 7 frame24.2 block24_00 = true := by
  decide +kernel

def block24_01 : List Frame := [
  (wire165, [wire062, wire158, wire165, wire206, wire279, wire302]),
  (wire165, [wire038, wire062, wire158, wire165, wire206, wire279, wire302]),
  (wire036, [wire036, wire062, wire158, wire206, wire279, wire302]),
  (wire036, [wire036, wire038, wire062, wire158, wire206, wire279, wire302]),
  (wire157, [wire062, wire157, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject24_01 : fastRejected smallTarget 7 frame24.2 block24_01 = true := by
  decide +kernel

def block24_02 : List Frame := [
  (wire157, [wire038, wire062, wire157, wire158, wire206, wire279, wire302]),
  (wire001, [wire001, wire062, wire158, wire206, wire279, wire302]),
  (wire001, [wire001, wire038, wire062, wire158, wire206, wire279, wire302]),
  (wire214, [wire062, wire158, wire206, wire214, wire279, wire302]),
  (wire214, [wire038, wire062, wire158, wire206, wire214, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject24_02 : fastRejected smallTarget 7 frame24.2 block24_02 = true := by
  decide +kernel

def block24_03 : List Frame := [
  (wire037, [wire037, wire062, wire158, wire206, wire279, wire302]),
  (wire037, [wire037, wire038, wire062, wire158, wire206, wire279, wire302]),
  (wire204, [wire062, wire158, wire204, wire206, wire279, wire302]),
  (wire204, [wire038, wire062, wire158, wire204, wire206, wire279, wire302]),
  (wire034, [wire034, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject24_03 : fastRejected smallTarget 7 frame24.2 block24_03 = true := by
  decide +kernel

def block24_04 : List Frame := [
  (wire034, [wire034, wire038, wire062, wire158, wire206, wire279, wire302]),
  (wire283, [wire062, wire158, wire206, wire283, wire302]),
  (wire283, [wire062, wire158, wire206, wire279, wire283, wire302]),
  (wire283, [wire038, wire062, wire158, wire206, wire283, wire302]),
  (wire283, [wire038, wire062, wire158, wire206, wire279, wire283, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject24_04 : fastRejected smallTarget 7 frame24.2 block24_04 = true := by
  decide +kernel

def block24_05 : List Frame := [
  (wire008, [wire008, wire062, wire158, wire206, wire279, wire302]),
  (wire008, [wire008, wire038, wire062, wire158, wire206, wire279, wire302]),
  (wire273, [wire062, wire158, wire206, wire273, wire302]),
  (wire273, [wire062, wire158, wire206, wire273, wire279, wire302]),
  (wire273, [wire038, wire062, wire158, wire206, wire273, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject24_05 : fastRejected smallTarget 7 frame24.2 block24_05 = true := by
  decide +kernel

def block24_06 : List Frame := [
  (wire273, [wire038, wire062, wire158, wire206, wire273, wire279, wire302]),
  (wire291, [wire062, wire158, wire206, wire279, wire291, wire302]),
  (wire291, [wire038, wire062, wire158, wire206, wire279, wire291]),
  (wire291, [wire038, wire062, wire158, wire206, wire279, wire291, wire302]),
  (wire167, [wire038, wire062, wire158, wire167, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject24_06 : fastRejected smallTarget 7 frame24.2 block24_06 = true := by
  decide +kernel

def block24_07 : List Frame := [
  (wire051, [wire038, wire051, wire062, wire158, wire206, wire279, wire302]),
  (wire151, [wire038, wire062, wire151, wire158, wire206, wire279, wire302]),
  (wire217, [wire038, wire062, wire158, wire206, wire217, wire279, wire302]),
  (wire045, [wire038, wire045, wire062, wire158, wire206, wire279, wire302]),
  (wire198, [wire038, wire062, wire158, wire198, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject24_07 : fastRejected smallTarget 7 frame24.2 block24_07 = true := by
  decide +kernel

def block24_08 : List Frame := [
  (wire040, [wire038, wire040, wire062, wire158, wire206, wire279, wire302]),
  (wire288, [wire038, wire062, wire158, wire206, wire279, wire288, wire302]),
  (wire270, [wire038, wire062, wire158, wire206, wire270, wire279, wire302]),
  (wire310, [wire038, wire158, wire206, wire279, wire310]),
  (wire310, [wire038, wire158, wire206, wire279, wire302, wire310])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject24_08 : fastRejected smallTarget 7 frame24.2 block24_08 = true := by
  decide +kernel

def block24_09 : List Frame := [
  (wire310, [wire038, wire062, wire158, wire206, wire279, wire310]),
  (wire310, [wire038, wire062, wire158, wire206, wire279, wire302, wire310]),
  (wire112, [wire038, wire062, wire112, wire158, wire206, wire279, wire302]),
  (wire227, [wire038, wire062, wire158, wire206, wire227, wire279, wire302]),
  (wire126, [wire038, wire062, wire126, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject24_09 : fastRejected smallTarget 7 frame24.2 block24_09 = true := by
  decide +kernel

def block24_10 : List Frame := [
  (wire174, [wire038, wire062, wire158, wire174, wire206, wire279, wire302]),
  (wire069, [wire038, wire062, wire069, wire158, wire206, wire279, wire302]),
  (wire340, [wire038, wire062, wire158, wire206, wire279, wire302, wire340]),
  (wire140, [wire038, wire062, wire140, wire158, wire206, wire279, wire302]),
  (wire261, [wire038, wire062, wire158, wire206, wire261, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject24_10 : fastRejected smallTarget 7 frame24.2 block24_10 = true := by
  decide +kernel

def block24_11 : List Frame := [
  (wire103, [wire038, wire062, wire103, wire158, wire206, wire279, wire302]),
  (wire334, [wire038, wire062, wire158, wire206, wire279, wire334]),
  (wire334, [wire038, wire062, wire158, wire206, wire279, wire302, wire334]),
  (wire131, [wire038, wire062, wire131, wire158, wire206, wire279, wire302]),
  (wire234, [wire038, wire062, wire158, wire206, wire234, wire279])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject24_11 : fastRejected smallTarget 7 frame24.2 block24_11 = true := by
  decide +kernel

def block24_12 : List Frame := [
  (wire234, [wire038, wire062, wire158, wire206, wire234, wire279, wire302]),
  (wire082, [wire038, wire062, wire082, wire158, wire206, wire279, wire302]),
  (wire359, [wire038, wire062, wire158, wire206, wire279, wire302, wire359]),
  (wire188, [wire038, wire062, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire038, wire062, wire158, wire206, wire243, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject24_12 : fastRejected smallTarget 7 frame24.2 block24_12 = true := by
  decide +kernel

def block24_13 : List Frame := [
  (wire099, [wire038, wire062, wire099, wire158, wire206, wire279]),
  (wire099, [wire038, wire062, wire099, wire158, wire206, wire279, wire302]),
  (wire358, [wire038, wire062, wire158, wire206, wire279, wire302, wire358]),
  (wire179, [wire038, wire062, wire158, wire179, wire206, wire279]),
  (wire179, [wire038, wire062, wire158, wire179, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject24_13 : fastRejected smallTarget 7 frame24.2 block24_13 = true := by
  decide +kernel

def block24_14 : List Frame := [
  (wire240, [wire038, wire062, wire158, wire206, wire240, wire279, wire302]),
  (wire251, [wire038, wire062, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire038, wire062, wire158, wire206, wire279, wire302, wire321]),
  (wire077, [wire038, wire062, wire077, wire158, wire206, wire279, wire302]),
  (wire093, [wire038, wire062, wire093, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject24_14 : fastRejected smallTarget 7 frame24.2 block24_14 = true := by
  decide +kernel

def children24 : List Frame := ([block24_00, block24_01, block24_02, block24_03, block24_04, block24_05, block24_06, block24_07, block24_08, block24_09, block24_10, block24_11, block24_12, block24_13, block24_14] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match24 :
    branchRows smallTarget 7 frame24.1 smallRaw frame24.2 = children24 := by decide +kernel

theorem rejected24 : fastRejected smallTarget 7 frame24.2 children24 = true := by
  simp only [children24, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject24_00, reject24_01, reject24_02, reject24_03, reject24_04, reject24_05, reject24_06, reject24_07, reject24_08, reject24_09, reject24_10, reject24_11, reject24_12, reject24_13, reject24_14] <;> rfl

theorem close24 (k : Nat) (hk : k ≤ 8) (hn : frame24.2.Nodup) :
    ¬Tagged smallTarget k frame24.2.toFinset frame24.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame24.1) (w := frame24.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match24] at hv
  exact closeTaggedLeaf smallRise rejected24 v hv l hle hnd

def frame25 : Frame := (wire310, [wire062, wire158, wire206, wire279, wire302, wire310])

def block25_00 : List Frame := [
  (wire291, [wire158, wire206, wire279, wire291, wire302, wire310]),
  (wire291, [wire062, wire158, wire206, wire279, wire291, wire302]),
  (wire291, [wire062, wire158, wire206, wire279, wire291, wire302, wire310]),
  (wire340, [wire062, wire158, wire206, wire279, wire302, wire310, wire340]),
  (wire334, [wire062, wire158, wire206, wire279, wire302, wire310, wire334])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject25_00 : fastRejected smallTarget 7 frame25.2 block25_00 = true := by
  decide +kernel

def block25_01 : List Frame := [
  (wire106, [wire062, wire106, wire158, wire206, wire279, wire302]),
  (wire106, [wire062, wire106, wire158, wire206, wire279, wire302, wire310]),
  (wire336, [wire062, wire158, wire206, wire279, wire302, wire336]),
  (wire336, [wire062, wire158, wire206, wire279, wire302, wire310, wire336]),
  (wire130, [wire062, wire130, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject25_01 : fastRejected smallTarget 7 frame25.2 block25_01 = true := by
  decide +kernel

def block25_02 : List Frame := [
  (wire130, [wire062, wire130, wire158, wire206, wire279, wire302, wire310]),
  (wire237, [wire062, wire158, wire206, wire237, wire279, wire302]),
  (wire237, [wire062, wire158, wire206, wire237, wire279, wire302, wire310]),
  (wire359, [wire062, wire158, wire206, wire279, wire302, wire310, wire359]),
  (wire358, [wire062, wire158, wire206, wire279, wire302, wire310, wire358])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject25_02 : fastRejected smallTarget 7 frame25.2 block25_02 = true := by
  decide +kernel

def block25_03 : List Frame := [
  (wire101, [wire062, wire101, wire158, wire206, wire279, wire302]),
  (wire101, [wire062, wire101, wire158, wire206, wire279, wire302, wire310]),
  (wire361, [wire062, wire158, wire206, wire279, wire302, wire361]),
  (wire361, [wire062, wire158, wire206, wire279, wire302, wire310, wire361]),
  (wire178, [wire062, wire158, wire178, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject25_03 : fastRejected smallTarget 7 frame25.2 block25_03 = true := by
  decide +kernel

def block25_04 : List Frame := [
  (wire178, [wire062, wire158, wire178, wire206, wire279, wire302, wire310]),
  (wire246, [wire062, wire158, wire206, wire246, wire279, wire302]),
  (wire246, [wire062, wire158, wire206, wire246, wire279, wire302, wire310]),
  (wire321, [wire062, wire158, wire206, wire279, wire302, wire310, wire321]),
  (wire255, [wire062, wire158, wire206, wire255, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject25_04 : fastRejected smallTarget 7 frame25.2 block25_04 = true := by
  decide +kernel

def block25_05 : List Frame := [
  (wire255, [wire062, wire158, wire206, wire255, wire279, wire302, wire310]),
  (wire322, [wire062, wire158, wire206, wire279, wire302, wire322]),
  (wire322, [wire062, wire158, wire206, wire279, wire302, wire310, wire322]),
  (wire076, [wire062, wire076, wire158, wire206, wire279, wire302]),
  (wire076, [wire062, wire076, wire158, wire206, wire279, wire302, wire310])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject25_05 : fastRejected smallTarget 7 frame25.2 block25_05 = true := by
  decide +kernel

def block25_06 : List Frame := [
  (wire094, [wire062, wire094, wire158, wire206, wire279, wire302]),
  (wire094, [wire062, wire094, wire158, wire206, wire279, wire302, wire310]),
  (wire027, [wire027, wire062, wire158, wire206, wire279, wire310]),
  (wire027, [wire027, wire062, wire158, wire206, wire279, wire302]),
  (wire027, [wire027, wire062, wire158, wire206, wire279, wire302, wire310])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject25_06 : fastRejected smallTarget 7 frame25.2 block25_06 = true := by
  decide +kernel

def children25 : List Frame := ([block25_00, block25_01, block25_02, block25_03, block25_04, block25_05, block25_06] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match25 :
    branchRows smallTarget 7 frame25.1 smallRaw frame25.2 = children25 := by decide +kernel

theorem rejected25 : fastRejected smallTarget 7 frame25.2 children25 = true := by
  simp only [children25, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject25_00, reject25_01, reject25_02, reject25_03, reject25_04, reject25_05, reject25_06] <;> rfl

theorem close25 (k : Nat) (hk : k ≤ 8) (hn : frame25.2.Nodup) :
    ¬Tagged smallTarget k frame25.2.toFinset frame25.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame25.1) (w := frame25.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match25] at hv
  exact closeTaggedLeaf smallRise rejected25 v hv l hle hnd

def frame26 : Frame := (wire027, [wire027, wire062, wire158, wire206, wire279, wire302])

def block26_00 : List Frame := [
  (wire038, [wire038, wire062, wire158, wire206, wire279, wire302]),
  (wire038, [wire027, wire038, wire158, wire206, wire279, wire302]),
  (wire038, [wire027, wire038, wire062, wire158, wire206, wire279, wire302]),
  (wire012, [wire012, wire062, wire158, wire206, wire279, wire302]),
  (wire012, [wire012, wire027, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject26_00 : fastRejected smallTarget 7 frame26.2 block26_00 = true := by
  decide +kernel

def block26_01 : List Frame := [
  (wire162, [wire062, wire162, wire206, wire279, wire302]),
  (wire162, [wire062, wire158, wire162, wire206, wire279, wire302]),
  (wire162, [wire027, wire062, wire162, wire206, wire279, wire302]),
  (wire162, [wire027, wire062, wire158, wire162, wire206, wire279, wire302]),
  (wire022, [wire022, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject26_01 : fastRejected smallTarget 7 frame26.2 block26_01 = true := by
  decide +kernel

def block26_02 : List Frame := [
  (wire022, [wire022, wire027, wire062, wire158, wire206, wire279, wire302]),
  (wire152, [wire062, wire152, wire206, wire279, wire302]),
  (wire152, [wire062, wire152, wire158, wire206, wire279, wire302]),
  (wire152, [wire027, wire062, wire152, wire206, wire279, wire302]),
  (wire152, [wire027, wire062, wire152, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject26_02 : fastRejected smallTarget 7 frame26.2 block26_02 = true := by
  decide +kernel

def block26_03 : List Frame := [
  (wire018, [wire018, wire062, wire158, wire206, wire279, wire302]),
  (wire018, [wire018, wire027, wire062, wire158, wire206, wire279, wire302]),
  (wire211, [wire062, wire158, wire206, wire211, wire279, wire302]),
  (wire211, [wire027, wire062, wire158, wire206, wire211, wire279, wire302]),
  (wire016, [wire016, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject26_03 : fastRejected smallTarget 7 frame26.2 block26_03 = true := by
  decide +kernel

def block26_04 : List Frame := [
  (wire016, [wire016, wire027, wire062, wire158, wire206, wire279, wire302]),
  (wire200, [wire062, wire158, wire200, wire206, wire279, wire302]),
  (wire200, [wire027, wire062, wire158, wire200, wire206, wire279, wire302]),
  (wire010, [wire010, wire062, wire158, wire206, wire279, wire302]),
  (wire010, [wire010, wire027, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject26_04 : fastRejected smallTarget 7 frame26.2 block26_04 = true := by
  decide +kernel

def block26_05 : List Frame := [
  (wire286, [wire062, wire158, wire206, wire279, wire286, wire302]),
  (wire286, [wire027, wire062, wire158, wire206, wire279, wire286, wire302]),
  (wire023, [wire023, wire062, wire158, wire206, wire279, wire302]),
  (wire023, [wire023, wire027, wire062, wire158, wire206, wire279, wire302]),
  (wire276, [wire062, wire158, wire206, wire276, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject26_05 : fastRejected smallTarget 7 frame26.2 block26_05 = true := by
  decide +kernel

def block26_06 : List Frame := [
  (wire276, [wire027, wire062, wire158, wire206, wire276, wire279, wire302]),
  (wire310, [wire062, wire158, wire206, wire279, wire302, wire310]),
  (wire310, [wire027, wire062, wire158, wire206, wire279, wire310]),
  (wire310, [wire027, wire062, wire158, wire206, wire279, wire302, wire310]),
  (wire167, [wire027, wire062, wire158, wire167, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject26_06 : fastRejected smallTarget 7 frame26.2 block26_06 = true := by
  decide +kernel

def block26_07 : List Frame := [
  (wire051, [wire027, wire051, wire062, wire158, wire206, wire279, wire302]),
  (wire151, [wire027, wire062, wire151, wire158, wire206, wire279, wire302]),
  (wire217, [wire027, wire062, wire158, wire206, wire217, wire279, wire302]),
  (wire045, [wire027, wire045, wire062, wire158, wire206, wire279, wire302]),
  (wire198, [wire027, wire062, wire158, wire198, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject26_07 : fastRejected smallTarget 7 frame26.2 block26_07 = true := by
  decide +kernel

def block26_08 : List Frame := [
  (wire040, [wire027, wire040, wire062, wire158, wire206, wire279, wire302]),
  (wire288, [wire027, wire062, wire158, wire206, wire279, wire288, wire302]),
  (wire270, [wire027, wire062, wire158, wire206, wire270, wire279, wire302]),
  (wire291, [wire027, wire158, wire206, wire279, wire291, wire302]),
  (wire291, [wire027, wire062, wire158, wire206, wire279, wire291])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject26_08 : fastRejected smallTarget 7 frame26.2 block26_08 = true := by
  decide +kernel

def block26_09 : List Frame := [
  (wire291, [wire027, wire062, wire158, wire206, wire279, wire291, wire302]),
  (wire112, [wire027, wire062, wire112, wire158, wire206, wire279, wire302]),
  (wire227, [wire027, wire062, wire158, wire206, wire227, wire279, wire302]),
  (wire126, [wire027, wire062, wire126, wire158, wire206, wire279, wire302]),
  (wire174, [wire027, wire062, wire158, wire174, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject26_09 : fastRejected smallTarget 7 frame26.2 block26_09 = true := by
  decide +kernel

def block26_10 : List Frame := [
  (wire069, [wire027, wire062, wire069, wire158, wire206, wire279, wire302]),
  (wire340, [wire027, wire062, wire158, wire206, wire279, wire302, wire340]),
  (wire140, [wire027, wire062, wire140, wire158, wire206, wire279, wire302]),
  (wire261, [wire027, wire062, wire158, wire206, wire261, wire279, wire302]),
  (wire103, [wire027, wire062, wire103, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject26_10 : fastRejected smallTarget 7 frame26.2 block26_10 = true := by
  decide +kernel

def block26_11 : List Frame := [
  (wire334, [wire027, wire062, wire158, wire206, wire279, wire334]),
  (wire334, [wire027, wire062, wire158, wire206, wire279, wire302, wire334]),
  (wire131, [wire027, wire062, wire131, wire158, wire206, wire279, wire302]),
  (wire234, [wire027, wire062, wire158, wire206, wire234, wire279]),
  (wire234, [wire027, wire062, wire158, wire206, wire234, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject26_11 : fastRejected smallTarget 7 frame26.2 block26_11 = true := by
  decide +kernel

def block26_12 : List Frame := [
  (wire082, [wire027, wire062, wire082, wire158, wire206, wire279, wire302]),
  (wire359, [wire027, wire062, wire158, wire206, wire279, wire302, wire359]),
  (wire188, [wire027, wire062, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire027, wire062, wire158, wire206, wire243, wire279, wire302]),
  (wire099, [wire027, wire062, wire099, wire158, wire206, wire279])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject26_12 : fastRejected smallTarget 7 frame26.2 block26_12 = true := by
  decide +kernel

def block26_13 : List Frame := [
  (wire099, [wire027, wire062, wire099, wire158, wire206, wire279, wire302]),
  (wire358, [wire027, wire062, wire158, wire206, wire279, wire302, wire358]),
  (wire179, [wire027, wire062, wire158, wire179, wire206, wire279]),
  (wire179, [wire027, wire062, wire158, wire179, wire206, wire279, wire302]),
  (wire240, [wire027, wire062, wire158, wire206, wire240, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject26_13 : fastRejected smallTarget 7 frame26.2 block26_13 = true := by
  decide +kernel

def block26_14 : List Frame := [
  (wire251, [wire027, wire062, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire027, wire062, wire158, wire206, wire279, wire302, wire321]),
  (wire077, [wire027, wire062, wire077, wire158, wire206, wire279, wire302]),
  (wire093, [wire027, wire062, wire093, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject26_14 : fastRejected smallTarget 7 frame26.2 block26_14 = true := by
  decide +kernel

def children26 : List Frame := ([block26_00, block26_01, block26_02, block26_03, block26_04, block26_05, block26_06, block26_07, block26_08, block26_09, block26_10, block26_11, block26_12, block26_13, block26_14] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match26 :
    branchRows smallTarget 7 frame26.1 smallRaw frame26.2 = children26 := by decide +kernel

theorem rejected26 : fastRejected smallTarget 7 frame26.2 children26 = true := by
  simp only [children26, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject26_00, reject26_01, reject26_02, reject26_03, reject26_04, reject26_05, reject26_06, reject26_07, reject26_08, reject26_09, reject26_10, reject26_11, reject26_12, reject26_13, reject26_14] <;> rfl

theorem close26 (k : Nat) (hk : k ≤ 8) (hn : frame26.2.Nodup) :
    ¬Tagged smallTarget k frame26.2.toFinset frame26.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame26.1) (w := frame26.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match26] at hv
  exact closeTaggedLeaf smallRise rejected26 v hv l hle hnd

def frame27 : Frame := (wire291, [wire062, wire158, wire206, wire279, wire291, wire302])

def block27_00 : List Frame := [
  (wire310, [wire158, wire206, wire279, wire291, wire302, wire310]),
  (wire310, [wire062, wire158, wire206, wire279, wire302, wire310]),
  (wire310, [wire062, wire158, wire206, wire279, wire291, wire302, wire310]),
  (wire340, [wire062, wire158, wire206, wire279, wire291, wire302, wire340]),
  (wire102, [wire062, wire102, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject27_00 : fastRejected smallTarget 7 frame27.2 block27_00 = true := by
  decide +kernel

def block27_01 : List Frame := [
  (wire102, [wire062, wire102, wire158, wire206, wire279, wire291, wire302]),
  (wire330, [wire062, wire158, wire206, wire279, wire302, wire330]),
  (wire330, [wire062, wire158, wire206, wire279, wire291, wire302, wire330]),
  (wire132, [wire062, wire132, wire158, wire206, wire279, wire302]),
  (wire132, [wire062, wire132, wire158, wire206, wire279, wire291, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject27_01 : fastRejected smallTarget 7 frame27.2 block27_01 = true := by
  decide +kernel

def block27_02 : List Frame := [
  (wire229, [wire062, wire158, wire206, wire229, wire279, wire302]),
  (wire229, [wire062, wire158, wire206, wire229, wire279, wire291, wire302]),
  (wire334, [wire062, wire158, wire206, wire279, wire291, wire302, wire334]),
  (wire359, [wire062, wire158, wire206, wire279, wire291, wire302, wire359]),
  (wire098, [wire062, wire098, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject27_02 : fastRejected smallTarget 7 frame27.2 block27_02 = true := by
  decide +kernel

def block27_03 : List Frame := [
  (wire098, [wire062, wire098, wire158, wire206, wire279, wire291, wire302]),
  (wire351, [wire062, wire158, wire206, wire279, wire302, wire351]),
  (wire351, [wire062, wire158, wire206, wire279, wire291, wire302, wire351]),
  (wire180, [wire062, wire158, wire180, wire206, wire279, wire302]),
  (wire180, [wire062, wire158, wire180, wire206, wire279, wire291, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject27_03 : fastRejected smallTarget 7 frame27.2 block27_03 = true := by
  decide +kernel

def block27_04 : List Frame := [
  (wire230, [wire062, wire158, wire206, wire230, wire279, wire302]),
  (wire230, [wire062, wire158, wire206, wire230, wire279, wire291, wire302]),
  (wire358, [wire062, wire158, wire206, wire279, wire291, wire302, wire358]),
  (wire250, [wire062, wire158, wire206, wire250, wire279, wire302]),
  (wire250, [wire062, wire158, wire206, wire250, wire279, wire291, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject27_04 : fastRejected smallTarget 7 frame27.2 block27_04 = true := by
  decide +kernel

def block27_05 : List Frame := [
  (wire317, [wire062, wire158, wire206, wire279, wire302, wire317]),
  (wire317, [wire062, wire158, wire206, wire279, wire291, wire302, wire317]),
  (wire079, [wire062, wire079, wire158, wire206, wire279, wire302]),
  (wire079, [wire062, wire079, wire158, wire206, wire279, wire291, wire302]),
  (wire089, [wire062, wire089, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject27_05 : fastRejected smallTarget 7 frame27.2 block27_05 = true := by
  decide +kernel

def block27_06 : List Frame := [
  (wire089, [wire062, wire089, wire158, wire206, wire279, wire291, wire302]),
  (wire321, [wire062, wire158, wire206, wire279, wire291, wire302, wire321]),
  (wire038, [wire038, wire062, wire158, wire206, wire279, wire302]),
  (wire038, [wire038, wire062, wire158, wire206, wire279, wire291]),
  (wire038, [wire038, wire062, wire158, wire206, wire279, wire291, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject27_06 : fastRejected smallTarget 7 frame27.2 block27_06 = true := by
  decide +kernel

def children27 : List Frame := ([block27_00, block27_01, block27_02, block27_03, block27_04, block27_05, block27_06] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match27 :
    branchRows smallTarget 7 frame27.1 smallRaw frame27.2 = children27 := by decide +kernel

theorem rejected27 : fastRejected smallTarget 7 frame27.2 children27 = true := by
  simp only [children27, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject27_00, reject27_01, reject27_02, reject27_03, reject27_04, reject27_05, reject27_06] <;> rfl

theorem close27 (k : Nat) (hk : k ≤ 8) (hn : frame27.2.Nodup) :
    ¬Tagged smallTarget k frame27.2.toFinset frame27.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame27.1) (w := frame27.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match27] at hv
  exact closeTaggedLeaf smallRise rejected27 v hv l hle hnd

def frame28 : Frame := (wire020, [wire020, wire062, wire158, wire206, wire279, wire302])

def block28_00 : List Frame := [
  (wire045, [wire045, wire062, wire158, wire206, wire279, wire302]),
  (wire045, [wire020, wire045, wire158, wire206, wire279, wire302]),
  (wire045, [wire020, wire045, wire062, wire158, wire206, wire279, wire302]),
  (wire004, [wire004, wire062, wire158, wire206, wire279, wire302]),
  (wire004, [wire004, wire020, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject28_00 : fastRejected smallTarget 7 frame28.2 block28_00 = true := by
  decide +kernel

def block28_01 : List Frame := [
  (wire161, [wire062, wire161, wire206, wire279, wire302]),
  (wire161, [wire062, wire158, wire161, wire206, wire279, wire302]),
  (wire161, [wire020, wire062, wire161, wire206, wire279, wire302]),
  (wire161, [wire020, wire062, wire158, wire161, wire206, wire279, wire302]),
  (wire017, [wire017, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject28_01 : fastRejected smallTarget 7 frame28.2 block28_01 = true := by
  decide +kernel

def block28_02 : List Frame := [
  (wire017, [wire017, wire020, wire062, wire158, wire206, wire279, wire302]),
  (wire156, [wire062, wire156, wire206, wire279, wire302]),
  (wire156, [wire062, wire156, wire158, wire206, wire279, wire302]),
  (wire156, [wire020, wire062, wire156, wire206, wire279, wire302]),
  (wire156, [wire020, wire062, wire156, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject28_02 : fastRejected smallTarget 7 frame28.2 block28_02 = true := by
  decide +kernel

def block28_03 : List Frame := [
  (wire198, [wire062, wire158, wire198, wire206, wire279, wire302]),
  (wire198, [wire020, wire062, wire158, wire198, wire279, wire302]),
  (wire198, [wire020, wire062, wire158, wire198, wire206, wire279, wire302]),
  (wire000, [wire000, wire062, wire158, wire206, wire279, wire302]),
  (wire000, [wire000, wire020, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject28_03 : fastRejected smallTarget 7 frame28.2 block28_03 = true := by
  decide +kernel

def block28_04 : List Frame := [
  (wire285, [wire062, wire158, wire206, wire279, wire285, wire302]),
  (wire285, [wire020, wire062, wire158, wire206, wire279, wire285, wire302]),
  (wire019, [wire019, wire062, wire158, wire206, wire279, wire302]),
  (wire019, [wire019, wire020, wire062, wire158, wire206, wire279, wire302]),
  (wire278, [wire062, wire158, wire206, wire278, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject28_04 : fastRejected smallTarget 7 frame28.2 block28_04 = true := by
  decide +kernel

def block28_05 : List Frame := [
  (wire278, [wire020, wire062, wire158, wire206, wire278, wire279, wire302]),
  (wire001, [wire001, wire062, wire158, wire206, wire279, wire302]),
  (wire001, [wire001, wire020, wire062, wire158, wire206, wire279, wire302]),
  (wire307, [wire062, wire158, wire206, wire279, wire302, wire307]),
  (wire307, [wire020, wire062, wire158, wire206, wire279, wire302, wire307])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject28_05 : fastRejected smallTarget 7 frame28.2 block28_05 = true := by
  decide +kernel

def block28_06 : List Frame := [
  (wire018, [wire018, wire062, wire158, wire206, wire279, wire302]),
  (wire018, [wire018, wire020, wire062, wire158, wire206, wire279, wire302]),
  (wire301, [wire062, wire158, wire206, wire279, wire301, wire302]),
  (wire301, [wire020, wire062, wire158, wire206, wire279, wire301, wire302]),
  (wire167, [wire020, wire062, wire158, wire167, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject28_06 : fastRejected smallTarget 7 frame28.2 block28_06 = true := by
  decide +kernel

def block28_07 : List Frame := [
  (wire051, [wire020, wire051, wire062, wire158, wire206, wire279, wire302]),
  (wire151, [wire020, wire062, wire151, wire158, wire206, wire279, wire302]),
  (wire217, [wire020, wire158, wire217, wire279, wire302]),
  (wire217, [wire020, wire158, wire206, wire217, wire279, wire302]),
  (wire217, [wire020, wire062, wire158, wire217, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject28_07 : fastRejected smallTarget 7 frame28.2 block28_07 = true := by
  decide +kernel

def block28_08 : List Frame := [
  (wire217, [wire020, wire062, wire158, wire206, wire217, wire279, wire302]),
  (wire040, [wire020, wire040, wire062, wire158, wire206, wire279, wire302]),
  (wire288, [wire020, wire062, wire158, wire206, wire279, wire288, wire302]),
  (wire025, [wire020, wire025, wire062, wire158, wire206, wire279, wire302]),
  (wire270, [wire020, wire062, wire158, wire206, wire270, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject28_08 : fastRejected smallTarget 7 frame28.2 block28_08 = true := by
  decide +kernel

def block28_09 : List Frame := [
  (wire038, [wire020, wire038, wire062, wire158, wire206, wire279, wire302]),
  (wire310, [wire020, wire062, wire158, wire206, wire279, wire302, wire310]),
  (wire027, [wire020, wire027, wire062, wire158, wire206, wire279, wire302]),
  (wire291, [wire020, wire062, wire158, wire206, wire279, wire291, wire302]),
  (wire112, [wire020, wire062, wire112, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject28_09 : fastRejected smallTarget 7 frame28.2 block28_09 = true := by
  decide +kernel

def block28_10 : List Frame := [
  (wire227, [wire020, wire062, wire158, wire227, wire279, wire302]),
  (wire227, [wire020, wire062, wire158, wire206, wire227, wire279, wire302]),
  (wire126, [wire020, wire062, wire126, wire158, wire206, wire279, wire302]),
  (wire174, [wire020, wire062, wire158, wire174, wire279, wire302]),
  (wire174, [wire020, wire062, wire158, wire174, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject28_10 : fastRejected smallTarget 7 frame28.2 block28_10 = true := by
  decide +kernel

def block28_11 : List Frame := [
  (wire069, [wire020, wire062, wire069, wire158, wire206, wire279, wire302]),
  (wire340, [wire020, wire062, wire158, wire206, wire279, wire302, wire340]),
  (wire140, [wire020, wire062, wire140, wire158, wire206, wire279, wire302]),
  (wire261, [wire020, wire062, wire158, wire206, wire261, wire279, wire302]),
  (wire103, [wire020, wire062, wire103, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject28_11 : fastRejected smallTarget 7 frame28.2 block28_11 = true := by
  decide +kernel

def block28_12 : List Frame := [
  (wire334, [wire020, wire062, wire158, wire206, wire279, wire302, wire334]),
  (wire131, [wire020, wire062, wire131, wire158, wire206, wire279, wire302]),
  (wire234, [wire020, wire062, wire158, wire206, wire234, wire279, wire302]),
  (wire082, [wire020, wire062, wire082, wire158, wire206, wire279, wire302]),
  (wire359, [wire020, wire062, wire158, wire206, wire279, wire302, wire359])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject28_12 : fastRejected smallTarget 7 frame28.2 block28_12 = true := by
  decide +kernel

def block28_13 : List Frame := [
  (wire188, [wire020, wire062, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire020, wire062, wire158, wire206, wire243, wire279, wire302]),
  (wire099, [wire020, wire062, wire099, wire158, wire206, wire279, wire302]),
  (wire358, [wire020, wire062, wire158, wire206, wire279, wire302, wire358]),
  (wire179, [wire020, wire062, wire158, wire179, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject28_13 : fastRejected smallTarget 7 frame28.2 block28_13 = true := by
  decide +kernel

def block28_14 : List Frame := [
  (wire240, [wire020, wire062, wire158, wire206, wire240, wire279, wire302]),
  (wire251, [wire020, wire062, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire020, wire062, wire158, wire206, wire279, wire302, wire321]),
  (wire077, [wire020, wire062, wire077, wire158, wire206, wire279, wire302]),
  (wire093, [wire020, wire062, wire093, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject28_14 : fastRejected smallTarget 7 frame28.2 block28_14 = true := by
  decide +kernel

def children28 : List Frame := ([block28_00, block28_01, block28_02, block28_03, block28_04, block28_05, block28_06, block28_07, block28_08, block28_09, block28_10, block28_11, block28_12, block28_13, block28_14] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match28 :
    branchRows smallTarget 7 frame28.1 smallRaw frame28.2 = children28 := by decide +kernel

theorem rejected28 : fastRejected smallTarget 7 frame28.2 children28 = true := by
  simp only [children28, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject28_00, reject28_01, reject28_02, reject28_03, reject28_04, reject28_05, reject28_06, reject28_07, reject28_08, reject28_09, reject28_10, reject28_11, reject28_12, reject28_13, reject28_14] <;> rfl

theorem close28 (k : Nat) (hk : k ≤ 8) (hn : frame28.2.Nodup) :
    ¬Tagged smallTarget k frame28.2.toFinset frame28.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame28.1) (w := frame28.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match28] at hv
  exact closeTaggedLeaf smallRise rejected28 v hv l hle hnd

def frame29 : Frame := (wire217, [wire062, wire158, wire206, wire217, wire279, wire302])

def block29_00 : List Frame := [
  (wire198, [wire158, wire198, wire206, wire217, wire279, wire302]),
  (wire198, [wire062, wire158, wire198, wire206, wire279, wire302]),
  (wire198, [wire062, wire158, wire198, wire206, wire217, wire279, wire302]),
  (wire288, [wire062, wire158, wire206, wire217, wire279, wire288, wire302]),
  (wire270, [wire062, wire158, wire206, wire217, wire270, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject29_00 : fastRejected smallTarget 7 frame29.2 block29_00 = true := by
  decide +kernel

def block29_01 : List Frame := [
  (wire310, [wire062, wire158, wire206, wire217, wire279, wire302, wire310]),
  (wire291, [wire062, wire158, wire206, wire217, wire279, wire291, wire302]),
  (wire227, [wire062, wire158, wire206, wire217, wire227, wire279, wire302]),
  (wire114, [wire062, wire114, wire158, wire206, wire279, wire302]),
  (wire114, [wire062, wire114, wire158, wire206, wire217, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject29_01 : fastRejected smallTarget 7 frame29.2 block29_01 = true := by
  decide +kernel

def block29_02 : List Frame := [
  (wire228, [wire062, wire158, wire206, wire228, wire279, wire302]),
  (wire228, [wire062, wire158, wire206, wire217, wire228, wire279, wire302]),
  (wire125, [wire062, wire125, wire158, wire206, wire279, wire302]),
  (wire125, [wire062, wire125, wire158, wire206, wire217, wire279, wire302]),
  (wire176, [wire062, wire158, wire176, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject29_02 : fastRejected smallTarget 7 frame29.2 block29_02 = true := by
  decide +kernel

def block29_03 : List Frame := [
  (wire176, [wire062, wire158, wire176, wire206, wire217, wire279, wire302]),
  (wire340, [wire062, wire158, wire206, wire217, wire279, wire302, wire340]),
  (wire261, [wire062, wire158, wire206, wire217, wire261, wire279, wire302]),
  (wire334, [wire062, wire158, wire206, wire217, wire279, wire302, wire334]),
  (wire234, [wire062, wire158, wire206, wire217, wire234, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject29_03 : fastRejected smallTarget 7 frame29.2 block29_03 = true := by
  decide +kernel

def block29_04 : List Frame := [
  (wire045, [wire045, wire062, wire158, wire217, wire279, wire302]),
  (wire045, [wire045, wire062, wire158, wire206, wire279, wire302]),
  (wire045, [wire045, wire062, wire158, wire206, wire217, wire279, wire302]),
  (wire359, [wire062, wire158, wire206, wire217, wire279, wire302, wire359]),
  (wire243, [wire062, wire158, wire206, wire217, wire243, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject29_04 : fastRejected smallTarget 7 frame29.2 block29_04 = true := by
  decide +kernel

def block29_05 : List Frame := [
  (wire358, [wire062, wire158, wire206, wire217, wire279, wire302, wire358]),
  (wire240, [wire062, wire158, wire206, wire217, wire240, wire279, wire302]),
  (wire087, [wire062, wire087, wire158, wire206, wire279, wire302]),
  (wire087, [wire062, wire087, wire158, wire206, wire217, wire279, wire302]),
  (wire362, [wire062, wire158, wire206, wire279, wire302, wire362])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject29_05 : fastRejected smallTarget 7 frame29.2 block29_05 = true := by
  decide +kernel

def block29_06 : List Frame := [
  (wire362, [wire062, wire158, wire206, wire217, wire279, wire302, wire362]),
  (wire191, [wire062, wire158, wire191, wire206, wire279, wire302]),
  (wire191, [wire062, wire158, wire191, wire206, wire217, wire279, wire302]),
  (wire231, [wire062, wire158, wire206, wire231, wire279, wire302]),
  (wire231, [wire062, wire158, wire206, wire217, wire231, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject29_06 : fastRejected smallTarget 7 frame29.2 block29_06 = true := by
  decide +kernel

def block29_07 : List Frame := [
  (wire107, [wire062, wire107, wire158, wire206, wire279]),
  (wire107, [wire062, wire107, wire158, wire206, wire279, wire302]),
  (wire107, [wire062, wire107, wire158, wire206, wire217, wire279]),
  (wire107, [wire062, wire107, wire158, wire206, wire217, wire279, wire302]),
  (wire361, [wire062, wire158, wire206, wire279, wire302, wire361])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject29_07 : fastRejected smallTarget 7 frame29.2 block29_07 = true := by
  decide +kernel

def block29_08 : List Frame := [
  (wire361, [wire062, wire158, wire206, wire217, wire279, wire302, wire361]),
  (wire183, [wire062, wire158, wire183, wire206, wire279]),
  (wire183, [wire062, wire158, wire183, wire206, wire279, wire302]),
  (wire183, [wire062, wire158, wire183, wire206, wire217, wire279]),
  (wire183, [wire062, wire158, wire183, wire206, wire217, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject29_08 : fastRejected smallTarget 7 frame29.2 block29_08 = true := by
  decide +kernel

def block29_09 : List Frame := [
  (wire230, [wire062, wire158, wire206, wire230, wire279, wire302]),
  (wire230, [wire062, wire158, wire206, wire217, wire230, wire279, wire302]),
  (wire251, [wire062, wire158, wire206, wire217, wire251, wire279, wire302]),
  (wire321, [wire062, wire158, wire206, wire217, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject29_09 : fastRejected smallTarget 7 frame29.2 block29_09 = true := by
  decide +kernel

def children29 : List Frame := ([block29_00, block29_01, block29_02, block29_03, block29_04, block29_05, block29_06, block29_07, block29_08, block29_09] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match29 :
    branchRows smallTarget 7 frame29.1 smallRaw frame29.2 = children29 := by decide +kernel

theorem rejected29 : fastRejected smallTarget 7 frame29.2 children29 = true := by
  simp only [children29, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject29_00, reject29_01, reject29_02, reject29_03, reject29_04, reject29_05, reject29_06, reject29_07, reject29_08, reject29_09] <;> rfl

theorem close29 (k : Nat) (hk : k ≤ 8) (hn : frame29.2.Nodup) :
    ¬Tagged smallTarget k frame29.2.toFinset frame29.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame29.1) (w := frame29.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match29] at hv
  exact closeTaggedLeaf smallRise rejected29 v hv l hle hnd

def frame30 : Frame := (wire045, [wire045, wire062, wire158, wire206, wire279, wire302])

def block30_00 : List Frame := [
  (wire020, [wire020, wire062, wire158, wire206, wire279, wire302]),
  (wire020, [wire020, wire045, wire158, wire206, wire279, wire302]),
  (wire020, [wire020, wire045, wire062, wire158, wire206, wire279, wire302]),
  (wire011, [wire011, wire062, wire158, wire206, wire279, wire302]),
  (wire011, [wire011, wire045, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject30_00 : fastRejected smallTarget 7 frame30.2 block30_00 = true := by
  decide +kernel

def block30_01 : List Frame := [
  (wire166, [wire062, wire158, wire166, wire206, wire279, wire302]),
  (wire166, [wire045, wire062, wire158, wire166, wire206, wire279, wire302]),
  (wire044, [wire044, wire062, wire158, wire206, wire279, wire302]),
  (wire044, [wire044, wire045, wire062, wire158, wire206, wire279, wire302]),
  (wire153, [wire062, wire153, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject30_01 : fastRejected smallTarget 7 frame30.2 block30_01 = true := by
  decide +kernel

def block30_02 : List Frame := [
  (wire153, [wire045, wire062, wire153, wire158, wire206, wire279, wire302]),
  (wire217, [wire062, wire158, wire206, wire217, wire279, wire302]),
  (wire217, [wire045, wire062, wire158, wire217, wire279, wire302]),
  (wire217, [wire045, wire062, wire158, wire206, wire217, wire279, wire302]),
  (wire039, [wire039, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject30_02 : fastRejected smallTarget 7 frame30.2 block30_02 = true := by
  decide +kernel

def block30_03 : List Frame := [
  (wire039, [wire039, wire045, wire062, wire158, wire206, wire279, wire302]),
  (wire284, [wire062, wire158, wire206, wire284, wire302]),
  (wire284, [wire062, wire158, wire206, wire279, wire284, wire302]),
  (wire284, [wire045, wire062, wire158, wire206, wire284, wire302]),
  (wire284, [wire045, wire062, wire158, wire206, wire279, wire284, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject30_03 : fastRejected smallTarget 7 frame30.2 block30_03 = true := by
  decide +kernel

def block30_04 : List Frame := [
  (wire015, [wire015, wire062, wire158, wire206, wire279, wire302]),
  (wire015, [wire015, wire045, wire062, wire158, wire206, wire279, wire302]),
  (wire271, [wire062, wire158, wire206, wire271, wire302]),
  (wire271, [wire062, wire158, wire206, wire271, wire279, wire302]),
  (wire271, [wire045, wire062, wire158, wire206, wire271, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject30_04 : fastRejected smallTarget 7 frame30.2 block30_04 = true := by
  decide +kernel

def block30_05 : List Frame := [
  (wire271, [wire045, wire062, wire158, wire206, wire271, wire279, wire302]),
  (wire037, [wire037, wire062, wire158, wire206, wire279, wire302]),
  (wire037, [wire037, wire045, wire062, wire158, wire206, wire279, wire302]),
  (wire306, [wire062, wire158, wire206, wire279, wire302, wire306]),
  (wire306, [wire045, wire062, wire158, wire206, wire279, wire302, wire306])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject30_05 : fastRejected smallTarget 7 frame30.2 block30_05 = true := by
  decide +kernel

def block30_06 : List Frame := [
  (wire016, [wire016, wire062, wire158, wire206, wire279, wire302]),
  (wire016, [wire016, wire045, wire062, wire158, wire206, wire279, wire302]),
  (wire292, [wire062, wire158, wire206, wire279, wire292, wire302]),
  (wire292, [wire045, wire062, wire158, wire206, wire279, wire292, wire302]),
  (wire167, [wire045, wire062, wire158, wire167, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject30_06 : fastRejected smallTarget 7 frame30.2 block30_06 = true := by
  decide +kernel

def block30_07 : List Frame := [
  (wire051, [wire045, wire051, wire062, wire158, wire206, wire279, wire302]),
  (wire151, [wire045, wire062, wire151, wire158, wire206, wire279, wire302]),
  (wire198, [wire045, wire158, wire198, wire279, wire302]),
  (wire198, [wire045, wire158, wire198, wire206, wire279, wire302]),
  (wire198, [wire045, wire062, wire158, wire198, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject30_07 : fastRejected smallTarget 7 frame30.2 block30_07 = true := by
  decide +kernel

def block30_08 : List Frame := [
  (wire198, [wire045, wire062, wire158, wire198, wire206, wire279, wire302]),
  (wire288, [wire045, wire062, wire158, wire206, wire279, wire288, wire302]),
  (wire270, [wire045, wire062, wire158, wire206, wire270, wire279, wire302]),
  (wire310, [wire045, wire062, wire158, wire206, wire279, wire302, wire310]),
  (wire291, [wire045, wire062, wire158, wire206, wire279, wire291, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject30_08 : fastRejected smallTarget 7 frame30.2 block30_08 = true := by
  decide +kernel

def block30_09 : List Frame := [
  (wire112, [wire045, wire062, wire112, wire158, wire206, wire279, wire302]),
  (wire227, [wire045, wire062, wire158, wire227, wire279, wire302]),
  (wire227, [wire045, wire062, wire158, wire206, wire227, wire279, wire302]),
  (wire126, [wire045, wire062, wire126, wire158, wire206, wire279, wire302]),
  (wire174, [wire045, wire062, wire158, wire174, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject30_09 : fastRejected smallTarget 7 frame30.2 block30_09 = true := by
  decide +kernel

def block30_10 : List Frame := [
  (wire174, [wire045, wire062, wire158, wire174, wire206, wire279, wire302]),
  (wire069, [wire045, wire062, wire069, wire158, wire206, wire279, wire302]),
  (wire340, [wire045, wire062, wire158, wire206, wire279, wire302, wire340]),
  (wire140, [wire045, wire062, wire140, wire158, wire206, wire279, wire302]),
  (wire261, [wire045, wire062, wire158, wire206, wire261, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject30_10 : fastRejected smallTarget 7 frame30.2 block30_10 = true := by
  decide +kernel

def block30_11 : List Frame := [
  (wire103, [wire045, wire062, wire103, wire158, wire206, wire279, wire302]),
  (wire334, [wire045, wire062, wire158, wire206, wire279, wire302, wire334]),
  (wire131, [wire045, wire062, wire131, wire158, wire206, wire279, wire302]),
  (wire234, [wire045, wire062, wire158, wire206, wire234, wire279, wire302]),
  (wire082, [wire045, wire062, wire082, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject30_11 : fastRejected smallTarget 7 frame30.2 block30_11 = true := by
  decide +kernel

def block30_12 : List Frame := [
  (wire359, [wire045, wire062, wire158, wire206, wire279, wire302, wire359]),
  (wire188, [wire045, wire062, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire045, wire062, wire158, wire206, wire243, wire279, wire302]),
  (wire099, [wire045, wire062, wire099, wire158, wire206, wire279, wire302]),
  (wire358, [wire045, wire062, wire158, wire206, wire279, wire302, wire358])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject30_12 : fastRejected smallTarget 7 frame30.2 block30_12 = true := by
  decide +kernel

def block30_13 : List Frame := [
  (wire179, [wire045, wire062, wire158, wire179, wire206, wire279, wire302]),
  (wire240, [wire045, wire062, wire158, wire206, wire240, wire279, wire302]),
  (wire251, [wire045, wire062, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire045, wire062, wire158, wire206, wire279, wire302, wire321]),
  (wire077, [wire045, wire062, wire077, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject30_13 : fastRejected smallTarget 7 frame30.2 block30_13 = true := by
  decide +kernel

def block30_14 : List Frame := [
  (wire093, [wire045, wire062, wire093, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject30_14 : fastRejected smallTarget 7 frame30.2 block30_14 = true := by
  decide +kernel

def children30 : List Frame := ([block30_00, block30_01, block30_02, block30_03, block30_04, block30_05, block30_06, block30_07, block30_08, block30_09, block30_10, block30_11, block30_12, block30_13, block30_14] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match30 :
    branchRows smallTarget 7 frame30.1 smallRaw frame30.2 = children30 := by decide +kernel

theorem rejected30 : fastRejected smallTarget 7 frame30.2 children30 = true := by
  simp only [children30, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject30_00, reject30_01, reject30_02, reject30_03, reject30_04, reject30_05, reject30_06, reject30_07, reject30_08, reject30_09, reject30_10, reject30_11, reject30_12, reject30_13, reject30_14] <;> rfl

theorem close30 (k : Nat) (hk : k ≤ 8) (hn : frame30.2.Nodup) :
    ¬Tagged smallTarget k frame30.2.toFinset frame30.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame30.1) (w := frame30.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match30] at hv
  exact closeTaggedLeaf smallRise rejected30 v hv l hle hnd

def frame31 : Frame := (wire198, [wire062, wire158, wire198, wire206, wire279, wire302])

def block31_00 : List Frame := [
  (wire217, [wire158, wire198, wire206, wire217, wire279, wire302]),
  (wire217, [wire062, wire158, wire206, wire217, wire279, wire302]),
  (wire217, [wire062, wire158, wire198, wire206, wire217, wire279, wire302]),
  (wire288, [wire062, wire158, wire198, wire206, wire279, wire288, wire302]),
  (wire270, [wire062, wire158, wire198, wire206, wire270, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject31_00 : fastRejected smallTarget 7 frame31.2 block31_00 = true := by
  decide +kernel

def block31_01 : List Frame := [
  (wire310, [wire062, wire158, wire198, wire206, wire279, wire302, wire310]),
  (wire291, [wire062, wire158, wire198, wire206, wire279, wire291, wire302]),
  (wire111, [wire062, wire111, wire158, wire206, wire279, wire302]),
  (wire111, [wire062, wire111, wire158, wire198, wire206, wire279, wire302]),
  (wire224, [wire062, wire158, wire206, wire224, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject31_01 : fastRejected smallTarget 7 frame31.2 block31_01 = true := by
  decide +kernel

def block31_02 : List Frame := [
  (wire224, [wire062, wire158, wire198, wire206, wire224, wire279, wire302]),
  (wire127, [wire062, wire127, wire158, wire206, wire279, wire302]),
  (wire127, [wire062, wire127, wire158, wire198, wire206, wire279, wire302]),
  (wire172, [wire062, wire158, wire172, wire206, wire279, wire302]),
  (wire172, [wire062, wire158, wire172, wire198, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject31_02 : fastRejected smallTarget 7 frame31.2 block31_02 = true := by
  decide +kernel

def block31_03 : List Frame := [
  (wire227, [wire062, wire158, wire198, wire206, wire227, wire279, wire302]),
  (wire340, [wire062, wire158, wire198, wire206, wire279, wire302, wire340]),
  (wire261, [wire062, wire158, wire198, wire206, wire261, wire279, wire302]),
  (wire334, [wire062, wire158, wire198, wire206, wire279, wire302, wire334]),
  (wire234, [wire062, wire158, wire198, wire206, wire234, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject31_03 : fastRejected smallTarget 7 frame31.2 block31_03 = true := by
  decide +kernel

def block31_04 : List Frame := [
  (wire020, [wire020, wire062, wire158, wire206, wire279, wire302]),
  (wire020, [wire020, wire062, wire158, wire198, wire279, wire302]),
  (wire020, [wire020, wire062, wire158, wire198, wire206, wire279, wire302]),
  (wire081, [wire062, wire081, wire158, wire206, wire279, wire302]),
  (wire081, [wire062, wire081, wire158, wire198, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject31_04 : fastRejected smallTarget 7 frame31.2 block31_04 = true := by
  decide +kernel

def block31_05 : List Frame := [
  (wire356, [wire062, wire158, wire206, wire302, wire356]),
  (wire356, [wire062, wire158, wire206, wire279, wire302, wire356]),
  (wire356, [wire062, wire158, wire198, wire206, wire302, wire356]),
  (wire356, [wire062, wire158, wire198, wire206, wire279, wire302, wire356]),
  (wire187, [wire062, wire158, wire187, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject31_05 : fastRejected smallTarget 7 frame31.2 block31_05 = true := by
  decide +kernel

def block31_06 : List Frame := [
  (wire187, [wire062, wire158, wire187, wire198, wire206, wire279, wire302]),
  (wire244, [wire062, wire158, wire206, wire244, wire302]),
  (wire244, [wire062, wire158, wire206, wire244, wire279, wire302]),
  (wire244, [wire062, wire158, wire198, wire206, wire244, wire302]),
  (wire244, [wire062, wire158, wire198, wire206, wire244, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject31_06 : fastRejected smallTarget 7 frame31.2 block31_06 = true := by
  decide +kernel

def block31_07 : List Frame := [
  (wire098, [wire062, wire098, wire158, wire206, wire279, wire302]),
  (wire098, [wire062, wire098, wire158, wire198, wire206, wire279, wire302]),
  (wire355, [wire062, wire158, wire206, wire279, wire302, wire355]),
  (wire355, [wire062, wire158, wire198, wire206, wire279, wire302, wire355]),
  (wire178, [wire062, wire158, wire178, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject31_07 : fastRejected smallTarget 7 frame31.2 block31_07 = true := by
  decide +kernel

def block31_08 : List Frame := [
  (wire178, [wire062, wire158, wire178, wire198, wire206, wire279, wire302]),
  (wire241, [wire062, wire158, wire206, wire241, wire279, wire302]),
  (wire241, [wire062, wire158, wire198, wire206, wire241, wire279, wire302]),
  (wire359, [wire062, wire158, wire198, wire206, wire279, wire302, wire359]),
  (wire243, [wire062, wire158, wire198, wire206, wire243, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject31_08 : fastRejected smallTarget 7 frame31.2 block31_08 = true := by
  decide +kernel

def block31_09 : List Frame := [
  (wire358, [wire062, wire158, wire198, wire206, wire279, wire302, wire358]),
  (wire240, [wire062, wire158, wire198, wire206, wire240, wire279, wire302]),
  (wire251, [wire062, wire158, wire198, wire206, wire251, wire279, wire302]),
  (wire321, [wire062, wire158, wire198, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject31_09 : fastRejected smallTarget 7 frame31.2 block31_09 = true := by
  decide +kernel

def children31 : List Frame := ([block31_00, block31_01, block31_02, block31_03, block31_04, block31_05, block31_06, block31_07, block31_08, block31_09] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match31 :
    branchRows smallTarget 7 frame31.1 smallRaw frame31.2 = children31 := by decide +kernel

theorem rejected31 : fastRejected smallTarget 7 frame31.2 children31 = true := by
  simp only [children31, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject31_00, reject31_01, reject31_02, reject31_03, reject31_04, reject31_05, reject31_06, reject31_07, reject31_08, reject31_09] <;> rfl

theorem close31 (k : Nat) (hk : k ≤ 8) (hn : frame31.2.Nodup) :
    ¬Tagged smallTarget k frame31.2.toFinset frame31.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame31.1) (w := frame31.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match31] at hv
  exact closeTaggedLeaf smallRise rejected31 v hv l hle hnd

def frame32 : Frame := (wire082, [wire062, wire082, wire158, wire206, wire279, wire302])

def block32_00 : List Frame := [
  (wire000, [wire000, wire062, wire158, wire206, wire279, wire302]),
  (wire000, [wire000, wire062, wire082, wire158, wire206, wire279, wire302]),
  (wire088, [wire062, wire088, wire158, wire206, wire279, wire302]),
  (wire088, [wire062, wire082, wire088, wire158, wire206, wire279, wire302]),
  (wire061, [wire061, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject32_00 : fastRejected smallTarget 7 frame32.2 block32_00 = true := by
  decide +kernel

def block32_01 : List Frame := [
  (wire061, [wire061, wire062, wire082, wire158, wire206, wire279, wire302]),
  (wire081, [wire062, wire081, wire158, wire206, wire279, wire302]),
  (wire081, [wire062, wire081, wire082, wire158, wire206, wire279, wire302]),
  (wire167, [wire062, wire082, wire158, wire167, wire206, wire279, wire302]),
  (wire151, [wire062, wire082, wire151, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject32_01 : fastRejected smallTarget 7 frame32.2 block32_01 = true := by
  decide +kernel

def block32_02 : List Frame := [
  (wire217, [wire062, wire082, wire158, wire206, wire217, wire279, wire302]),
  (wire198, [wire062, wire082, wire158, wire198, wire206, wire279, wire302]),
  (wire288, [wire062, wire082, wire158, wire206, wire288, wire302]),
  (wire288, [wire062, wire082, wire158, wire206, wire279, wire288, wire302]),
  (wire270, [wire062, wire082, wire158, wire206, wire270, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject32_02 : fastRejected smallTarget 7 frame32.2 block32_02 = true := by
  decide +kernel

def block32_03 : List Frame := [
  (wire270, [wire062, wire082, wire158, wire206, wire270, wire279, wire302]),
  (wire310, [wire062, wire082, wire158, wire206, wire279, wire302, wire310]),
  (wire291, [wire062, wire082, wire158, wire206, wire279, wire291, wire302]),
  (wire067, [wire062, wire067, wire158, wire206, wire279, wire302]),
  (wire067, [wire062, wire067, wire082, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject32_03 : fastRejected smallTarget 7 frame32.2 block32_03 = true := by
  decide +kernel

def block32_04 : List Frame := [
  (wire168, [wire062, wire158, wire168, wire206, wire279, wire302]),
  (wire168, [wire062, wire082, wire158, wire168, wire206, wire279, wire302]),
  (wire073, [wire062, wire073, wire158, wire206, wire279, wire302]),
  (wire073, [wire062, wire073, wire082, wire158, wire206, wire279, wire302]),
  (wire144, [wire062, wire144, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject32_04 : fastRejected smallTarget 7 frame32.2 block32_04 = true := by
  decide +kernel

def block32_05 : List Frame := [
  (wire144, [wire062, wire082, wire144, wire158, wire206, wire279, wire302]),
  (wire188, [wire062, wire158, wire188, wire206, wire279, wire302]),
  (wire188, [wire062, wire082, wire158, wire188, wire279, wire302]),
  (wire188, [wire062, wire082, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire062, wire158, wire206, wire243, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject32_05 : fastRejected smallTarget 7 frame32.2 block32_05 = true := by
  decide +kernel

def block32_06 : List Frame := [
  (wire243, [wire062, wire082, wire158, wire206, wire243, wire302]),
  (wire243, [wire062, wire082, wire158, wire206, wire243, wire279, wire302]),
  (wire063, [wire062, wire063, wire158, wire206, wire279, wire302]),
  (wire063, [wire062, wire063, wire082, wire158, wire206, wire279, wire302]),
  (wire315, [wire062, wire158, wire206, wire279, wire302, wire315])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject32_06 : fastRejected smallTarget 7 frame32.2 block32_06 = true := by
  decide +kernel

def block32_07 : List Frame := [
  (wire315, [wire062, wire082, wire158, wire206, wire279, wire302, wire315]),
  (wire075, [wire062, wire075, wire158, wire206, wire279, wire302]),
  (wire075, [wire062, wire075, wire082, wire158, wire206, wire279, wire302]),
  (wire290, [wire062, wire158, wire206, wire279, wire290, wire302]),
  (wire290, [wire062, wire082, wire158, wire206, wire279, wire290, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject32_07 : fastRejected smallTarget 7 frame32.2 block32_07 = true := by
  decide +kernel

def block32_08 : List Frame := [
  (wire112, [wire062, wire082, wire112, wire158, wire206, wire279, wire302]),
  (wire227, [wire062, wire082, wire158, wire227, wire279, wire302]),
  (wire227, [wire062, wire082, wire158, wire206, wire227, wire279, wire302]),
  (wire126, [wire062, wire082, wire126, wire158, wire206, wire279, wire302]),
  (wire174, [wire062, wire082, wire158, wire174, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject32_08 : fastRejected smallTarget 7 frame32.2 block32_08 = true := by
  decide +kernel

def block32_09 : List Frame := [
  (wire174, [wire062, wire082, wire158, wire174, wire206, wire279, wire302]),
  (wire340, [wire062, wire082, wire158, wire206, wire302, wire340]),
  (wire340, [wire062, wire082, wire158, wire206, wire279, wire302, wire340]),
  (wire140, [wire062, wire082, wire140, wire158, wire206, wire279, wire302]),
  (wire261, [wire062, wire082, wire158, wire206, wire261, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject32_09 : fastRejected smallTarget 7 frame32.2 block32_09 = true := by
  decide +kernel

def block32_10 : List Frame := [
  (wire261, [wire062, wire082, wire158, wire206, wire261, wire279, wire302]),
  (wire103, [wire062, wire082, wire103, wire158, wire206, wire279, wire302]),
  (wire334, [wire062, wire082, wire158, wire206, wire279, wire302, wire334]),
  (wire131, [wire062, wire082, wire131, wire158, wire206, wire279, wire302]),
  (wire234, [wire062, wire082, wire158, wire206, wire234, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject32_10 : fastRejected smallTarget 7 frame32.2 block32_10 = true := by
  decide +kernel

def block32_11 : List Frame := [
  (wire359, [wire062, wire082, wire158, wire302, wire359]),
  (wire359, [wire062, wire082, wire158, wire279, wire302, wire359]),
  (wire359, [wire062, wire082, wire158, wire206, wire302, wire359]),
  (wire359, [wire062, wire082, wire158, wire206, wire279, wire302, wire359]),
  (wire099, [wire062, wire082, wire099, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject32_11 : fastRejected smallTarget 7 frame32.2 block32_11 = true := by
  decide +kernel

def block32_12 : List Frame := [
  (wire358, [wire062, wire082, wire158, wire206, wire279, wire302, wire358]),
  (wire179, [wire062, wire082, wire158, wire179, wire206, wire279, wire302]),
  (wire240, [wire062, wire082, wire158, wire206, wire240, wire279, wire302]),
  (wire251, [wire062, wire082, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire062, wire082, wire158, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject32_12 : fastRejected smallTarget 7 frame32.2 block32_12 = true := by
  decide +kernel

def block32_13 : List Frame := [
  (wire093, [wire062, wire082, wire093, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject32_13 : fastRejected smallTarget 7 frame32.2 block32_13 = true := by
  decide +kernel

def children32 : List Frame := ([block32_00, block32_01, block32_02, block32_03, block32_04, block32_05, block32_06, block32_07, block32_08, block32_09, block32_10, block32_11, block32_12, block32_13] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match32 :
    branchRows smallTarget 7 frame32.1 smallRaw frame32.2 = children32 := by decide +kernel

theorem rejected32 : fastRejected smallTarget 7 frame32.2 children32 = true := by
  simp only [children32, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject32_00, reject32_01, reject32_02, reject32_03, reject32_04, reject32_05, reject32_06, reject32_07, reject32_08, reject32_09, reject32_10, reject32_11, reject32_12, reject32_13] <;> rfl

theorem close32 (k : Nat) (hk : k ≤ 8) (hn : frame32.2.Nodup) :
    ¬Tagged smallTarget k frame32.2.toFinset frame32.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame32.1) (w := frame32.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match32] at hv
  exact closeTaggedLeaf smallRise rejected32 v hv l hle hnd

def frame33 : Frame := (wire359, [wire062, wire158, wire206, wire279, wire302, wire359])

def block33_00 : List Frame := [
  (wire050, [wire050, wire062, wire158, wire206, wire279, wire302]),
  (wire050, [wire050, wire062, wire158, wire206, wire279, wire302, wire359]),
  (wire362, [wire062, wire158, wire206, wire279, wire302, wire362]),
  (wire362, [wire062, wire158, wire206, wire279, wire302, wire359, wire362]),
  (wire015, [wire015, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject33_00 : fastRejected smallTarget 7 frame33.2 block33_00 = true := by
  decide +kernel

def block33_01 : List Frame := [
  (wire015, [wire015, wire062, wire158, wire206, wire279, wire302, wire359]),
  (wire350, [wire062, wire158, wire206, wire279, wire302, wire350]),
  (wire350, [wire062, wire158, wire206, wire279, wire302, wire350, wire359]),
  (wire118, [wire062, wire118, wire158, wire206, wire279, wire302]),
  (wire118, [wire062, wire118, wire158, wire206, wire279, wire302, wire359])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject33_01 : fastRejected smallTarget 7 frame33.2 block33_01 = true := by
  decide +kernel

def block33_02 : List Frame := [
  (wire364, [wire062, wire158, wire206, wire279, wire302, wire364]),
  (wire364, [wire062, wire158, wire206, wire279, wire302, wire359, wire364]),
  (wire122, [wire062, wire122, wire158, wire206, wire279, wire302]),
  (wire122, [wire062, wire122, wire158, wire206, wire279, wire302, wire359]),
  (wire344, [wire062, wire158, wire206, wire279, wire302, wire344])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject33_02 : fastRejected smallTarget 7 frame33.2 block33_02 = true := by
  decide +kernel

def block33_03 : List Frame := [
  (wire344, [wire062, wire158, wire206, wire279, wire302, wire344, wire359]),
  (wire243, [wire062, wire158, wire243, wire279, wire302, wire359]),
  (wire243, [wire062, wire158, wire206, wire243, wire279, wire302]),
  (wire243, [wire062, wire158, wire206, wire243, wire279, wire302, wire359]),
  (wire188, [wire062, wire158, wire188, wire206, wire302, wire359])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject33_03 : fastRejected smallTarget 7 frame33.2 block33_03 = true := by
  decide +kernel

def block33_04 : List Frame := [
  (wire188, [wire062, wire158, wire188, wire206, wire279, wire302]),
  (wire188, [wire062, wire158, wire188, wire206, wire279, wire302, wire359]),
  (wire297, [wire062, wire158, wire206, wire279, wire297, wire302]),
  (wire297, [wire062, wire158, wire206, wire279, wire297, wire302, wire359]),
  (wire360, [wire062, wire158, wire206, wire279, wire302, wire360])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject33_04 : fastRejected smallTarget 7 frame33.2 block33_04 = true := by
  decide +kernel

def block33_05 : List Frame := [
  (wire360, [wire062, wire158, wire206, wire279, wire302, wire359, wire360]),
  (wire007, [wire007, wire062, wire158, wire206, wire279, wire302]),
  (wire007, [wire007, wire062, wire158, wire206, wire279, wire302, wire359]),
  (wire182, [wire062, wire158, wire182, wire206, wire279, wire302]),
  (wire182, [wire062, wire158, wire182, wire206, wire279, wire302, wire359])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject33_05 : fastRejected smallTarget 7 frame33.2 block33_05 = true := by
  decide +kernel

def children33 : List Frame := ([block33_00, block33_01, block33_02, block33_03, block33_04, block33_05] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match33 :
    branchRows smallTarget 7 frame33.1 smallRaw frame33.2 = children33 := by decide +kernel

theorem rejected33 : fastRejected smallTarget 7 frame33.2 children33 = true := by
  simp only [children33, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject33_00, reject33_01, reject33_02, reject33_03, reject33_04, reject33_05] <;> rfl

theorem close33 (k : Nat) (hk : k ≤ 8) (hn : frame33.2.Nodup) :
    ¬Tagged smallTarget k frame33.2.toFinset frame33.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame33.1) (w := frame33.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match33] at hv
  exact closeTaggedLeaf smallRise rejected33 v hv l hle hnd

def frame34 : Frame := (wire188, [wire062, wire158, wire188, wire206, wire279, wire302])

def block34_00 : List Frame := [
  (wire019, [wire019, wire062, wire158, wire206, wire279, wire302]),
  (wire019, [wire019, wire062, wire158, wire188, wire206, wire279, wire302]),
  (wire192, [wire062, wire158, wire192, wire206, wire279, wire302]),
  (wire192, [wire062, wire158, wire188, wire192, wire206, wire279, wire302]),
  (wire046, [wire046, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject34_00 : fastRejected smallTarget 7 frame34.2 block34_00 = true := by
  decide +kernel

def block34_01 : List Frame := [
  (wire046, [wire046, wire062, wire158, wire188, wire206, wire279, wire302]),
  (wire187, [wire062, wire158, wire187, wire206, wire279, wire302]),
  (wire187, [wire062, wire158, wire187, wire188, wire206, wire279, wire302]),
  (wire217, [wire062, wire158, wire188, wire206, wire217, wire279, wire302]),
  (wire198, [wire062, wire158, wire188, wire198, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject34_01 : fastRejected smallTarget 7 frame34.2 block34_01 = true := by
  decide +kernel

def block34_02 : List Frame := [
  (wire288, [wire062, wire158, wire188, wire206, wire288, wire302]),
  (wire288, [wire062, wire158, wire188, wire206, wire279, wire288, wire302]),
  (wire270, [wire062, wire158, wire188, wire206, wire270, wire302]),
  (wire270, [wire062, wire158, wire188, wire206, wire270, wire279, wire302]),
  (wire310, [wire062, wire158, wire188, wire206, wire279, wire302, wire310])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject34_02 : fastRejected smallTarget 7 frame34.2 block34_02 = true := by
  decide +kernel

def block34_03 : List Frame := [
  (wire291, [wire062, wire158, wire188, wire206, wire279, wire291, wire302]),
  (wire092, [wire062, wire092, wire158, wire206, wire279, wire302]),
  (wire092, [wire062, wire092, wire158, wire188, wire206, wire279, wire302]),
  (wire220, [wire062, wire158, wire206, wire220, wire279, wire302]),
  (wire220, [wire062, wire158, wire188, wire206, wire220, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject34_03 : fastRejected smallTarget 7 frame34.2 block34_03 = true := by
  decide +kernel

def block34_04 : List Frame := [
  (wire136, [wire062, wire136, wire158, wire206, wire279, wire302]),
  (wire136, [wire062, wire136, wire158, wire188, wire206, wire279, wire302]),
  (wire170, [wire062, wire158, wire170, wire206, wire279, wire302]),
  (wire170, [wire062, wire158, wire170, wire188, wire206, wire279, wire302]),
  (wire227, [wire062, wire158, wire188, wire206, wire227, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject34_04 : fastRejected smallTarget 7 frame34.2 block34_04 = true := by
  decide +kernel

def block34_05 : List Frame := [
  (wire340, [wire062, wire158, wire188, wire206, wire302, wire340]),
  (wire340, [wire062, wire158, wire188, wire206, wire279, wire302, wire340]),
  (wire261, [wire062, wire158, wire188, wire206, wire261, wire302]),
  (wire261, [wire062, wire158, wire188, wire206, wire261, wire279, wire302]),
  (wire334, [wire062, wire158, wire188, wire206, wire279, wire302, wire334])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject34_05 : fastRejected smallTarget 7 frame34.2 block34_05 = true := by
  decide +kernel

def block34_06 : List Frame := [
  (wire234, [wire062, wire158, wire188, wire206, wire234, wire279, wire302]),
  (wire082, [wire062, wire082, wire158, wire206, wire279, wire302]),
  (wire082, [wire062, wire082, wire158, wire188, wire279, wire302]),
  (wire082, [wire062, wire082, wire158, wire188, wire206, wire279, wire302]),
  (wire359, [wire062, wire158, wire206, wire279, wire302, wire359])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject34_06 : fastRejected smallTarget 7 frame34.2 block34_06 = true := by
  decide +kernel

def block34_07 : List Frame := [
  (wire359, [wire062, wire158, wire188, wire206, wire302, wire359]),
  (wire359, [wire062, wire158, wire188, wire206, wire279, wire302, wire359]),
  (wire090, [wire062, wire090, wire158, wire206, wire279, wire302]),
  (wire090, [wire062, wire090, wire158, wire188, wire206, wire279, wire302]),
  (wire347, [wire062, wire158, wire206, wire279, wire302, wire347])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject34_07 : fastRejected smallTarget 7 frame34.2 block34_07 = true := by
  decide +kernel

def block34_08 : List Frame := [
  (wire347, [wire062, wire158, wire188, wire206, wire279, wire302, wire347]),
  (wire171, [wire062, wire158, wire171, wire206, wire279, wire302]),
  (wire171, [wire062, wire158, wire171, wire188, wire206, wire279, wire302]),
  (wire253, [wire062, wire158, wire206, wire253, wire279, wire302]),
  (wire253, [wire062, wire158, wire188, wire206, wire253, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject34_08 : fastRejected smallTarget 7 frame34.2 block34_08 = true := by
  decide +kernel

def block34_09 : List Frame := [
  (wire243, [wire062, wire158, wire188, wire243, wire279, wire302]),
  (wire243, [wire062, wire158, wire188, wire206, wire243, wire302]),
  (wire243, [wire062, wire158, wire188, wire206, wire243, wire279, wire302]),
  (wire358, [wire062, wire158, wire188, wire206, wire279, wire302, wire358]),
  (wire240, [wire062, wire158, wire188, wire206, wire240, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject34_09 : fastRejected smallTarget 7 frame34.2 block34_09 = true := by
  decide +kernel

def block34_10 : List Frame := [
  (wire251, [wire062, wire158, wire188, wire206, wire251, wire279, wire302]),
  (wire321, [wire062, wire158, wire188, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject34_10 : fastRejected smallTarget 7 frame34.2 block34_10 = true := by
  decide +kernel

def children34 : List Frame := ([block34_00, block34_01, block34_02, block34_03, block34_04, block34_05, block34_06, block34_07, block34_08, block34_09, block34_10] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match34 :
    branchRows smallTarget 7 frame34.1 smallRaw frame34.2 = children34 := by decide +kernel

theorem rejected34 : fastRejected smallTarget 7 frame34.2 children34 = true := by
  simp only [children34, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject34_00, reject34_01, reject34_02, reject34_03, reject34_04, reject34_05, reject34_06, reject34_07, reject34_08, reject34_09, reject34_10] <;> rfl

theorem close34 (k : Nat) (hk : k ≤ 8) (hn : frame34.2.Nodup) :
    ¬Tagged smallTarget k frame34.2.toFinset frame34.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame34.1) (w := frame34.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match34] at hv
  exact closeTaggedLeaf smallRise rejected34 v hv l hle hnd

def frame35 : Frame := (wire243, [wire062, wire158, wire206, wire243, wire279, wire302])

def block35_00 : List Frame := [
  (wire039, [wire039, wire062, wire158, wire206, wire279, wire302]),
  (wire039, [wire039, wire062, wire158, wire206, wire243, wire279, wire302]),
  (wire249, [wire062, wire158, wire206, wire249, wire279, wire302]),
  (wire249, [wire062, wire158, wire206, wire243, wire249, wire279, wire302]),
  (wire026, [wire026, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject35_00 : fastRejected smallTarget 7 frame35.2 block35_00 = true := by
  decide +kernel

def block35_01 : List Frame := [
  (wire026, [wire026, wire062, wire158, wire206, wire243, wire279, wire302]),
  (wire231, [wire062, wire158, wire206, wire231, wire279, wire302]),
  (wire231, [wire062, wire158, wire206, wire231, wire243, wire279, wire302]),
  (wire288, [wire062, wire158, wire206, wire243, wire279, wire288, wire302]),
  (wire270, [wire062, wire158, wire206, wire243, wire270, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject35_01 : fastRejected smallTarget 7 frame35.2 block35_01 = true := by
  decide +kernel

def block35_02 : List Frame := [
  (wire310, [wire062, wire158, wire206, wire243, wire279, wire302, wire310]),
  (wire291, [wire062, wire158, wire206, wire243, wire279, wire291, wire302]),
  (wire033, [wire033, wire062, wire158, wire206, wire279, wire302]),
  (wire033, [wire033, wire062, wire158, wire206, wire243, wire279, wire302]),
  (wire335, [wire062, wire158, wire206, wire279, wire302, wire335])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject35_02 : fastRejected smallTarget 7 frame35.2 block35_02 = true := by
  decide +kernel

def block35_03 : List Frame := [
  (wire335, [wire062, wire158, wire206, wire243, wire279, wire302, wire335]),
  (wire149, [wire062, wire149, wire158, wire206, wire279, wire302]),
  (wire149, [wire062, wire149, wire158, wire206, wire243, wire279, wire302]),
  (wire236, [wire062, wire158, wire206, wire236, wire279, wire302]),
  (wire236, [wire062, wire158, wire206, wire236, wire243, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject35_03 : fastRejected smallTarget 7 frame35.2 block35_03 = true := by
  decide +kernel

def block35_04 : List Frame := [
  (wire340, [wire062, wire158, wire206, wire243, wire279, wire302, wire340]),
  (wire261, [wire062, wire158, wire206, wire243, wire261, wire279, wire302]),
  (wire334, [wire062, wire158, wire206, wire243, wire279, wire302, wire334]),
  (wire359, [wire062, wire158, wire243, wire279, wire302, wire359]),
  (wire359, [wire062, wire158, wire206, wire279, wire302, wire359])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject35_04 : fastRejected smallTarget 7 frame35.2 block35_04 = true := by
  decide +kernel

def block35_05 : List Frame := [
  (wire359, [wire062, wire158, wire206, wire243, wire279, wire302, wire359]),
  (wire358, [wire062, wire158, wire206, wire243, wire279, wire302, wire358]),
  (wire082, [wire062, wire082, wire158, wire206, wire279, wire302]),
  (wire082, [wire062, wire082, wire158, wire206, wire243, wire302]),
  (wire082, [wire062, wire082, wire158, wire206, wire243, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject35_05 : fastRejected smallTarget 7 frame35.2 block35_05 = true := by
  decide +kernel

def block35_06 : List Frame := [
  (wire239, [wire062, wire158, wire206, wire239, wire279, wire302]),
  (wire239, [wire062, wire158, wire206, wire239, wire243, wire279, wire302]),
  (wire305, [wire062, wire158, wire206, wire279, wire302, wire305]),
  (wire305, [wire062, wire158, wire206, wire243, wire279, wire302, wire305]),
  (wire014, [wire014, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject35_06 : fastRejected smallTarget 7 frame35.2 block35_06 = true := by
  decide +kernel

def block35_07 : List Frame := [
  (wire014, [wire014, wire062, wire158, wire206, wire243, wire279, wire302]),
  (wire100, [wire062, wire100, wire158, wire206, wire279, wire302]),
  (wire100, [wire062, wire100, wire158, wire206, wire243, wire279, wire302]),
  (wire251, [wire062, wire158, wire206, wire243, wire251, wire279, wire302]),
  (wire321, [wire062, wire158, wire206, wire243, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject35_07 : fastRejected smallTarget 7 frame35.2 block35_07 = true := by
  decide +kernel

def block35_08 : List Frame := [
  (wire321, [wire062, wire158, wire206, wire243, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject35_08 : fastRejected smallTarget 7 frame35.2 block35_08 = true := by
  decide +kernel

def children35 : List Frame := ([block35_00, block35_01, block35_02, block35_03, block35_04, block35_05, block35_06, block35_07, block35_08] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match35 :
    branchRows smallTarget 7 frame35.1 smallRaw frame35.2 = children35 := by decide +kernel

theorem rejected35 : fastRejected smallTarget 7 frame35.2 children35 = true := by
  simp only [children35, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject35_00, reject35_01, reject35_02, reject35_03, reject35_04, reject35_05, reject35_06, reject35_07, reject35_08] <;> rfl

theorem close35 (k : Nat) (hk : k ≤ 8) (hn : frame35.2.Nodup) :
    ¬Tagged smallTarget k frame35.2.toFinset frame35.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame35.1) (w := frame35.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match35] at hv
  exact closeTaggedLeaf smallRise rejected35 v hv l hle hnd

def frame36 : Frame := (wire099, [wire062, wire099, wire158, wire206, wire279, wire302])

def block36_00 : List Frame := [
  (wire001, [wire001, wire062, wire158, wire206, wire279, wire302]),
  (wire001, [wire001, wire062, wire099, wire158, wire206, wire279, wire302]),
  (wire108, [wire062, wire108, wire158, wire206, wire279, wire302]),
  (wire108, [wire062, wire099, wire108, wire158, wire206, wire279, wire302]),
  (wire060, [wire060, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject36_00 : fastRejected smallTarget 7 frame36.2 block36_00 = true := by
  decide +kernel

def block36_01 : List Frame := [
  (wire060, [wire060, wire062, wire099, wire158, wire206, wire279, wire302]),
  (wire098, [wire062, wire098, wire158, wire206, wire279, wire302]),
  (wire098, [wire062, wire098, wire099, wire158, wire206, wire279, wire302]),
  (wire167, [wire062, wire099, wire158, wire167, wire206, wire279, wire302]),
  (wire151, [wire062, wire099, wire151, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject36_01 : fastRejected smallTarget 7 frame36.2 block36_01 = true := by
  decide +kernel

def block36_02 : List Frame := [
  (wire217, [wire062, wire099, wire158, wire206, wire217, wire279, wire302]),
  (wire198, [wire062, wire099, wire158, wire198, wire206, wire279, wire302]),
  (wire288, [wire062, wire099, wire158, wire206, wire279, wire288, wire302]),
  (wire270, [wire062, wire099, wire158, wire206, wire270, wire279, wire302]),
  (wire310, [wire062, wire099, wire158, wire206, wire279, wire302, wire310])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject36_02 : fastRejected smallTarget 7 frame36.2 block36_02 = true := by
  decide +kernel

def block36_03 : List Frame := [
  (wire291, [wire062, wire099, wire158, wire206, wire279, wire291, wire302]),
  (wire097, [wire062, wire097, wire158, wire206, wire279, wire302]),
  (wire097, [wire062, wire097, wire099, wire158, wire206, wire279, wire302]),
  (wire159, [wire062, wire158, wire159, wire206, wire279, wire302]),
  (wire159, [wire062, wire099, wire158, wire159, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject36_03 : fastRejected smallTarget 7 frame36.2 block36_03 = true := by
  decide +kernel

def block36_04 : List Frame := [
  (wire003, [wire003, wire062, wire158, wire206, wire279, wire302]),
  (wire003, [wire003, wire062, wire099, wire158, wire206, wire279, wire302]),
  (wire134, [wire062, wire134, wire158, wire206, wire279, wire302]),
  (wire134, [wire062, wire099, wire134, wire158, wire206, wire279, wire302]),
  (wire179, [wire062, wire158, wire179, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject36_04 : fastRejected smallTarget 7 frame36.2 block36_04 = true := by
  decide +kernel

def block36_05 : List Frame := [
  (wire179, [wire062, wire099, wire158, wire179, wire279, wire302]),
  (wire179, [wire062, wire099, wire158, wire179, wire206, wire279, wire302]),
  (wire063, [wire062, wire063, wire158, wire206, wire279, wire302]),
  (wire063, [wire062, wire063, wire099, wire158, wire206, wire279, wire302]),
  (wire318, [wire062, wire158, wire206, wire302, wire318])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject36_05 : fastRejected smallTarget 7 frame36.2 block36_05 = true := by
  decide +kernel

def block36_06 : List Frame := [
  (wire318, [wire062, wire158, wire206, wire279, wire302, wire318]),
  (wire318, [wire062, wire099, wire158, wire206, wire302, wire318]),
  (wire318, [wire062, wire099, wire158, wire206, wire279, wire302, wire318]),
  (wire090, [wire062, wire090, wire158, wire206, wire279, wire302]),
  (wire090, [wire062, wire090, wire099, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject36_06 : fastRejected smallTarget 7 frame36.2 block36_06 = true := by
  decide +kernel

def block36_07 : List Frame := [
  (wire269, [wire062, wire158, wire206, wire269, wire302]),
  (wire269, [wire062, wire158, wire206, wire269, wire279, wire302]),
  (wire269, [wire062, wire099, wire158, wire206, wire269, wire302]),
  (wire269, [wire062, wire099, wire158, wire206, wire269, wire279, wire302]),
  (wire240, [wire062, wire158, wire206, wire240, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject36_07 : fastRejected smallTarget 7 frame36.2 block36_07 = true := by
  decide +kernel

def block36_08 : List Frame := [
  (wire240, [wire062, wire099, wire158, wire206, wire240, wire279]),
  (wire240, [wire062, wire099, wire158, wire206, wire240, wire279, wire302]),
  (wire112, [wire062, wire099, wire112, wire158, wire206, wire279, wire302]),
  (wire227, [wire062, wire099, wire158, wire206, wire227, wire279, wire302]),
  (wire126, [wire062, wire099, wire126, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject36_08 : fastRejected smallTarget 7 frame36.2 block36_08 = true := by
  decide +kernel

def block36_09 : List Frame := [
  (wire174, [wire062, wire099, wire158, wire174, wire206, wire279, wire302]),
  (wire340, [wire062, wire099, wire158, wire206, wire279, wire302, wire340]),
  (wire140, [wire062, wire099, wire140, wire158, wire206, wire279, wire302]),
  (wire261, [wire062, wire099, wire158, wire206, wire261, wire279, wire302]),
  (wire103, [wire062, wire099, wire103, wire158, wire206, wire279])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject36_09 : fastRejected smallTarget 7 frame36.2 block36_09 = true := by
  decide +kernel

def block36_10 : List Frame := [
  (wire103, [wire062, wire099, wire103, wire158, wire206, wire279, wire302]),
  (wire334, [wire062, wire099, wire158, wire206, wire279, wire302, wire334]),
  (wire131, [wire062, wire099, wire131, wire158, wire206, wire279]),
  (wire131, [wire062, wire099, wire131, wire158, wire206, wire279, wire302]),
  (wire234, [wire062, wire099, wire158, wire206, wire234, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject36_10 : fastRejected smallTarget 7 frame36.2 block36_10 = true := by
  decide +kernel

def block36_11 : List Frame := [
  (wire359, [wire062, wire099, wire158, wire206, wire279, wire302, wire359]),
  (wire188, [wire062, wire099, wire158, wire188, wire206, wire279, wire302]),
  (wire243, [wire062, wire099, wire158, wire206, wire243, wire279, wire302]),
  (wire358, [wire062, wire099, wire158, wire279, wire358]),
  (wire358, [wire062, wire099, wire158, wire279, wire302, wire358])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject36_11 : fastRejected smallTarget 7 frame36.2 block36_11 = true := by
  decide +kernel

def block36_12 : List Frame := [
  (wire358, [wire062, wire099, wire158, wire206, wire279, wire358]),
  (wire358, [wire062, wire099, wire158, wire206, wire279, wire302, wire358]),
  (wire251, [wire062, wire099, wire158, wire206, wire251, wire279, wire302]),
  (wire321, [wire062, wire099, wire158, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject36_12 : fastRejected smallTarget 7 frame36.2 block36_12 = true := by
  decide +kernel

def children36 : List Frame := ([block36_00, block36_01, block36_02, block36_03, block36_04, block36_05, block36_06, block36_07, block36_08, block36_09, block36_10, block36_11, block36_12] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match36 :
    branchRows smallTarget 7 frame36.1 smallRaw frame36.2 = children36 := by decide +kernel

theorem rejected36 : fastRejected smallTarget 7 frame36.2 children36 = true := by
  simp only [children36, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject36_00, reject36_01, reject36_02, reject36_03, reject36_04, reject36_05, reject36_06, reject36_07, reject36_08, reject36_09, reject36_10, reject36_11, reject36_12] <;> rfl

theorem close36 (k : Nat) (hk : k ≤ 8) (hn : frame36.2.Nodup) :
    ¬Tagged smallTarget k frame36.2.toFinset frame36.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame36.1) (w := frame36.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match36] at hv
  exact closeTaggedLeaf smallRise rejected36 v hv l hle hnd

def frame37 : Frame := (wire358, [wire062, wire158, wire206, wire279, wire302, wire358])

def block37_00 : List Frame := [
  (wire049, [wire049, wire062, wire158, wire206, wire279, wire302]),
  (wire049, [wire049, wire062, wire158, wire206, wire279, wire302, wire358]),
  (wire361, [wire062, wire158, wire206, wire279, wire302, wire361]),
  (wire361, [wire062, wire158, wire206, wire279, wire302, wire358, wire361]),
  (wire016, [wire016, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject37_00 : fastRejected smallTarget 7 frame37.2 block37_00 = true := by
  decide +kernel

def block37_01 : List Frame := [
  (wire016, [wire016, wire062, wire158, wire206, wire279, wire302, wire358]),
  (wire349, [wire062, wire158, wire206, wire279, wire302, wire349]),
  (wire349, [wire062, wire158, wire206, wire279, wire302, wire349, wire358]),
  (wire116, [wire062, wire116, wire158, wire206, wire279, wire302]),
  (wire116, [wire062, wire116, wire158, wire206, wire279, wire302, wire358])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject37_01 : fastRejected smallTarget 7 frame37.2 block37_01 = true := by
  decide +kernel

def block37_02 : List Frame := [
  (wire363, [wire062, wire158, wire206, wire279, wire302, wire363]),
  (wire363, [wire062, wire158, wire206, wire279, wire302, wire358, wire363]),
  (wire124, [wire062, wire124, wire158, wire206, wire279, wire302]),
  (wire124, [wire062, wire124, wire158, wire206, wire279, wire302, wire358]),
  (wire343, [wire062, wire158, wire206, wire279, wire302, wire343])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject37_02 : fastRejected smallTarget 7 frame37.2 block37_02 = true := by
  decide +kernel

def block37_03 : List Frame := [
  (wire343, [wire062, wire158, wire206, wire279, wire302, wire343, wire358]),
  (wire359, [wire062, wire158, wire206, wire279, wire302, wire358, wire359]),
  (wire240, [wire062, wire158, wire240, wire279, wire302, wire358]),
  (wire240, [wire062, wire158, wire206, wire240, wire279, wire302]),
  (wire240, [wire062, wire158, wire206, wire240, wire279, wire302, wire358])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject37_03 : fastRejected smallTarget 7 frame37.2 block37_03 = true := by
  decide +kernel

def block37_04 : List Frame := [
  (wire275, [wire062, wire158, wire206, wire275, wire279, wire302]),
  (wire275, [wire062, wire158, wire206, wire275, wire279, wire302, wire358]),
  (wire360, [wire062, wire158, wire206, wire279, wire302, wire360]),
  (wire360, [wire062, wire158, wire206, wire279, wire302, wire358, wire360]),
  (wire014, [wire014, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject37_04 : fastRejected smallTarget 7 frame37.2 block37_04 = true := by
  decide +kernel

def block37_05 : List Frame := [
  (wire014, [wire014, wire062, wire158, wire206, wire279, wire302, wire358]),
  (wire190, [wire062, wire158, wire190, wire206, wire279, wire302]),
  (wire190, [wire062, wire158, wire190, wire206, wire279, wire302, wire358]),
  (wire179, [wire062, wire158, wire179, wire206, wire279, wire358]),
  (wire179, [wire062, wire158, wire179, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject37_05 : fastRejected smallTarget 7 frame37.2 block37_05 = true := by
  decide +kernel

def block37_06 : List Frame := [
  (wire179, [wire062, wire158, wire179, wire206, wire279, wire302, wire358])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject37_06 : fastRejected smallTarget 7 frame37.2 block37_06 = true := by
  decide +kernel

def children37 : List Frame := ([block37_00, block37_01, block37_02, block37_03, block37_04, block37_05, block37_06] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match37 :
    branchRows smallTarget 7 frame37.1 smallRaw frame37.2 = children37 := by decide +kernel

theorem rejected37 : fastRejected smallTarget 7 frame37.2 children37 = true := by
  simp only [children37, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject37_00, reject37_01, reject37_02, reject37_03, reject37_04, reject37_05, reject37_06] <;> rfl

theorem close37 (k : Nat) (hk : k ≤ 8) (hn : frame37.2.Nodup) :
    ¬Tagged smallTarget k frame37.2.toFinset frame37.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame37.1) (w := frame37.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match37] at hv
  exact closeTaggedLeaf smallRise rejected37 v hv l hle hnd

def frame38 : Frame := (wire179, [wire062, wire158, wire179, wire206, wire279, wire302])

def block38_00 : List Frame := [
  (wire018, [wire018, wire062, wire158, wire206, wire279, wire302]),
  (wire018, [wire018, wire062, wire158, wire179, wire206, wire279, wire302]),
  (wire184, [wire062, wire158, wire184, wire206, wire279, wire302]),
  (wire184, [wire062, wire158, wire179, wire184, wire206, wire279, wire302]),
  (wire047, [wire047, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject38_00 : fastRejected smallTarget 7 frame38.2 block38_00 = true := by
  decide +kernel

def block38_01 : List Frame := [
  (wire047, [wire047, wire062, wire158, wire179, wire206, wire279, wire302]),
  (wire178, [wire062, wire158, wire178, wire206, wire279, wire302]),
  (wire178, [wire062, wire158, wire178, wire179, wire206, wire279, wire302]),
  (wire217, [wire062, wire158, wire179, wire206, wire217, wire279, wire302]),
  (wire198, [wire062, wire158, wire179, wire198, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject38_01 : fastRejected smallTarget 7 frame38.2 block38_01 = true := by
  decide +kernel

def block38_02 : List Frame := [
  (wire288, [wire062, wire158, wire179, wire206, wire279, wire288, wire302]),
  (wire270, [wire062, wire158, wire179, wire206, wire270, wire279, wire302]),
  (wire310, [wire062, wire158, wire179, wire206, wire279, wire302, wire310]),
  (wire291, [wire062, wire158, wire179, wire206, wire279, wire291, wire302]),
  (wire065, [wire062, wire065, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject38_02 : fastRejected smallTarget 7 frame38.2 block38_02 = true := by
  decide +kernel

def block38_03 : List Frame := [
  (wire065, [wire062, wire065, wire158, wire179, wire206, wire279, wire302]),
  (wire226, [wire062, wire206, wire226, wire279, wire302]),
  (wire226, [wire062, wire179, wire206, wire226, wire279, wire302]),
  (wire226, [wire062, wire158, wire206, wire226, wire279, wire302]),
  (wire226, [wire062, wire158, wire179, wire206, wire226, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject38_03 : fastRejected smallTarget 7 frame38.2 block38_03 = true := by
  decide +kernel

def block38_04 : List Frame := [
  (wire147, [wire062, wire147, wire206, wire279, wire302]),
  (wire147, [wire062, wire147, wire179, wire206, wire279, wire302]),
  (wire147, [wire062, wire147, wire158, wire206, wire279, wire302]),
  (wire147, [wire062, wire147, wire158, wire179, wire206, wire279, wire302]),
  (wire173, [wire062, wire158, wire173, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject38_04 : fastRejected smallTarget 7 frame38.2 block38_04 = true := by
  decide +kernel

def block38_05 : List Frame := [
  (wire173, [wire062, wire158, wire173, wire179, wire206, wire279, wire302]),
  (wire227, [wire062, wire158, wire179, wire227, wire279, wire302]),
  (wire227, [wire062, wire158, wire179, wire206, wire227, wire279, wire302]),
  (wire340, [wire062, wire158, wire179, wire206, wire279, wire302, wire340]),
  (wire261, [wire062, wire158, wire179, wire206, wire261, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject38_05 : fastRejected smallTarget 7 frame38.2 block38_05 = true := by
  decide +kernel

def block38_06 : List Frame := [
  (wire334, [wire062, wire158, wire179, wire206, wire279, wire302, wire334]),
  (wire234, [wire062, wire158, wire179, wire206, wire234, wire279, wire302]),
  (wire099, [wire062, wire099, wire158, wire206, wire279, wire302]),
  (wire099, [wire062, wire099, wire158, wire179, wire279, wire302]),
  (wire099, [wire062, wire099, wire158, wire179, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject38_06 : fastRejected smallTarget 7 frame38.2 block38_06 = true := by
  decide +kernel

def block38_07 : List Frame := [
  (wire075, [wire062, wire075, wire158, wire206, wire279, wire302]),
  (wire075, [wire062, wire075, wire158, wire179, wire206, wire279, wire302]),
  (wire346, [wire062, wire158, wire206, wire279, wire302, wire346]),
  (wire346, [wire062, wire158, wire179, wire206, wire279, wire302, wire346]),
  (wire171, [wire062, wire158, wire171, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject38_07 : fastRejected smallTarget 7 frame38.2 block38_07 = true := by
  decide +kernel

def block38_08 : List Frame := [
  (wire171, [wire062, wire158, wire171, wire179, wire206, wire279, wire302]),
  (wire256, [wire062, wire158, wire206, wire256, wire279, wire302]),
  (wire256, [wire062, wire158, wire179, wire206, wire256, wire279, wire302]),
  (wire358, [wire062, wire158, wire206, wire279, wire302, wire358]),
  (wire358, [wire062, wire158, wire179, wire206, wire279, wire358])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject38_08 : fastRejected smallTarget 7 frame38.2 block38_08 = true := by
  decide +kernel

def block38_09 : List Frame := [
  (wire358, [wire062, wire158, wire179, wire206, wire279, wire302, wire358]),
  (wire359, [wire062, wire158, wire179, wire206, wire279, wire302, wire359]),
  (wire188, [wire062, wire158, wire179, wire188, wire206, wire279, wire302]),
  (wire243, [wire062, wire158, wire179, wire206, wire243, wire279, wire302]),
  (wire240, [wire062, wire158, wire179, wire240, wire279])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject38_09 : fastRejected smallTarget 7 frame38.2 block38_09 = true := by
  decide +kernel

def block38_10 : List Frame := [
  (wire240, [wire062, wire158, wire179, wire240, wire279, wire302]),
  (wire240, [wire062, wire158, wire179, wire206, wire240, wire279]),
  (wire240, [wire062, wire158, wire179, wire206, wire240, wire279, wire302]),
  (wire251, [wire062, wire158, wire179, wire206, wire251, wire279, wire302]),
  (wire321, [wire062, wire158, wire179, wire206, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject38_10 : fastRejected smallTarget 7 frame38.2 block38_10 = true := by
  decide +kernel

def children38 : List Frame := ([block38_00, block38_01, block38_02, block38_03, block38_04, block38_05, block38_06, block38_07, block38_08, block38_09, block38_10] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match38 :
    branchRows smallTarget 7 frame38.1 smallRaw frame38.2 = children38 := by decide +kernel

theorem rejected38 : fastRejected smallTarget 7 frame38.2 children38 = true := by
  simp only [children38, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject38_00, reject38_01, reject38_02, reject38_03, reject38_04, reject38_05, reject38_06, reject38_07, reject38_08, reject38_09, reject38_10] <;> rfl

theorem close38 (k : Nat) (hk : k ≤ 8) (hn : frame38.2.Nodup) :
    ¬Tagged smallTarget k frame38.2.toFinset frame38.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame38.1) (w := frame38.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match38] at hv
  exact closeTaggedLeaf smallRise rejected38 v hv l hle hnd

def frame39 : Frame := (wire240, [wire062, wire158, wire206, wire240, wire279, wire302])

def block39_00 : List Frame := [
  (wire037, [wire037, wire062, wire158, wire206, wire279, wire302]),
  (wire037, [wire037, wire062, wire158, wire206, wire240, wire279, wire302]),
  (wire248, [wire062, wire158, wire206, wire248, wire279, wire302]),
  (wire248, [wire062, wire158, wire206, wire240, wire248, wire279, wire302]),
  (wire028, [wire028, wire062, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject39_00 : fastRejected smallTarget 7 frame39.2 block39_00 = true := by
  decide +kernel

def block39_01 : List Frame := [
  (wire028, [wire028, wire062, wire158, wire206, wire240, wire279, wire302]),
  (wire230, [wire062, wire158, wire206, wire230, wire279, wire302]),
  (wire230, [wire062, wire158, wire206, wire230, wire240, wire279, wire302]),
  (wire288, [wire062, wire158, wire206, wire240, wire279, wire288, wire302]),
  (wire270, [wire062, wire158, wire206, wire240, wire270, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject39_01 : fastRejected smallTarget 7 frame39.2 block39_01 = true := by
  decide +kernel

def block39_02 : List Frame := [
  (wire310, [wire062, wire158, wire206, wire240, wire279, wire302, wire310]),
  (wire291, [wire062, wire158, wire206, wire240, wire279, wire291, wire302]),
  (wire032, [wire032, wire062, wire158, wire206, wire279, wire302]),
  (wire032, [wire032, wire062, wire158, wire206, wire240, wire279, wire302]),
  (wire333, [wire062, wire158, wire206, wire279, wire302, wire333])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject39_02 : fastRejected smallTarget 7 frame39.2 block39_02 = true := by
  decide +kernel

def block39_03 : List Frame := [
  (wire333, [wire062, wire158, wire206, wire240, wire279, wire302, wire333]),
  (wire150, [wire062, wire150, wire158, wire206, wire279, wire302]),
  (wire150, [wire062, wire150, wire158, wire206, wire240, wire279, wire302]),
  (wire233, [wire062, wire158, wire206, wire233, wire279, wire302]),
  (wire233, [wire062, wire158, wire206, wire233, wire240, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject39_03 : fastRejected smallTarget 7 frame39.2 block39_03 = true := by
  decide +kernel

def block39_04 : List Frame := [
  (wire340, [wire062, wire158, wire206, wire240, wire279, wire302, wire340]),
  (wire261, [wire062, wire158, wire206, wire240, wire261, wire279, wire302]),
  (wire334, [wire062, wire158, wire206, wire240, wire279, wire302, wire334]),
  (wire358, [wire062, wire158, wire240, wire279, wire302, wire358]),
  (wire358, [wire062, wire158, wire206, wire279, wire302, wire358])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject39_04 : fastRejected smallTarget 7 frame39.2 block39_04 = true := by
  decide +kernel

def block39_05 : List Frame := [
  (wire358, [wire062, wire158, wire206, wire240, wire279, wire302, wire358]),
  (wire359, [wire062, wire158, wire206, wire240, wire279, wire302, wire359]),
  (wire243, [wire062, wire158, wire206, wire240, wire243, wire279, wire302]),
  (wire239, [wire062, wire158, wire206, wire239, wire279, wire302]),
  (wire239, [wire062, wire158, wire206, wire239, wire240, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject39_05 : fastRejected smallTarget 7 frame39.2 block39_05 = true := by
  decide +kernel

def block39_06 : List Frame := [
  (wire282, [wire062, wire158, wire206, wire279, wire282, wire302]),
  (wire282, [wire062, wire158, wire206, wire240, wire279, wire282, wire302]),
  (wire007, [wire007, wire062, wire158, wire206, wire279, wire302]),
  (wire007, [wire007, wire062, wire158, wire206, wire240, wire279, wire302]),
  (wire083, [wire062, wire083, wire158, wire206, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject39_06 : fastRejected smallTarget 7 frame39.2 block39_06 = true := by
  decide +kernel

def block39_07 : List Frame := [
  (wire083, [wire062, wire083, wire158, wire206, wire240, wire279, wire302]),
  (wire099, [wire062, wire099, wire158, wire206, wire279, wire302]),
  (wire099, [wire062, wire099, wire158, wire206, wire240, wire279]),
  (wire099, [wire062, wire099, wire158, wire206, wire240, wire279, wire302]),
  (wire251, [wire062, wire158, wire206, wire240, wire251, wire279, wire302])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject39_07 : fastRejected smallTarget 7 frame39.2 block39_07 = true := by
  decide +kernel

def block39_08 : List Frame := [
  (wire321, [wire062, wire158, wire206, wire240, wire279, wire302, wire321])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem reject39_08 : fastRejected smallTarget 7 frame39.2 block39_08 = true := by
  decide +kernel

def children39 : List Frame := ([block39_00, block39_01, block39_02, block39_03, block39_04, block39_05, block39_06, block39_07, block39_08] : List (List Frame)).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem match39 :
    branchRows smallTarget 7 frame39.1 smallRaw frame39.2 = children39 := by decide +kernel

theorem rejected39 : fastRejected smallTarget 7 frame39.2 children39 = true := by
  simp only [children39, List.flatten_cons, List.flatten_nil, fastRejected_append,
    Bool.true_and, reject39_00, reject39_01, reject39_02, reject39_03, reject39_04, reject39_05, reject39_06, reject39_07, reject39_08] <;> rfl

theorem close39 (k : Nat) (hk : k ≤ 8) (hn : frame39.2.Nodup) :
    ¬Tagged smallTarget k frame39.2.toFinset frame39.1 smallRaw.toFinset := by
  apply closeTagged (budget := 7) (before := smallRaw) (prev := frame39.1) (w := frame39.2)
    smallRise (by decide +kernel) ?_ k hk hn
  intro v hv l hle hnd
  rw [match39] at hv
  exact closeTaggedLeaf smallRise rejected39 v hv l hle hnd

def frames : List Frame := [frame00, frame01, frame02, frame03, frame04, frame05, frame06, frame07, frame08, frame09, frame10, frame11, frame12, frame13, frame14, frame15, frame16, frame17, frame18, frame19, frame20, frame21, frame22, frame23, frame24, frame25, frame26, frame27, frame28, frame29, frame30, frame31, frame32, frame33, frame34, frame35, frame36, frame37, frame38, frame39]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem firstMatch : branchRows smallTarget 8 zero [] smallRaw = frames := by decide +kernel

theorem allFrames (v : Frame) (hv : v ∈ frames) (k : Nat) (hk : k ≤ 8) (hn : v.2.Nodup) :
    ¬Tagged smallTarget k v.2.toFinset v.1 smallRaw.toFinset := by
  simp only [frames, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close00 k hk hn
  · exact close01 k hk hn
  · exact close02 k hk hn
  · exact close03 k hk hn
  · exact close04 k hk hn
  · exact close05 k hk hn
  · exact close06 k hk hn
  · exact close07 k hk hn
  · exact close08 k hk hn
  · exact close09 k hk hn
  · exact close10 k hk hn
  · exact close11 k hk hn
  · exact close12 k hk hn
  · exact close13 k hk hn
  · exact close14 k hk hn
  · exact close15 k hk hn
  · exact close16 k hk hn
  · exact close17 k hk hn
  · exact close18 k hk hn
  · exact close19 k hk hn
  · exact close20 k hk hn
  · exact close21 k hk hn
  · exact close22 k hk hn
  · exact close23 k hk hn
  · exact close24 k hk hn
  · exact close25 k hk hn
  · exact close26 k hk hn
  · exact close27 k hk hn
  · exact close28 k hk hn
  · exact close29 k hk hn
  · exact close30 k hk hn
  · exact close31 k hk hn
  · exact close32 k hk hn
  · exact close33 k hk hn
  · exact close34 k hk hn
  · exact close35 k hk hn
  · exact close36 k hk hn
  · exact close37 k hk hn
  · exact close38 k hk hn
  · exact close39 k hk hn

theorem impossibleNine : Impossible true smallTarget 9 smallRaw.toFinset := by
  intro k hk hlive
  have ht := canonical_live k smallRaw.toFinset hlive
  apply closeTagged (budget := 8) (before := []) smallRise (by decide +kernel) ?_
    k hk (by decide +kernel) ht
  intro v hv j hj hn
  rw [firstMatch] at hv
  exact allFrames v hv j hj hn

end PEqualNP.Outside.V_meta_127312__k13

theorem PEqualNP.Outside.V_meta_127312__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45093168192749548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45093168192749548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127312__k13.witness_upper,
    PEqualNP.Outside.V_meta_127312__k13.exact_lower PEqualNP.Outside.V_meta_127312__k13.impossibleNine⟩
