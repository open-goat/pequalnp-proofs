import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119506.SmallBody.Model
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

def inputs : List Sig := [((((((((((8938 * 1000000000000000 + 538619961731399) * 1000000000000000 + 716016665470564) * 1000000000000000 + 84986243880394) * 1000000000000000 + 928918482374295) * 1000000000000000 + 814509353382364) * 1000000000000000 + 651201249532111) * 1000000000000000 + 268951793354572) * 1000000000000000 + 124324033902502) * 1000000000000000 + 588541297713297) * 1000000000000000 + 622432670722730),((((((((((10726 * 1000000000000000 + 246343954077679) * 1000000000000000 + 659219998564676) * 1000000000000000 + 901983492656473) * 1000000000000000 + 914702178849154) * 1000000000000000 + 977411224058837) * 1000000000000000 + 581441499438533) * 1000000000000000 + 522742152025486) * 1000000000000000 + 549188840683003) * 1000000000000000 + 106249557255957) * 1000000000000000 + 146919204867276),((((((((((12619 * 1000000000000000 + 113345828326681) * 1000000000000000 + 952023527723149) * 1000000000000000 + 296451167831145) * 1000000000000000 + 782002563351947) * 1000000000000000 + 32248498892750) * 1000000000000000 + 95813528751215) * 1000000000000000 + 909108414147631) * 1000000000000000 + 234339812568238) * 1000000000000000 + 948528890889361) * 1000000000000000 + 349316711608560),((((((((((13355 * 1000000000000000 + 637471071225126) * 1000000000000000 + 423931515722554) * 1000000000000000 + 897411352724014) * 1000000000000000 + 212858744092333) * 1000000000000000 + 45803858750303) * 1000000000000000 + 603351283347590) * 1000000000000000 + 378511628981150) * 1000000000000000 + 567083381395178) * 1000000000000000 + 964979993470452) * 1000000000000000 + 478654262869760),((((((((((13407 * 1000000000000000 + 603346151304507) * 1000000000000000 + 647333602124270) * 1000000000000000 + 744930157291580) * 1000000000000000 + 986197148043437) * 1000000000000000 + 687863763597662) * 1000000000000000 + 2711256755796) * 1000000000000000 + 972443613438635) * 1000000000000000 + 551055889478487) * 1000000000000000 + 182262900810351) * 1000000000000000 + 549134401372160),((((((((((13407 * 1000000000000000 + 807926820848549) * 1000000000000000 + 984871490950625) * 1000000000000000 + 460264621687587) * 1000000000000000 + 329935306297008) * 1000000000000000 + 442977448960781) * 1000000000000000 + 863686381587396) * 1000000000000000 + 241115434734742) * 1000000000000000 + 314166555940848) * 1000000000000000 + 600484775015044) * 1000000000000000 + 616064818216960),((((((((((13407 * 1000000000000000 + 807929942597098) * 1000000000000000 + 847186273910239) * 1000000000000000 + 236969444018900) * 1000000000000000 + 783322580063136) * 1000000000000000 + 98668673514857) * 1000000000000000 + 287274768220802) * 1000000000000000 + 268387129003177) * 1000000000000000 + 701362428774192) * 1000000000000000 + 761570871467260) * 1000000000000000 + 109520434626560),((((((((((13407 * 1000000000000000 + 807929942597099) * 1000000000000000 + 574024998205846) * 1000000000000000 + 127439963814395) * 1000000000000000 + 998898511282403) * 1000000000000000 + 621620416268583) * 1000000000000000 + 29620646167694) * 1000000000000000 + 378705270794824) * 1000000000000000 + 322841769944638) * 1000000000000000 + 336182637648515) * 1000000000000000 + 27502377205760),((((((((((13407 * 1000000000000000 + 807929942597099) * 1000000000000000 + 574024998205846) * 1000000000000000 + 127479365820592) * 1000000000000000 + 393377723561443) * 1000000000000000 + 721764030073431) * 1000000000000000 + 184712636981971) * 1000000000000000 + 479856705023170) * 1000000000000000 + 278632780869088) * 1000000000000000 + 242247907112362) * 1000000000000000 + 425735876444160)]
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
  (n*(n+971)) % 2305843009213693951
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

end PEqualNP.Outside.L_meta_119506.SmallBody.Model

namespace PEqualNP.Outside.L_meta_119506.SmallBody
open PEqualNP.Outside.L_meta_119506.SmallBody.Model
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

def SB : Nat := 5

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

def mirrorSteps : List Move := []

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

end PEqualNP.Outside.L_meta_119506.SmallBody

namespace PEqualNP.Outside.L_meta_119506.SmallBody
open PEqualNP.Outside.L_meta_119506.SmallBody.Model
def s0K4 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s0N (k : Nat) : Nat :=
  match k with
  | 4 => 1
  | _ => 0
def s0R (k i : Nat) : Nat :=
  match k with
  | 4 => packedAt s0K4 (i*5) 5
  | _ => 0
def s0I (k h : Nat) : Nat :=
  match k with
  | 4 => packedAt s0K4 (6+((h/1+packedAt s0K4 (5+(h % 1)*1) 1) % 2)*1) 1
  | _ => 0
def s0Pos : Nat → Bits
  | 1 => (((5 * 1000000000000000 + 698178599020453) * 1000000000000000 + 742516825433914) * 1000000000000000 + 512453696507903)
  | 2 => ((356464152251189 * 1000000000000000 + 300971505540856) * 1000000000000000 + 511478751720140)
  | 3 => ((356811242943416 * 1000000000000000 + 625518095173868) * 1000000000000000 + 35323503805199)
  | 4 => (((5 * 1000000000000000 + 352178847979654) * 1000000000000000 + 37420632081036) * 1000000000000000 + 437137869505520)
  | 5 => (((5 * 1000000000000000 + 708990770491532) * 1000000000000000 + 545093955538137) * 1000000000000000 + 550228910242816)
  | _ => 0
def s0Neg : Nat → Bits
  | 1 => ((725493578556439 * 1000000000000000 + 369231497931346) * 1000000000000000 + 902930864227413)
  | 2 => (((2 * 1000000000000000 + 254538376638191) * 1000000000000000 + 989556374392353) * 1000000000000000 + 403392689328844)
  | 3 => (((2 * 1000000000000000 + 991223675105386) * 1000000000000000 + 707038066613982) * 1000000000000000 + 287592712995594)
  | 4 => (((4 * 1000000000000000 + 380972682407440) * 1000000000000000 + 291160313154355) * 1000000000000000 + 954486922183584)
  | 5 => ((184155712752837 * 1000000000000000 + 640830178777896) * 1000000000000000 + 975250469758976)
  | _ => 0
def s0Atlas : Atlas := ⟨4,rawDecor 62 s0Pos s0Neg, ((((((((((13407 * 1000000000000000 + 194159214021063) * 1000000000000000 + 832457100694029) * 1000000000000000 + 15906583714471) * 1000000000000000 + 48191444254500) * 1000000000000000 + 114204314361085) * 1000000000000000 + 806860255995612) * 1000000000000000 + 408577944691899) * 1000000000000000 + 934505858803821) * 1000000000000000 + 996049475618354) * 1000000000000000 + 472614292671488), s0N, s0R, (fun _ _ => 0), s0I⟩
end PEqualNP.Outside.L_meta_119506.SmallBody
namespace PEqualNP.Outside.L_meta_119506.SmallBody
open PEqualNP.Outside.L_meta_119506.SmallBody.Model
def s1K4 : Nat → Nat
  | 0 => 0xf
  | _ => 0
def s1K3 : Nat → Nat
  | 0 => ((2659429 * 1000000000000000 + 547309420004790) * 1000000000000000 + 839639614219553)
  | _ => 0
def s1K2 : Nat → Nat
  | 0 => 0x2950a21
  | _ => 0
def s1N (k : Nat) : Nat :=
  match k with
  | 4 => 1
  | 3 => 5
  | 2 => 1
  | _ => 0
def s1R (k i : Nat) : Nat :=
  match k with
  | 4 => packedAt s1K4 (i*4) 4
  | 3 => packedAt s1K3 (i*15) 15
  | 2 => packedAt s1K2 (i*26) 26
  | _ => 0
def s1I (k h : Nat) : Nat :=
  match k with
  | 4 => packedAt s1K4 (5+((h/1+packedAt s1K4 (4+(h % 1)*1) 1) % 2)*1) 1
  | 3 => packedAt s1K3 (79+((h/1+packedAt s1K3 (75+(h % 1)*4) 4) % 11)*4) 4
  | 2 => packedAt s1K2 (27+((h/1+packedAt s1K2 (26+(h % 1)*1) 1) % 2)*1) 1
  | _ => 0
def s1Pos : Nat → Bits
  | 0 => (((5 * 1000000000000000 + 708990770823839) * 1000000000000000 + 524233143877509) * 1000000000000000 + 75061619814527)
  | 2 => (((5 * 1000000000000000 + 708990770823839) * 1000000000000000 + 524233143877617) * 1000000000000000 + 306938388199827)
  | 3 => 0xe7fe073fe07ce1c
  | 5 => 0xfbfff83fff80fe0
  | _ => 0
def s1Neg : Nat → Bits
  | 0 => (((5 * 1000000000000000 + 708990770823839) * 1000000000000000 + 524233143876934) * 1000000000000000 + 452700516515877)
  | 2 => 0x289509244a2a892
  | 3 => 0x19115069424aa18
  | 5 => 0x60002921000540
  | _ => 0
def s1Atlas : Atlas := ⟨4,rawDecor 45 s1Pos s1Neg, ((((((((((13406 * 1000000000000000 + 784978727827605) * 1000000000000000 + 501836484304608) * 1000000000000000 + 608454729273170) * 1000000000000000 + 960583282333920) * 1000000000000000 + 748389564254300) * 1000000000000000 + 994403804181407) * 1000000000000000 + 464867532609226) * 1000000000000000 + 903948271131449) * 1000000000000000 + 19940766922316) * 1000000000000000 + 91902111296160), s1N, s1R, (fun _ _ => 0), s1I⟩
end PEqualNP.Outside.L_meta_119506.SmallBody
namespace PEqualNP.Outside.L_meta_119506.SmallBody
open PEqualNP.Outside.L_meta_119506.SmallBody.Model
def s2K4 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s2N (k : Nat) : Nat :=
  match k with
  | 4 => 1
  | _ => 0
def s2R (k i : Nat) : Nat :=
  match k with
  | 4 => packedAt s2K4 (i*5) 5
  | _ => 0
def s2I (k h : Nat) : Nat :=
  match k with
  | 4 => packedAt s2K4 (6+((h/1+packedAt s2K4 (5+(h % 1)*1) 1) % 2)*1) 1
  | _ => 0
def s2Pos : Nat → Bits
  | 0 => (((1 * 1000000000000000 + 343578988726379) * 1000000000000000 + 200052456785872) * 1000000000000000 + 809269554395027)
  | 1 => (((1 * 1000000000000000 + 422366692923214) * 1000000000000000 + 603302532283895) * 1000000000000000 + 868095704713724)
  | 3 => (((4 * 1000000000000000 + 282439965792268) * 1000000000000000 + 963553159862581) * 1000000000000000 + 665602359135775)
  | 4 => (((5 * 1000000000000000 + 708293872557154) * 1000000000000000 + 471547267817227) * 1000000000000000 + 762499015151584)
  | 5 => (((5 * 1000000000000000 + 708990770803070) * 1000000000000000 + 337108489577102) * 1000000000000000 + 951829141975040)
  | _ => 0
def s2Neg : Nat → Bits
  | 0 => (((2 * 1000000000000000 + 978592805123372) * 1000000000000000 + 142221211183181) * 1000000000000000 + 887423229006737)
  | 1 => ((191042878998600 * 1000000000000000 + 226798843256946) * 1000000000000000 + 833902555709620)
  | 3 => ((47574878098257 * 1000000000000000 + 8789793176571) * 1000000000000000 + 322227138628618)
  | 4 => (((3 * 1000000000000000 + 281032237687371) * 1000000000000000 + 818633005848211) * 1000000000000000 + 159177930215232)
  | 5 => ((713995440015264 * 1000000000000000 + 906165547993350) * 1000000000000000 + 942925333504000)
  | _ => 0
def s2Atlas : Atlas := ⟨4,rawDecor 59 s2Pos s2Neg, ((((((((((13404 * 1000000000000000 + 329899142245791) * 1000000000000000 + 15248035710068) * 1000000000000000 + 261057929228014) * 1000000000000000 + 190780651633480) * 1000000000000000 + 606282695649253) * 1000000000000000 + 299016594428698) * 1000000000000000 + 916510961461867) * 1000000000000000 + 282644571734908) * 1000000000000000 + 525338693812657) * 1000000000000000 + 589965751643648), s2N, s2R, (fun _ _ => 0), s2I⟩
end PEqualNP.Outside.L_meta_119506.SmallBody
namespace PEqualNP.Outside.L_meta_119506.SmallBody
open PEqualNP.Outside.L_meta_119506.SmallBody.Model
def s3K4 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s3N (k : Nat) : Nat :=
  match k with
  | 4 => 1
  | _ => 0
def s3R (k i : Nat) : Nat :=
  match k with
  | 4 => packedAt s3K4 (i*5) 5
  | _ => 0
def s3I (k h : Nat) : Nat :=
  match k with
  | 4 => packedAt s3K4 (6+((h/1+packedAt s3K4 (5+(h % 1)*1) 1) % 2)*1) 1
  | _ => 0
def s3Pos : Nat → Bits
  | 0 => ((354196153993301 * 1000000000000000 + 216507395918139) * 1000000000000000 + 990028246397903)
  | 1 => (((5 * 1000000000000000 + 396606451427548) * 1000000000000000 + 192953487109637) * 1000000000000000 + 690895375125756)
  | 2 => ((44601150446920 * 1000000000000000 + 828458417405428) * 1000000000000000 + 802079335255823)
  | 4 => (((5 * 1000000000000000 + 664389280759084) * 1000000000000000 + 652974483830719) * 1000000000000000 + 617672338739184)
  | 5 => (((5 * 1000000000000000 + 708990770491532) * 1000000000000000 + 535190435223850) * 1000000000000000 + 567380060073984)
  | _ => 0
def s3Neg : Nat → Bits
  | 0 => (((3 * 1000000000000000 + 660485905482054) * 1000000000000000 + 566353563742447) * 1000000000000000 + 187953787670981)
  | 1 => (((2 * 1000000000000000 + 236015212327002) * 1000000000000000 + 375389297795724) * 1000000000000000 + 947514655851612)
  | 2 => (((1 * 1000000000000000 + 617555418959886) * 1000000000000000 + 736548637040684) * 1000000000000000 + 586884303293962)
  | 4 => (((3 * 1000000000000000 + 35146116849643) * 1000000000000000 + 188247525685509) * 1000000000000000 + 605112163601312)
  | 5 => ((23781824211630 * 1000000000000000 + 784021773850910) * 1000000000000000 + 918483313467392)
  | _ => 0
def s3Atlas : Atlas := ⟨4,rawDecor 55 s3Pos s3Neg, ((((((((((13355 * 1000000000000000 + 228290781272820) * 1000000000000000 + 637792299044216) * 1000000000000000 + 724418746456602) * 1000000000000000 + 297482755079492) * 1000000000000000 + 6306814136908) * 1000000000000000 + 533180847646407) * 1000000000000000 + 608824909132438) * 1000000000000000 + 223243632672834) * 1000000000000000 + 487673019296301) * 1000000000000000 + 726468032733344), s3N, s3R, (fun _ _ => 0), s3I⟩
end PEqualNP.Outside.L_meta_119506.SmallBody
namespace PEqualNP.Outside.L_meta_119506.SmallBody
open PEqualNP.Outside.L_meta_119506.SmallBody.Model
def s4K4 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s4N (k : Nat) : Nat :=
  match k with
  | 4 => 1
  | _ => 0
def s4R (k i : Nat) : Nat :=
  match k with
  | 4 => packedAt s4K4 (i*5) 5
  | _ => 0
def s4I (k h : Nat) : Nat :=
  match k with
  | 4 => packedAt s4K4 (6+((h/1+packedAt s4K4 (5+(h % 1)*1) 1) % 2)*1) 1
  | _ => 0
def s4Pos : Nat → Bits
  | 0 => ((339757292469656 * 1000000000000000 + 122343895588129) * 1000000000000000 + 294565591036735)
  | 1 => (((5 * 1000000000000000 + 357732593519610) * 1000000000000000 + 367595517431411) * 1000000000000000 + 785575151816140)
  | 2 => (((5 * 1000000000000000 + 703415924785885) * 1000000000000000 + 573443507868341) * 1000000000000000 + 569586390240783)
  | 3 => (((5 * 1000000000000000 + 708990430541553) * 1000000000000000 + 732633281122693) * 1000000000000000 + 298636974985200)
  | 5 => (((5 * 1000000000000000 + 708990770823758) * 1000000000000000 + 394604400677672) * 1000000000000000 + 638839978455040)
  | _ => 0
def s4Neg : Nat → Bits
  | 0 => ((22698562223754 * 1000000000000000 + 264683535311881) * 1000000000000000 + 997225170112789)
  | 1 => ((368796036475858 * 1000000000000000 + 191569939043604) * 1000000000000000 + 650939522827596)
  | 2 => ((769649394082434 * 1000000000000000 + 591118690642385) * 1000000000000000 + 907299857862154)
  | 3 => (((1 * 1000000000000000 + 518029595731685) * 1000000000000000 + 551106448677154) * 1000000000000000 + 806471905512096)
  | 5 => (((3 * 1000000000000000 + 35689110291164) * 1000000000000000 + 546791574367133) * 1000000000000000 + 37434849501184)
  | _ => 0
def s4Atlas : Atlas := ⟨4,rawDecor 47 s4Pos s4Neg, ((((((((((13407 * 1000000000000000 + 603339696022953) * 1000000000000000 + 719551045077671) * 1000000000000000 + 611074937167488) * 1000000000000000 + 538880762168581) * 1000000000000000 + 271268769469939) * 1000000000000000 + 328371443498344) * 1000000000000000 + 144115204875208) * 1000000000000000 + 929958714919770) * 1000000000000000 + 47622972484653) * 1000000000000000 + 637014948736672), s4N, s4R, (fun _ _ => 0), s4I⟩
end PEqualNP.Outside.L_meta_119506.SmallBody
namespace PEqualNP.Outside.L_meta_119506.SmallBody
open PEqualNP.Outside.L_meta_119506.SmallBody.Model
def s5K4 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s5N (k : Nat) : Nat :=
  match k with
  | 4 => 1
  | _ => 0
def s5R (k i : Nat) : Nat :=
  match k with
  | 4 => packedAt s5K4 (i*5) 5
  | _ => 0
def s5I (k h : Nat) : Nat :=
  match k with
  | 4 => packedAt s5K4 (6+((h/1+packedAt s5K4 (5+(h % 1)*1) 1) % 2)*1) 1
  | _ => 0
def s5Pos : Nat → Bits
  | 0 => ((356157304934183 * 1000000000000000 + 291205756655461) * 1000000000000000 + 397461220967231)
  | 1 => (((5 * 1000000000000000 + 363329136502807) * 1000000000000000 + 715979530592921) * 1000000000000000 + 486964627930572)
  | 2 => (((5 * 1000000000000000 + 697883953038474) * 1000000000000000 + 355040276947409) * 1000000000000000 + 556254686645775)
  | 3 => ((43556142804 * 1000000000000000 + 254671189750079) * 1000000000000000 + 483481089380336)
  | 4 => (((5 * 1000000000000000 + 708947214680874) * 1000000000000000 + 277935120679674) * 1000000000000000 + 699651433361408)
  | _ => 0
def s5Neg : Nat → Bits
  | 0 => (((3 * 1000000000000000 + 590465078004271) * 1000000000000000 + 23118423073262) * 1000000000000000 + 95501232292117)
  | 1 => ((781922778982206 * 1000000000000000 + 439396787644322) * 1000000000000000 + 70364061717836)
  | 2 => (((1 * 1000000000000000 + 565696704784728) * 1000000000000000 + 695448930998470) * 1000000000000000 + 40015875214858)
  | 3 => (((1 * 1000000000000000 + 700987886163666) * 1000000000000000 + 599631921326173) * 1000000000000000 + 756680656915104)
  | 4 => (((3 * 1000000000000000 + 41635449978844) * 1000000000000000 + 1399477869077) * 1000000000000000 + 138641354727424)
  | _ => 0
def s5Atlas : Atlas := ⟨4,rawDecor 31 s5Pos s5Neg, ((((((((((12513 * 1000000000000000 + 544650623954692) * 1000000000000000 + 322564071780883) * 1000000000000000 + 82506663480621) * 1000000000000000 + 168560454111128) * 1000000000000000 + 28372605709411) * 1000000000000000 + 154819240903942) * 1000000000000000 + 326489607740710) * 1000000000000000 + 905591517847783) * 1000000000000000 + 355749876745654) * 1000000000000000 + 603745856384672), s5N, s5R, (fun _ _ => 0), s5I⟩
end PEqualNP.Outside.L_meta_119506.SmallBody
namespace PEqualNP.Outside.L_meta_119506.SmallBody
open PEqualNP.Outside.L_meta_119506.SmallBody.Model
def gbK8 : Nat → Nat
  | 0 => 0x3f
  | _ => 0
def gbK7 : Nat → Nat
  | 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((51538989990 * 1000000000000000 + 882491984526241) * 1000000000000000 + 777366999328513) * 1000000000000000 + 279503819667670) * 1000000000000000 + 404661646064782) * 1000000000000000 + 922681041437560) * 1000000000000000 + 20166937138755) * 1000000000000000 + 755951047681690) * 1000000000000000 + 515142986949) * 1000000000000000 + 682515424947996) * 1000000000000000 + 362200645178737) * 1000000000000000 + 742725360313157) * 1000000000000000 + 768180225402125) * 1000000000000000 + 93442891739169) * 1000000000000000 + 365626746751446) * 1000000000000000 + 330602308280997) * 1000000000000000 + 637326901893525) * 1000000000000000 + 918080593649047) * 1000000000000000 + 273049018166105) * 1000000000000000 + 51542324419525) * 1000000000000000 + 447940955973119) * 1000000000000000 + 628419555247597) * 1000000000000000 + 571202057822145) * 1000000000000000 + 917512102817909) * 1000000000000000 + 378314430876446) * 1000000000000000 + 51047448486313) * 1000000000000000 + 243945487819012) * 1000000000000000 + 644375503623454) * 1000000000000000 + 40933030220332) * 1000000000000000 + 961061968668541) * 1000000000000000 + 826537895561182) * 1000000000000000 + 927149423009462) * 1000000000000000 + 51461606293463) * 1000000000000000 + 804934151707192) * 1000000000000000 + 426007013704814) * 1000000000000000 + 284672242107394) * 1000000000000000 + 419716050093257) * 1000000000000000 + 267736938573267) * 1000000000000000 + 890990275815695) * 1000000000000000 + 327480877600200) * 1000000000000000 + 707240879894368) * 1000000000000000 + 448995683248341) * 1000000000000000 + 122269139062905) * 1000000000000000 + 578137841454243) * 1000000000000000 + 480414447376043) * 1000000000000000 + 58918154698857) * 1000000000000000 + 481112641325747) * 1000000000000000 + 265154221075356) * 1000000000000000 + 839068544633701) * 1000000000000000 + 497297983155121) * 1000000000000000 + 528098053272177) * 1000000000000000 + 195983642426384)
  | _ => 0
def gbK6 : Nat → Nat
  | 0 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((691304 * 1000000000000000 + 299078586876293) * 1000000000000000 + 858133371623786) * 1000000000000000 + 328056179636893) * 1000000000000000 + 625914415194882) * 1000000000000000 + 634716643296489) * 1000000000000000 + 470618348239042) * 1000000000000000 + 25584308540015) * 1000000000000000 + 855520193910438) * 1000000000000000 + 627883581993490) * 1000000000000000 + 533452718762739) * 1000000000000000 + 859654496275615) * 1000000000000000 + 434783009171027) * 1000000000000000 + 456062690852773) * 1000000000000000 + 438745476366949) * 1000000000000000 + 557675349152177) * 1000000000000000 + 950026184085483) * 1000000000000000 + 116401351390432) * 1000000000000000 + 289385781210216) * 1000000000000000 + 784002426877994) * 1000000000000000 + 137240563403857) * 1000000000000000 + 690091584901506) * 1000000000000000 + 720147124024549) * 1000000000000000 + 164445064278069) * 1000000000000000 + 132451127717783) * 1000000000000000 + 417247806095465) * 1000000000000000 + 449301932479621) * 1000000000000000 + 577176191728856) * 1000000000000000 + 11125021215154) * 1000000000000000 + 563843987554030) * 1000000000000000 + 235095983008570) * 1000000000000000 + 191692007403960) * 1000000000000000 + 213837480303175) * 1000000000000000 + 506532889317581) * 1000000000000000 + 931661852528680) * 1000000000000000 + 1268652333933) * 1000000000000000 + 838946985709455) * 1000000000000000 + 528365480956268) * 1000000000000000 + 320999558876019) * 1000000000000000 + 832336557941141) * 1000000000000000 + 644218708148640) * 1000000000000000 + 136785645542904) * 1000000000000000 + 883706028587901) * 1000000000000000 + 209816930627269) * 1000000000000000 + 664052300285553) * 1000000000000000 + 130670342837187) * 1000000000000000 + 461134345078777) * 1000000000000000 + 613280668573306) * 1000000000000000 + 427349806452583) * 1000000000000000 + 242396276015455) * 1000000000000000 + 331268791610) * 1000000000000000 + 115573796854851) * 1000000000000000 + 71308374870840) * 1000000000000000 + 82379533584829) * 1000000000000000 + 254307548130983) * 1000000000000000 + 804689027225433) * 1000000000000000 + 950390048834040) * 1000000000000000 + 691923422301796) * 1000000000000000 + 541492380084514) * 1000000000000000 + 332696287587865) * 1000000000000000 + 851188262635348) * 1000000000000000 + 85726473277944) * 1000000000000000 + 130009532333551) * 1000000000000000 + 200971743851902) * 1000000000000000 + 455878994001985) * 1000000000000000 + 77938018079461) * 1000000000000000 + 312011231776) * 1000000000000000 + 664227907432064) * 1000000000000000 + 946024149171644) * 1000000000000000 + 418020286545019) * 1000000000000000 + 497878706448863) * 1000000000000000 + 493207264698216) * 1000000000000000 + 560232087701292) * 1000000000000000 + 728284277365121) * 1000000000000000 + 369139928207305) * 1000000000000000 + 542103538265189) * 1000000000000000 + 467237982736525) * 1000000000000000 + 161146675100222) * 1000000000000000 + 979303585863466) * 1000000000000000 + 59019125619940) * 1000000000000000 + 167003340320991) * 1000000000000000 + 649000644432561) * 1000000000000000 + 421195270642035) * 1000000000000000 + 237886427823539) * 1000000000000000 + 274007852842806) * 1000000000000000 + 951978777474974) * 1000000000000000 + 311719733028922) * 1000000000000000 + 553322493489996) * 1000000000000000 + 517803668447263) * 1000000000000000 + 393772895405702) * 1000000000000000 + 725680997858879) * 1000000000000000 + 777954238452581) * 1000000000000000 + 725932465396517) * 1000000000000000 + 814349339522952) * 1000000000000000 + 867048971980225) * 1000000000000000 + 59692957568114) * 1000000000000000 + 128946873105948) * 1000000000000000 + 686177569489275) * 1000000000000000 + 565697489243157) * 1000000000000000 + 365950453923923) * 1000000000000000 + 771716028426578) * 1000000000000000 + 370797537260056) * 1000000000000000 + 615173921231120) * 1000000000000000 + 730590608229564) * 1000000000000000 + 63996096574760) * 1000000000000000 + 141333735771589) * 1000000000000000 + 917356159963697) * 1000000000000000 + 98772743684902) * 1000000000000000 + 218937950059554) * 1000000000000000 + 11821234618509) * 1000000000000000 + 425517157991431) * 1000000000000000 + 766678650181433) * 1000000000000000 + 863381020348797) * 1000000000000000 + 339783993530170) * 1000000000000000 + 20892887571489) * 1000000000000000 + 884242820638946) * 1000000000000000 + 621296265602598) * 1000000000000000 + 341024759773794) * 1000000000000000 + 980631933541697) * 1000000000000000 + 798971722789164) * 1000000000000000 + 790123041957926) * 1000000000000000 + 775136513542512) * 1000000000000000 + 411042565666435) * 1000000000000000 + 458437455461431) * 1000000000000000 + 892277044140997) * 1000000000000000 + 704225913892239) * 1000000000000000 + 78625259754152) * 1000000000000000 + 924337531030321) * 1000000000000000 + 116473397944676) * 1000000000000000 + 873644605337546) * 1000000000000000 + 236875533090868) * 1000000000000000 + 69724340163040) * 1000000000000000 + 318960345744059) * 1000000000000000 + 792922309693478) * 1000000000000000 + 754296630234482) * 1000000000000000 + 23314178669960) * 1000000000000000 + 252926120831904) * 1000000000000000 + 531832589585) * 1000000000000000 + 433063985708018) * 1000000000000000 + 712497578803499) * 1000000000000000 + 610788617296112) * 1000000000000000 + 279121914668554) * 1000000000000000 + 953169880096508) * 1000000000000000 + 411043359723753) * 1000000000000000 + 720794204371970) * 1000000000000000 + 742258854688185) * 1000000000000000 + 183635732596226) * 1000000000000000 + 977287022637995) * 1000000000000000 + 623904532881640) * 1000000000000000 + 878629333063398) * 1000000000000000 + 196233514370194) * 1000000000000000 + 867990564513407) * 1000000000000000 + 182151258873508) * 1000000000000000 + 634628572998031) * 1000000000000000 + 733519516568143) * 1000000000000000 + 75696867981065) * 1000000000000000 + 575490634752930) * 1000000000000000 + 380134966425260) * 1000000000000000 + 923483374538006) * 1000000000000000 + 952484193230685) * 1000000000000000 + 833796226637272) * 1000000000000000 + 470508827214030) * 1000000000000000 + 926521981084216) * 1000000000000000 + 321802132825498) * 1000000000000000 + 538859749982224)
  | 1 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((254646 * 1000000000000000 + 849841150277922) * 1000000000000000 + 558905092866188) * 1000000000000000 + 806538566296259) * 1000000000000000 + 453144388569534) * 1000000000000000 + 390890063886235) * 1000000000000000 + 989411260363312) * 1000000000000000 + 314969262126904) * 1000000000000000 + 296370509862963) * 1000000000000000 + 239252908226947) * 1000000000000000 + 412249020552992) * 1000000000000000 + 884578050608952) * 1000000000000000 + 651713699623433) * 1000000000000000 + 217773443418350) * 1000000000000000 + 279173825304287) * 1000000000000000 + 275218419660262) * 1000000000000000 + 678620590468330) * 1000000000000000 + 958850943134940) * 1000000000000000 + 101236945584188) * 1000000000000000 + 806746043076865) * 1000000000000000 + 351005919757315) * 1000000000000000 + 58680884260801) * 1000000000000000 + 392210394792490) * 1000000000000000 + 326943129649836) * 1000000000000000 + 74507473842569) * 1000000000000000 + 512569682529052) * 1000000000000000 + 85994389425338) * 1000000000000000 + 508446311692533) * 1000000000000000 + 495069861175978) * 1000000000000000 + 61388603585428) * 1000000000000000 + 517579187121837) * 1000000000000000 + 381777332586918) * 1000000000000000 + 742112182425826) * 1000000000000000 + 496722876853803) * 1000000000000000 + 60360966329185) * 1000000000000000 + 631552830580003) * 1000000000000000 + 327026413293927) * 1000000000000000 + 862027617923144) * 1000000000000000 + 952106443167160) * 1000000000000000 + 670873352154252) * 1000000000000000 + 776124893241117) * 1000000000000000 + 982856678696262) * 1000000000000000 + 949511622832406) * 1000000000000000 + 473752669661302) * 1000000000000000 + 457622287059220) * 1000000000000000 + 5188447157362) * 1000000000000000 + 463059342103717) * 1000000000000000 + 807756907341) * 1000000000000000 + 266046841871961) * 1000000000000000 + 605236261396370) * 1000000000000000 + 608778098575165) * 1000000000000000 + 257788070870037) * 1000000000000000 + 315815137509213) * 1000000000000000 + 673782122433482) * 1000000000000000 + 360357808238065) * 1000000000000000 + 137524970880285) * 1000000000000000 + 565132070355028) * 1000000000000000 + 315718649372042) * 1000000000000000 + 485830198202691) * 1000000000000000 + 337981733460440) * 1000000000000000 + 869177577495303) * 1000000000000000 + 540185109073495) * 1000000000000000 + 706368601379792) * 1000000000000000 + 346961863545262) * 1000000000000000 + 862124832007631) * 1000000000000000 + 521703936233640) * 1000000000000000 + 225683430217615) * 1000000000000000 + 559943479295348) * 1000000000000000 + 808005238117372) * 1000000000000000 + 957204102061557) * 1000000000000000 + 289997352320049) * 1000000000000000 + 494682269865290) * 1000000000000000 + 84737869330316) * 1000000000000000 + 615946791099936) * 1000000000000000 + 242918489428186) * 1000000000000000 + 10154749436627) * 1000000000000000 + 780303926761300) * 1000000000000000 + 701512991508124) * 1000000000000000 + 289131934829641) * 1000000000000000 + 298814127123654) * 1000000000000000 + 866486165119002) * 1000000000000000 + 389322582399041) * 1000000000000000 + 706530938779678) * 1000000000000000 + 365770611346043) * 1000000000000000 + 13493421748779) * 1000000000000000 + 943332046189022) * 1000000000000000 + 173177522653378) * 1000000000000000 + 822134958651868) * 1000000000000000 + 581029522792663) * 1000000000000000 + 467035316451627) * 1000000000000000 + 368928264375743) * 1000000000000000 + 891673642065258) * 1000000000000000 + 256825129158394) * 1000000000000000 + 132891585688981) * 1000000000000000 + 199250941451266) * 1000000000000000 + 290302082346904) * 1000000000000000 + 357700205160632) * 1000000000000000 + 334989516598393) * 1000000000000000 + 594348918674930) * 1000000000000000 + 877398070178898) * 1000000000000000 + 478379021566689) * 1000000000000000 + 881677292082576) * 1000000000000000 + 741364495035105) * 1000000000000000 + 522425507942563) * 1000000000000000 + 327675465421026) * 1000000000000000 + 982304294721051) * 1000000000000000 + 510118404867423) * 1000000000000000 + 331136292499550) * 1000000000000000 + 556103930650608) * 1000000000000000 + 423617658954712) * 1000000000000000 + 909856462065226) * 1000000000000000 + 532776552957149) * 1000000000000000 + 467060425170506) * 1000000000000000 + 228571020560373) * 1000000000000000 + 751013980444251) * 1000000000000000 + 846460635451284) * 1000000000000000 + 902294526252860) * 1000000000000000 + 607839957471194) * 1000000000000000 + 581424714676808) * 1000000000000000 + 853737312006124) * 1000000000000000 + 888217930347868) * 1000000000000000 + 399468685767656) * 1000000000000000 + 158739019087730) * 1000000000000000 + 130358332538206) * 1000000000000000 + 396219595572272) * 1000000000000000 + 586215935855001) * 1000000000000000 + 408934828727830) * 1000000000000000 + 622926725110766) * 1000000000000000 + 423084127909027) * 1000000000000000 + 189721129109026) * 1000000000000000 + 845301284277862) * 1000000000000000 + 650472931324796) * 1000000000000000 + 18983061173727) * 1000000000000000 + 472334254936338) * 1000000000000000 + 428961886176347) * 1000000000000000 + 996577956382875) * 1000000000000000 + 994385542713790) * 1000000000000000 + 334135047282296) * 1000000000000000 + 886132465980753) * 1000000000000000 + 342118638869161) * 1000000000000000 + 399756702368499) * 1000000000000000 + 656556358985341) * 1000000000000000 + 429458157565635) * 1000000000000000 + 366782723826355) * 1000000000000000 + 978600331125821) * 1000000000000000 + 375181556825641) * 1000000000000000 + 45728821318239) * 1000000000000000 + 680090483833143) * 1000000000000000 + 645874405093438) * 1000000000000000 + 48234869771100) * 1000000000000000 + 597429691071453) * 1000000000000000 + 696838211547676) * 1000000000000000 + 903150362347070) * 1000000000000000 + 929286209927445) * 1000000000000000 + 721189883987860) * 1000000000000000 + 149603763526062) * 1000000000000000 + 46705205341886) * 1000000000000000 + 13263131570973) * 1000000000000000 + 754534740691918) * 1000000000000000 + 199166456449534) * 1000000000000000 + 52221037797783) * 1000000000000000 + 725429303717730) * 1000000000000000 + 337900905954354) * 1000000000000000 + 630413854173245) * 1000000000000000 + 326226937093618)
  | 2 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((140610 * 1000000000000000 + 488193088576196) * 1000000000000000 + 243501028308888) * 1000000000000000 + 511019341765054) * 1000000000000000 + 21080415238926) * 1000000000000000 + 816210274174351) * 1000000000000000 + 997873156702095) * 1000000000000000 + 674549985978255) * 1000000000000000 + 14201396469161) * 1000000000000000 + 255298991401080) * 1000000000000000 + 849103072275732) * 1000000000000000 + 566532474982597) * 1000000000000000 + 42161658421682) * 1000000000000000 + 121595211598774) * 1000000000000000 + 881269997901861) * 1000000000000000 + 716473284767821) * 1000000000000000 + 972712948356033) * 1000000000000000 + 892762863628228) * 1000000000000000 + 487814160578016) * 1000000000000000 + 151635621121189) * 1000000000000000 + 562132231944687) * 1000000000000000 + 658407472661397) * 1000000000000000 + 257271047551167) * 1000000000000000 + 877162915394909) * 1000000000000000 + 407964257920314) * 1000000000000000 + 292787958510482) * 1000000000000000 + 578994514408475) * 1000000000000000 + 75912721537075) * 1000000000000000 + 346684288851848) * 1000000000000000 + 406249758005017) * 1000000000000000 + 219346933888534) * 1000000000000000 + 718881536269279) * 1000000000000000 + 314824311489777) * 1000000000000000 + 296195123587836) * 1000000000000000 + 112562409261276) * 1000000000000000 + 384045482633209) * 1000000000000000 + 54073948152139) * 1000000000000000 + 804023996790231) * 1000000000000000 + 658362383110353) * 1000000000000000 + 648490396069679) * 1000000000000000 + 552328665177076) * 1000000000000000 + 751015968487536) * 1000000000000000 + 107236719894341) * 1000000000000000 + 681508465952261) * 1000000000000000 + 864920069467876) * 1000000000000000 + 539663276791618) * 1000000000000000 + 592901621758238) * 1000000000000000 + 899477064895806) * 1000000000000000 + 80180252777306) * 1000000000000000 + 889824786670959) * 1000000000000000 + 706798574008137) * 1000000000000000 + 116939928902857) * 1000000000000000 + 165536831572116) * 1000000000000000 + 694210114398420) * 1000000000000000 + 727705407918874) * 1000000000000000 + 164887644251238) * 1000000000000000 + 688129985780661) * 1000000000000000 + 115371864197280) * 1000000000000000 + 148246575582003) * 1000000000000000 + 464849278305647) * 1000000000000000 + 924774294546451) * 1000000000000000 + 872083164530048) * 1000000000000000 + 899111680412715) * 1000000000000000 + 755985164853389) * 1000000000000000 + 524186023682999) * 1000000000000000 + 348243182904867) * 1000000000000000 + 426575736758977) * 1000000000000000 + 779062179583154) * 1000000000000000 + 405993823217396) * 1000000000000000 + 678782731678709) * 1000000000000000 + 120090354200823) * 1000000000000000 + 422546275504441) * 1000000000000000 + 765578529234991) * 1000000000000000 + 115726624416389) * 1000000000000000 + 944350385408921) * 1000000000000000 + 433832599280157) * 1000000000000000 + 145069552539733) * 1000000000000000 + 573176495332123) * 1000000000000000 + 964840763981738) * 1000000000000000 + 308407683192032) * 1000000000000000 + 825949218424526) * 1000000000000000 + 68394698077531) * 1000000000000000 + 137813975718954) * 1000000000000000 + 608299827542365) * 1000000000000000 + 975519081334992) * 1000000000000000 + 397172873502116) * 1000000000000000 + 304362635130806) * 1000000000000000 + 701964396722047) * 1000000000000000 + 885335976719474) * 1000000000000000 + 857453142262202) * 1000000000000000 + 328040925359155) * 1000000000000000 + 677615390620926) * 1000000000000000 + 953107302486915) * 1000000000000000 + 996795490373446) * 1000000000000000 + 305628920168075) * 1000000000000000 + 155353012667244) * 1000000000000000 + 364644330969499) * 1000000000000000 + 237904466777305) * 1000000000000000 + 195396700273149) * 1000000000000000 + 835174629872903) * 1000000000000000 + 198185015800702) * 1000000000000000 + 199402874880575) * 1000000000000000 + 350817885096465) * 1000000000000000 + 553975210498229) * 1000000000000000 + 222082227089446) * 1000000000000000 + 174291259232927) * 1000000000000000 + 164360788869010) * 1000000000000000 + 920106000125281) * 1000000000000000 + 517320270150444) * 1000000000000000 + 848987197809833) * 1000000000000000 + 262092113207362) * 1000000000000000 + 381980980061083) * 1000000000000000 + 428767701353521) * 1000000000000000 + 695662970937329) * 1000000000000000 + 195939607054922) * 1000000000000000 + 482003848682797) * 1000000000000000 + 952908709704544) * 1000000000000000 + 209130483482655) * 1000000000000000 + 752592244453386) * 1000000000000000 + 226754245986983) * 1000000000000000 + 915222494700133) * 1000000000000000 + 491431231084147) * 1000000000000000 + 272673299747745) * 1000000000000000 + 657565084119817) * 1000000000000000 + 314800454469048) * 1000000000000000 + 225724729105429) * 1000000000000000 + 158770670290146) * 1000000000000000 + 532722914275391) * 1000000000000000 + 676424310178678) * 1000000000000000 + 669167638079579) * 1000000000000000 + 656502105699776) * 1000000000000000 + 501196625955022) * 1000000000000000 + 906757039911204) * 1000000000000000 + 844801630325782) * 1000000000000000 + 546565937589446) * 1000000000000000 + 89296504640476) * 1000000000000000 + 100455913947280) * 1000000000000000 + 581678091192786) * 1000000000000000 + 415788445734731) * 1000000000000000 + 940986433257960) * 1000000000000000 + 548418292821230) * 1000000000000000 + 879110899939332) * 1000000000000000 + 622047996648024) * 1000000000000000 + 655707988848246) * 1000000000000000 + 353193882647532) * 1000000000000000 + 371621019263152) * 1000000000000000 + 642799263825877) * 1000000000000000 + 984953462886840) * 1000000000000000 + 671547049374697) * 1000000000000000 + 320437220465208) * 1000000000000000 + 467854749679301) * 1000000000000000 + 226729728187889) * 1000000000000000 + 300669548821493) * 1000000000000000 + 904277072842411) * 1000000000000000 + 989498701171748) * 1000000000000000 + 587281913041313) * 1000000000000000 + 763344991237642) * 1000000000000000 + 714555318364616) * 1000000000000000 + 322302210595471) * 1000000000000000 + 764164402306159) * 1000000000000000 + 992156807718882) * 1000000000000000 + 230204028136485) * 1000000000000000 + 955531910782485) * 1000000000000000 + 416935583844616) * 1000000000000000 + 69036697100288)
  | 3 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1002044 * 1000000000000000 + 675966205999995) * 1000000000000000 + 739822795574445) * 1000000000000000 + 555814400556581) * 1000000000000000 + 563379847917727) * 1000000000000000 + 347658798525399) * 1000000000000000 + 222066609622642) * 1000000000000000 + 221538052318111) * 1000000000000000 + 621944232969917) * 1000000000000000 + 411655453845845) * 1000000000000000 + 106826314616225) * 1000000000000000 + 466662972917198) * 1000000000000000 + 649788061759177) * 1000000000000000 + 647463107655279) * 1000000000000000 + 530077255971472) * 1000000000000000 + 338262743879168) * 1000000000000000 + 237963572386032) * 1000000000000000 + 289190601136407) * 1000000000000000 + 24020077165425) * 1000000000000000 + 523627882962693) * 1000000000000000 + 991977018168572) * 1000000000000000 + 901490200616253) * 1000000000000000 + 788840403004206) * 1000000000000000 + 981479887904287) * 1000000000000000 + 518997806231646) * 1000000000000000 + 9799959167412) * 1000000000000000 + 853673091503905) * 1000000000000000 + 173179699640986) * 1000000000000000 + 454681143584928) * 1000000000000000 + 554251835300228) * 1000000000000000 + 491496857020968) * 1000000000000000 + 830238143739700) * 1000000000000000 + 379650842489728) * 1000000000000000 + 114157414957039) * 1000000000000000 + 849495738357749) * 1000000000000000 + 594033755610933) * 1000000000000000 + 474723986755979) * 1000000000000000 + 678548727105496) * 1000000000000000 + 151579608868599) * 1000000000000000 + 18596308609433) * 1000000000000000 + 691421193262036) * 1000000000000000 + 127848771384568) * 1000000000000000 + 809855790436668) * 1000000000000000 + 330436074064082) * 1000000000000000 + 970596398730687) * 1000000000000000 + 374892047452499) * 1000000000000000 + 405663376405546) * 1000000000000000 + 589296925550953) * 1000000000000000 + 508245140132976) * 1000000000000000 + 893737277952457) * 1000000000000000 + 657691154862661) * 1000000000000000 + 207974379523226) * 1000000000000000 + 114816752390688) * 1000000000000000 + 506962827155019) * 1000000000000000 + 938150554504996) * 1000000000000000 + 608610065312712) * 1000000000000000 + 339808852892966) * 1000000000000000 + 381051477887054) * 1000000000000000 + 80879371000645) * 1000000000000000 + 584467972943929) * 1000000000000000 + 277233867601900) * 1000000000000000 + 617787335366297) * 1000000000000000 + 210307656758683) * 1000000000000000 + 713404254982640) * 1000000000000000 + 751727611790172) * 1000000000000000 + 902091103093297) * 1000000000000000 + 680996940487589) * 1000000000000000 + 2728302726792) * 1000000000000000 + 3053274758022) * 1000000000000000 + 811854534763460) * 1000000000000000 + 815432207870449) * 1000000000000000 + 917525053960903) * 1000000000000000 + 481627633757704) * 1000000000000000 + 172039693468044) * 1000000000000000 + 33841916032313) * 1000000000000000 + 57578658726847) * 1000000000000000 + 445846516708261) * 1000000000000000 + 836113130219782) * 1000000000000000 + 966221870347356) * 1000000000000000 + 817218807070599) * 1000000000000000 + 662171325100060) * 1000000000000000 + 813408398368770) * 1000000000000000 + 148060024205009) * 1000000000000000 + 610486983180098) * 1000000000000000 + 710273419562750) * 1000000000000000 + 130738725464972) * 1000000000000000 + 185695342445106) * 1000000000000000 + 981551379364830) * 1000000000000000 + 947823476837811) * 1000000000000000 + 342548342786046) * 1000000000000000 + 425881278178307) * 1000000000000000 + 205576331821077) * 1000000000000000 + 364768908463445) * 1000000000000000 + 100392535493001) * 1000000000000000 + 133910926881799) * 1000000000000000 + 633610198483675) * 1000000000000000 + 79817793445023) * 1000000000000000 + 199249242677394) * 1000000000000000 + 32154655505980) * 1000000000000000 + 406831506747585) * 1000000000000000 + 22791868643577) * 1000000000000000 + 506959386561436) * 1000000000000000 + 634521781724386) * 1000000000000000 + 649494351928520) * 1000000000000000 + 700924847880372) * 1000000000000000 + 31266167184120) * 1000000000000000 + 796619263179275) * 1000000000000000 + 450744875495632) * 1000000000000000 + 234259659429113) * 1000000000000000 + 545828810308176) * 1000000000000000 + 223811692972000) * 1000000000000000 + 429036819931308) * 1000000000000000 + 311766820395671) * 1000000000000000 + 61857344710393) * 1000000000000000 + 722814051358663) * 1000000000000000 + 155781417682374) * 1000000000000000 + 568211092087118) * 1000000000000000 + 189987231590256) * 1000000000000000 + 39107719118775) * 1000000000000000 + 919587707393534) * 1000000000000000 + 395073576515370) * 1000000000000000 + 665355742191816) * 1000000000000000 + 399232116983204) * 1000000000000000 + 846991684231212) * 1000000000000000 + 458087855628140) * 1000000000000000 + 381255821380351) * 1000000000000000 + 737450215893187) * 1000000000000000 + 166501084482660) * 1000000000000000 + 371116113869823) * 1000000000000000 + 867079495088589) * 1000000000000000 + 24725010095395) * 1000000000000000 + 351378181986845) * 1000000000000000 + 865328301467264) * 1000000000000000 + 865553320047593) * 1000000000000000 + 34868261442925) * 1000000000000000 + 326362435020493) * 1000000000000000 + 881174541426469) * 1000000000000000 + 356241554256177) * 1000000000000000 + 525356765381000) * 1000000000000000 + 83233225375623) * 1000000000000000 + 112939404205079) * 1000000000000000 + 177010353445299) * 1000000000000000 + 6491579810058) * 1000000000000000 + 188624622084024) * 1000000000000000 + 269643140523657) * 1000000000000000 + 133438746364093) * 1000000000000000 + 433850835254391) * 1000000000000000 + 236918806089690) * 1000000000000000 + 359618864923775) * 1000000000000000 + 880899823234425) * 1000000000000000 + 162744219391957) * 1000000000000000 + 312880611790971) * 1000000000000000 + 817907397466990) * 1000000000000000 + 828354102254682) * 1000000000000000 + 524137713321128) * 1000000000000000 + 467140392695433) * 1000000000000000 + 551870609167400) * 1000000000000000 + 229009480678457) * 1000000000000000 + 888522629772312) * 1000000000000000 + 516745124494154) * 1000000000000000 + 945921888464392) * 1000000000000000 + 687598214391929) * 1000000000000000 + 516238011234776) * 1000000000000000 + 714365242237548) * 1000000000000000 + 896210949961041)
  | 4 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((547468 * 1000000000000000 + 430208612826692) * 1000000000000000 + 375809581185543) * 1000000000000000 + 581942432733828) * 1000000000000000 + 465481858894000) * 1000000000000000 + 544488914470034) * 1000000000000000 + 13730957219391) * 1000000000000000 + 851858196878771) * 1000000000000000 + 993845528390696) * 1000000000000000 + 298692621918687) * 1000000000000000 + 356078386093540) * 1000000000000000 + 82909929627452) * 1000000000000000 + 960144546362772) * 1000000000000000 + 922793411014555) * 1000000000000000 + 776174116903635) * 1000000000000000 + 902344327515919) * 1000000000000000 + 622230777445845) * 1000000000000000 + 916464087983570) * 1000000000000000 + 415321585616176) * 1000000000000000 + 98910763912099) * 1000000000000000 + 784652085725398) * 1000000000000000 + 693106429594701) * 1000000000000000 + 225967233687931) * 1000000000000000 + 940572856578736) * 1000000000000000 + 467077950357426) * 1000000000000000 + 406327382551529) * 1000000000000000 + 624187709240714) * 1000000000000000 + 782237229629453) * 1000000000000000 + 866849943224838) * 1000000000000000 + 445507426824825) * 1000000000000000 + 748982927358776) * 1000000000000000 + 199837443428058) * 1000000000000000 + 480658087379657) * 1000000000000000 + 855669706711164) * 1000000000000000 + 473227021198290) * 1000000000000000 + 500891036843743) * 1000000000000000 + 132317925773366) * 1000000000000000 + 874868288797805) * 1000000000000000 + 510816043191654) * 1000000000000000 + 490658876635115) * 1000000000000000 + 351932093617870) * 1000000000000000 + 478930110679978) * 1000000000000000 + 258223828081244) * 1000000000000000 + 498621949006363) * 1000000000000000 + 749391815387931) * 1000000000000000 + 778553656172580) * 1000000000000000 + 509362478239201) * 1000000000000000 + 580675534049005) * 1000000000000000 + 764493944555753) * 1000000000000000 + 405874857460914) * 1000000000000000 + 673310155825652) * 1000000000000000 + 183819312135290) * 1000000000000000 + 712827551568670) * 1000000000000000 + 322974375565564) * 1000000000000000 + 757776511069023) * 1000000000000000 + 866372837763545) * 1000000000000000 + 577514492880296) * 1000000000000000 + 554425274671597) * 1000000000000000 + 238365449332936) * 1000000000000000 + 281071963235113) * 1000000000000000 + 379734395305455) * 1000000000000000 + 547375626894599) * 1000000000000000 + 47514974611099) * 1000000000000000 + 642415807111150) * 1000000000000000 + 260551569446145) * 1000000000000000 + 438161459952031) * 1000000000000000 + 678067072718263) * 1000000000000000 + 480952733683098) * 1000000000000000 + 314639044651751) * 1000000000000000 + 264967831850974) * 1000000000000000 + 632362355786060) * 1000000000000000 + 475957906816478) * 1000000000000000 + 160935070524639) * 1000000000000000 + 994196581015202) * 1000000000000000 + 688539217250948) * 1000000000000000 + 963893879117489) * 1000000000000000 + 904728693387172) * 1000000000000000 + 652829388117542) * 1000000000000000 + 797227138857538) * 1000000000000000 + 371591170478322) * 1000000000000000 + 181774361179642) * 1000000000000000 + 352518245962409) * 1000000000000000 + 831656968787135) * 1000000000000000 + 775044994541337) * 1000000000000000 + 691224923700456) * 1000000000000000 + 631188155824413) * 1000000000000000 + 654982123298526) * 1000000000000000 + 373061482873113) * 1000000000000000 + 964353227353913) * 1000000000000000 + 985832474717699) * 1000000000000000 + 26012748447778) * 1000000000000000 + 415949592577577) * 1000000000000000 + 167460418980033) * 1000000000000000 + 752682150257993) * 1000000000000000 + 127579554893786) * 1000000000000000 + 739594452801168) * 1000000000000000 + 802235021582603) * 1000000000000000 + 728105259201553) * 1000000000000000 + 587190355320411) * 1000000000000000 + 883336684145538) * 1000000000000000 + 927245630238291) * 1000000000000000 + 126947219175074) * 1000000000000000 + 134013117402864) * 1000000000000000 + 173489559233542) * 1000000000000000 + 380889496485685) * 1000000000000000 + 815204026694241) * 1000000000000000 + 217701424892618) * 1000000000000000 + 475252800077155) * 1000000000000000 + 581533245636523) * 1000000000000000 + 864339539260905) * 1000000000000000 + 466729159420153) * 1000000000000000 + 777377079501981) * 1000000000000000 + 543305036173135) * 1000000000000000 + 273153446266966) * 1000000000000000 + 465845869613195) * 1000000000000000 + 626703987978760) * 1000000000000000 + 813724010404615) * 1000000000000000 + 409423562876800) * 1000000000000000 + 485289225363774) * 1000000000000000 + 888380870678668) * 1000000000000000 + 783653240789977) * 1000000000000000 + 430623554029415) * 1000000000000000 + 515006386038463) * 1000000000000000 + 465502297427555) * 1000000000000000 + 555717230334176) * 1000000000000000 + 727458021951014) * 1000000000000000 + 891451239855952) * 1000000000000000 + 378193596932284) * 1000000000000000 + 485602449704093) * 1000000000000000 + 33879183759365) * 1000000000000000 + 99287396753731) * 1000000000000000 + 798878179403449) * 1000000000000000 + 790503603047243) * 1000000000000000 + 371413186715636) * 1000000000000000 + 161313717070665) * 1000000000000000 + 834313197750886) * 1000000000000000 + 654447440164109) * 1000000000000000 + 140045028489365) * 1000000000000000 + 630351795614612) * 1000000000000000 + 656729365867999) * 1000000000000000 + 897918276360510) * 1000000000000000 + 165066537149142) * 1000000000000000 + 243211015876045) * 1000000000000000 + 369843690536223) * 1000000000000000 + 722286144740059) * 1000000000000000 + 848007732501883) * 1000000000000000 + 429773055375213) * 1000000000000000 + 168848053228771) * 1000000000000000 + 599528999317817) * 1000000000000000 + 724511090158272) * 1000000000000000 + 197561141305694) * 1000000000000000 + 422873445748242) * 1000000000000000 + 272080548844792) * 1000000000000000 + 498061798479873) * 1000000000000000 + 67443390182962) * 1000000000000000 + 882909337348557) * 1000000000000000 + 980673090228530) * 1000000000000000 + 922392419984383) * 1000000000000000 + 518812868616079) * 1000000000000000 + 456061011495330) * 1000000000000000 + 500751313032055) * 1000000000000000 + 800702593237985) * 1000000000000000 + 336881143210568) * 1000000000000000 + 882754617536013) * 1000000000000000 + 903139225485335)
  | 5 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((316126 * 1000000000000000 + 589713989761647) * 1000000000000000 + 759535146659187) * 1000000000000000 + 83431935973484) * 1000000000000000 + 202475460085494) * 1000000000000000 + 443630261214327) * 1000000000000000 + 334976152025876) * 1000000000000000 + 402672135071453) * 1000000000000000 + 857819708846219) * 1000000000000000 + 805665160094201) * 1000000000000000 + 77956088430782) * 1000000000000000 + 328628932948688) * 1000000000000000 + 774615665345746) * 1000000000000000 + 407721330144457) * 1000000000000000 + 656654856834449) * 1000000000000000 + 585516519979371) * 1000000000000000 + 285411288536251) * 1000000000000000 + 832536895818015) * 1000000000000000 + 328790805339165) * 1000000000000000 + 488612952120661) * 1000000000000000 + 459335724053642) * 1000000000000000 + 535260017188339) * 1000000000000000 + 414482301708415) * 1000000000000000 + 733160675642612) * 1000000000000000 + 579176936122909) * 1000000000000000 + 389443416444426) * 1000000000000000 + 413090852758649) * 1000000000000000 + 749165458516925) * 1000000000000000 + 602787743660866) * 1000000000000000 + 802903012274679) * 1000000000000000 + 307634658804534) * 1000000000000000 + 762125868048190) * 1000000000000000 + 818557412881691) * 1000000000000000 + 52389244023453) * 1000000000000000 + 679905843098489) * 1000000000000000 + 380046797312148) * 1000000000000000 + 65672001128642) * 1000000000000000 + 940620683821830) * 1000000000000000 + 160754830598122) * 1000000000000000 + 930081721865971) * 1000000000000000 + 699597404859602) * 1000000000000000 + 539371937583734) * 1000000000000000 + 28132741187463) * 1000000000000000 + 262395288413075) * 1000000000000000 + 544427793430755) * 1000000000000000 + 168567517880955) * 1000000000000000 + 254908185503475) * 1000000000000000 + 61344866811539) * 1000000000000000 + 869814710879729) * 1000000000000000 + 247321140508563) * 1000000000000000 + 257770013292515) * 1000000000000000 + 568132137558464) * 1000000000000000 + 459213675114949) * 1000000000000000 + 76911915744101) * 1000000000000000 + 805225648483996) * 1000000000000000 + 870826568488017) * 1000000000000000 + 391489504566294) * 1000000000000000 + 580696575617950) * 1000000000000000 + 65422040547566) * 1000000000000000 + 193624095833730) * 1000000000000000 + 781703347431890) * 1000000000000000 + 666469256260057) * 1000000000000000 + 734184817498434) * 1000000000000000 + 150398732666343) * 1000000000000000 + 473592533540631) * 1000000000000000 + 34420431245733) * 1000000000000000 + 209051494349049) * 1000000000000000 + 618449745729654) * 1000000000000000 + 752601581044269) * 1000000000000000 + 138097614891379) * 1000000000000000 + 518102703077445) * 1000000000000000 + 375659620369361) * 1000000000000000 + 789977969122212) * 1000000000000000 + 345877779522683) * 1000000000000000 + 584284577554625) * 1000000000000000 + 445731709897471) * 1000000000000000 + 436814041001609) * 1000000000000000 + 326383029693639) * 1000000000000000 + 998518619704742) * 1000000000000000 + 40466014033251) * 1000000000000000 + 31809423353992) * 1000000000000000 + 615242526853679) * 1000000000000000 + 498670142537355) * 1000000000000000 + 621965477210116) * 1000000000000000 + 818532138617973) * 1000000000000000 + 435476027980664) * 1000000000000000 + 737018555583423) * 1000000000000000 + 254321772829870) * 1000000000000000 + 497909368987925) * 1000000000000000 + 636630888666964) * 1000000000000000 + 352275526203077) * 1000000000000000 + 151199570689081) * 1000000000000000 + 846994008231947) * 1000000000000000 + 440956859233225) * 1000000000000000 + 835812636144325) * 1000000000000000 + 303996561843969) * 1000000000000000 + 308871624588046) * 1000000000000000 + 282305123072236) * 1000000000000000 + 303303137036307) * 1000000000000000 + 30772820431084) * 1000000000000000 + 694248798357120) * 1000000000000000 + 482189137342654) * 1000000000000000 + 466861012136893) * 1000000000000000 + 499629519607813) * 1000000000000000 + 256059751055248) * 1000000000000000 + 301083582755407) * 1000000000000000 + 185194523621972) * 1000000000000000 + 749903779424968) * 1000000000000000 + 927495465886358) * 1000000000000000 + 18125144814201) * 1000000000000000 + 785682226009872) * 1000000000000000 + 11215434175098) * 1000000000000000 + 775520911768484) * 1000000000000000 + 212601971301533) * 1000000000000000 + 779546615637097) * 1000000000000000 + 896279896683318) * 1000000000000000 + 918746870697465) * 1000000000000000 + 362842731572501) * 1000000000000000 + 522048122065716) * 1000000000000000 + 239761509708048) * 1000000000000000 + 482581200184957) * 1000000000000000 + 315404445073219) * 1000000000000000 + 628739436064004) * 1000000000000000 + 394262827365853) * 1000000000000000 + 71995408320393) * 1000000000000000 + 647630528607193) * 1000000000000000 + 141646944375712) * 1000000000000000 + 462095845398690) * 1000000000000000 + 23817783697874) * 1000000000000000 + 199011220653252) * 1000000000000000 + 897324592970975) * 1000000000000000 + 16689731758213) * 1000000000000000 + 536087176750281) * 1000000000000000 + 379591965276066) * 1000000000000000 + 646484293240448) * 1000000000000000 + 977994775587080) * 1000000000000000 + 868370383806369) * 1000000000000000 + 675182440608199) * 1000000000000000 + 839680788652012) * 1000000000000000 + 21485878696995) * 1000000000000000 + 158781495497467) * 1000000000000000 + 669436416938509) * 1000000000000000 + 218001561298893) * 1000000000000000 + 47033396970343) * 1000000000000000 + 264339235988913) * 1000000000000000 + 142651762455819) * 1000000000000000 + 243297158407260) * 1000000000000000 + 103642353820054) * 1000000000000000 + 426896878062924) * 1000000000000000 + 802843429367353) * 1000000000000000 + 791168863422227) * 1000000000000000 + 274618759331885) * 1000000000000000 + 711372398665082) * 1000000000000000 + 446889326264038) * 1000000000000000 + 437258436292505) * 1000000000000000 + 929521945604431) * 1000000000000000 + 470291235027947) * 1000000000000000 + 131082285788514) * 1000000000000000 + 825583444220947) * 1000000000000000 + 289504492127985) * 1000000000000000 + 190415599525257) * 1000000000000000 + 396939937927267) * 1000000000000000 + 225804611820382) * 1000000000000000 + 809761194419133) * 1000000000000000 + 820950718105128)
  | 6 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((127738 * 1000000000000000 + 993723115550327) * 1000000000000000 + 133019567966141) * 1000000000000000 + 808670419504409) * 1000000000000000 + 994482143037101) * 1000000000000000 + 840469723022479) * 1000000000000000 + 139326833260459) * 1000000000000000 + 847140470060718) * 1000000000000000 + 982544279519787) * 1000000000000000 + 280874068333199) * 1000000000000000 + 44935592865956) * 1000000000000000 + 945054436461677) * 1000000000000000 + 856472068655779) * 1000000000000000 + 880367328761923) * 1000000000000000 + 34919495611160) * 1000000000000000 + 805561591719872) * 1000000000000000 + 725726093022834) * 1000000000000000 + 668837612545104) * 1000000000000000 + 219148505310333) * 1000000000000000 + 299340450512666) * 1000000000000000 + 544880734049152) * 1000000000000000 + 884832752088632) * 1000000000000000 + 701350183012803) * 1000000000000000 + 978939668192508) * 1000000000000000 + 120542835899794) * 1000000000000000 + 349771467987946) * 1000000000000000 + 75685486890796) * 1000000000000000 + 920517468413551) * 1000000000000000 + 740363593623259) * 1000000000000000 + 256668326612570) * 1000000000000000 + 523882267782585) * 1000000000000000 + 295509164035446) * 1000000000000000 + 441237313922045) * 1000000000000000 + 440667022427692) * 1000000000000000 + 884111648891749) * 1000000000000000 + 679522125170249) * 1000000000000000 + 228477195862235) * 1000000000000000 + 337299742295319) * 1000000000000000 + 698289640651293) * 1000000000000000 + 783649174272961) * 1000000000000000 + 1263809855383) * 1000000000000000 + 593533192659268) * 1000000000000000 + 909363666366544) * 1000000000000000 + 780534226069107) * 1000000000000000 + 512960022675412) * 1000000000000000 + 567900333841045) * 1000000000000000 + 364625461254920) * 1000000000000000 + 542928742891345) * 1000000000000000 + 426920911669232) * 1000000000000000 + 913620340967890) * 1000000000000000 + 198412502634287) * 1000000000000000 + 765432048048653) * 1000000000000000 + 695774536895598) * 1000000000000000 + 889385974439185) * 1000000000000000 + 57397290116505) * 1000000000000000 + 79470907293239) * 1000000000000000 + 102349572739266) * 1000000000000000 + 896917839332795) * 1000000000000000 + 470207849940044) * 1000000000000000 + 508338256742204) * 1000000000000000 + 987387509675164) * 1000000000000000 + 398203211106090) * 1000000000000000 + 898165612100375) * 1000000000000000 + 513135221512886) * 1000000000000000 + 527528138574823) * 1000000000000000 + 203956233398009) * 1000000000000000 + 474939380750962) * 1000000000000000 + 85553340946243) * 1000000000000000 + 214426404013201) * 1000000000000000 + 345230891302604) * 1000000000000000 + 619558495494244) * 1000000000000000 + 409629313412909) * 1000000000000000 + 650657485839471) * 1000000000000000 + 876119059362407) * 1000000000000000 + 534083587692327) * 1000000000000000 + 62887795531482) * 1000000000000000 + 659440814441569) * 1000000000000000 + 304355484927477) * 1000000000000000 + 363832300637647) * 1000000000000000 + 292736774534088) * 1000000000000000 + 983753884717575) * 1000000000000000 + 707172149943344) * 1000000000000000 + 606068560776106) * 1000000000000000 + 231121102869394) * 1000000000000000 + 184517926742378) * 1000000000000000 + 170768660874247) * 1000000000000000 + 72779672943251) * 1000000000000000 + 609217842059245) * 1000000000000000 + 319320508448184) * 1000000000000000 + 92187331335030) * 1000000000000000 + 695060830054064) * 1000000000000000 + 555324543869918) * 1000000000000000 + 64378026327937) * 1000000000000000 + 465288197763595) * 1000000000000000 + 935058027029107) * 1000000000000000 + 742478238954095) * 1000000000000000 + 486626182528034) * 1000000000000000 + 857577020433670) * 1000000000000000 + 647316791124935) * 1000000000000000 + 577207585916111) * 1000000000000000 + 475939608026458) * 1000000000000000 + 438513869369033) * 1000000000000000 + 958213392622397) * 1000000000000000 + 828544865753434) * 1000000000000000 + 851581301213853) * 1000000000000000 + 808249654481983) * 1000000000000000 + 973883160487270) * 1000000000000000 + 502146343063014) * 1000000000000000 + 440003417874393) * 1000000000000000 + 959092613677994) * 1000000000000000 + 675356542052813) * 1000000000000000 + 161452740345814) * 1000000000000000 + 773504638370783) * 1000000000000000 + 163086811395294) * 1000000000000000 + 132603424906162) * 1000000000000000 + 776942726782725) * 1000000000000000 + 132690053418129) * 1000000000000000 + 957292114660969) * 1000000000000000 + 347827936277919) * 1000000000000000 + 108005452207902) * 1000000000000000 + 545387709027611) * 1000000000000000 + 321387262838655) * 1000000000000000 + 70358222060654) * 1000000000000000 + 404759371850602) * 1000000000000000 + 573787406673939) * 1000000000000000 + 965550192798315) * 1000000000000000 + 535110680462821) * 1000000000000000 + 388588721239845) * 1000000000000000 + 163758173163934) * 1000000000000000 + 785906965865781) * 1000000000000000 + 735821126321719) * 1000000000000000 + 609884763092998) * 1000000000000000 + 651654687513804) * 1000000000000000 + 490739978841464) * 1000000000000000 + 535254911653077) * 1000000000000000 + 472542756373804) * 1000000000000000 + 249557280598561) * 1000000000000000 + 313637147811907) * 1000000000000000 + 371511650515953) * 1000000000000000 + 422925033973381) * 1000000000000000 + 550994135768289) * 1000000000000000 + 197399457862281) * 1000000000000000 + 501017972890939) * 1000000000000000 + 39809037056308) * 1000000000000000 + 954863899717943) * 1000000000000000 + 381207404013092) * 1000000000000000 + 773325733157577) * 1000000000000000 + 929518627732554) * 1000000000000000 + 595995085961924) * 1000000000000000 + 758532565086952) * 1000000000000000 + 970469743893911) * 1000000000000000 + 398296019733591) * 1000000000000000 + 720064819965933) * 1000000000000000 + 372722969080170) * 1000000000000000 + 323939787306663) * 1000000000000000 + 731771570421552) * 1000000000000000 + 574869966897157) * 1000000000000000 + 72953633937428) * 1000000000000000 + 178555223934205) * 1000000000000000 + 867993416067174) * 1000000000000000 + 229910405995133) * 1000000000000000 + 197592426896932) * 1000000000000000 + 296652920023310) * 1000000000000000 + 796643651179209) * 1000000000000000 + 562045080944561)
  | 7 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((724349 * 1000000000000000 + 372155960819106) * 1000000000000000 + 472485539160715) * 1000000000000000 + 378996838394549) * 1000000000000000 + 598648366581494) * 1000000000000000 + 396245667905394) * 1000000000000000 + 714840136744987) * 1000000000000000 + 192987096633238) * 1000000000000000 + 935892786513674) * 1000000000000000 + 363965377343279) * 1000000000000000 + 965398880351577) * 1000000000000000 + 976650318472120) * 1000000000000000 + 884690430613468) * 1000000000000000 + 409277450879835) * 1000000000000000 + 830421947550417) * 1000000000000000 + 56454416774159) * 1000000000000000 + 629859630320094) * 1000000000000000 + 170058754589872) * 1000000000000000 + 882663169929927) * 1000000000000000 + 818996965763509) * 1000000000000000 + 383847831600272) * 1000000000000000 + 75118992991409) * 1000000000000000 + 680206528023370) * 1000000000000000 + 355239907694096) * 1000000000000000 + 818365462667840) * 1000000000000000 + 144931621658453) * 1000000000000000 + 377426136255568) * 1000000000000000 + 391982780752652) * 1000000000000000 + 414682800051473) * 1000000000000000 + 627184206871244) * 1000000000000000 + 720091203001726) * 1000000000000000 + 529690486724215) * 1000000000000000 + 825480362834344) * 1000000000000000 + 132932666550558) * 1000000000000000 + 960489299615786) * 1000000000000000 + 622062282706395) * 1000000000000000 + 563782633099290) * 1000000000000000 + 407729446761758) * 1000000000000000 + 579515694360741) * 1000000000000000 + 871731927898841) * 1000000000000000 + 82972785004492) * 1000000000000000 + 322415817793263) * 1000000000000000 + 61868992534355) * 1000000000000000 + 422940325140622) * 1000000000000000 + 757484559339189) * 1000000000000000 + 148158407331688) * 1000000000000000 + 893787152048120) * 1000000000000000 + 476324478573680) * 1000000000000000 + 505512251286267) * 1000000000000000 + 716224793425828) * 1000000000000000 + 281229320097366) * 1000000000000000 + 479905824652671) * 1000000000000000 + 252688495578122) * 1000000000000000 + 242106713739197) * 1000000000000000 + 492291074807049) * 1000000000000000 + 786717239053364) * 1000000000000000 + 614282565948574) * 1000000000000000 + 503806686484451) * 1000000000000000 + 545021298404430) * 1000000000000000 + 548832800892042) * 1000000000000000 + 138981785480136) * 1000000000000000 + 69503299785832) * 1000000000000000 + 816397814210224) * 1000000000000000 + 766631834979186) * 1000000000000000 + 480342529726576) * 1000000000000000 + 371956288882234) * 1000000000000000 + 765483557915231) * 1000000000000000 + 928404534991042) * 1000000000000000 + 91816907247390) * 1000000000000000 + 757650039384028) * 1000000000000000 + 492267280051970) * 1000000000000000 + 878108943297947) * 1000000000000000 + 285295062808393) * 1000000000000000 + 844202973587882) * 1000000000000000 + 487053663084307) * 1000000000000000 + 354524664793542) * 1000000000000000 + 574612259213021) * 1000000000000000 + 702040519856364) * 1000000000000000 + 70734249390701) * 1000000000000000 + 530237556678184) * 1000000000000000 + 908623480942688) * 1000000000000000 + 714171460769150) * 1000000000000000 + 177983036773373) * 1000000000000000 + 851766474552836) * 1000000000000000 + 809213794189249) * 1000000000000000 + 251888936290243) * 1000000000000000 + 194961083240273) * 1000000000000000 + 213140000186690) * 1000000000000000 + 102717348628246) * 1000000000000000 + 455790270554790) * 1000000000000000 + 498504203448243) * 1000000000000000 + 832910200977382) * 1000000000000000 + 311481197812934) * 1000000000000000 + 660435253835081) * 1000000000000000 + 556390943890020) * 1000000000000000 + 68984141506915) * 1000000000000000 + 431931681444214) * 1000000000000000 + 357162398906832) * 1000000000000000 + 983284557362151) * 1000000000000000 + 981165829752327) * 1000000000000000 + 809933568356908) * 1000000000000000 + 454923258937681) * 1000000000000000 + 999965086793826) * 1000000000000000 + 205454848963465) * 1000000000000000 + 237574898969303) * 1000000000000000 + 405672811972910) * 1000000000000000 + 928207538688050) * 1000000000000000 + 791219656064514) * 1000000000000000 + 186258952626793) * 1000000000000000 + 450468498753995) * 1000000000000000 + 246283479152530) * 1000000000000000 + 478458257991615) * 1000000000000000 + 876535891589418) * 1000000000000000 + 370689379202775) * 1000000000000000 + 33546848971980) * 1000000000000000 + 259543819327199) * 1000000000000000 + 681389279161079) * 1000000000000000 + 531287289398962) * 1000000000000000 + 879186142528668) * 1000000000000000 + 402717475720266) * 1000000000000000 + 358609969515410) * 1000000000000000 + 158594636557497) * 1000000000000000 + 333528862804717) * 1000000000000000 + 874837291448985) * 1000000000000000 + 112792046951001) * 1000000000000000 + 190019217131872) * 1000000000000000 + 538446147143716) * 1000000000000000 + 521845967760270) * 1000000000000000 + 182041106009885) * 1000000000000000 + 565860508572696) * 1000000000000000 + 358428949223229) * 1000000000000000 + 280221960578818) * 1000000000000000 + 474489392041595) * 1000000000000000 + 139139821223224) * 1000000000000000 + 93223239184282) * 1000000000000000 + 946523616481687) * 1000000000000000 + 877472596842779) * 1000000000000000 + 900556704534713) * 1000000000000000 + 151996791272051) * 1000000000000000 + 29983609490328) * 1000000000000000 + 386217012981354) * 1000000000000000 + 816873589473454) * 1000000000000000 + 748228616424611) * 1000000000000000 + 245686026671374) * 1000000000000000 + 259412714225522) * 1000000000000000 + 718218357186170) * 1000000000000000 + 825869438226546) * 1000000000000000 + 689342575682829) * 1000000000000000 + 990778697706267) * 1000000000000000 + 515915498669145) * 1000000000000000 + 782446244166418) * 1000000000000000 + 464100718816538) * 1000000000000000 + 980784792505375) * 1000000000000000 + 263354908695934) * 1000000000000000 + 116122277203307) * 1000000000000000 + 223817065413237) * 1000000000000000 + 504390378823689) * 1000000000000000 + 374056809492922) * 1000000000000000 + 443225785147113) * 1000000000000000 + 563037407324437) * 1000000000000000 + 252630552704077) * 1000000000000000 + 478774259044145) * 1000000000000000 + 514851104889646) * 1000000000000000 + 433530334906890) * 1000000000000000 + 736620372316352)
  | 8 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((266 * 1000000000000000 + 491067748051065) * 1000000000000000 + 672575812453298) * 1000000000000000 + 741827951017491) * 1000000000000000 + 989939449750081) * 1000000000000000 + 880668789555067) * 1000000000000000 + 277073119450046) * 1000000000000000 + 226143169290535) * 1000000000000000 + 638502017090839) * 1000000000000000 + 651424142218515) * 1000000000000000 + 622406437641750) * 1000000000000000 + 673231107715014) * 1000000000000000 + 377817532303285) * 1000000000000000 + 463901304940199) * 1000000000000000 + 960955169821701) * 1000000000000000 + 585072870507438) * 1000000000000000 + 807630341017008) * 1000000000000000 + 995538230059662) * 1000000000000000 + 898532895995170) * 1000000000000000 + 461283550172778) * 1000000000000000 + 964088154280815) * 1000000000000000 + 45202081493134) * 1000000000000000 + 520796504504482) * 1000000000000000 + 259197659733637) * 1000000000000000 + 614673475302364) * 1000000000000000 + 417819999582799) * 1000000000000000 + 23607458862916) * 1000000000000000 + 71753466390988) * 1000000000000000 + 901664820092000) * 1000000000000000 + 405572787369692) * 1000000000000000 + 964801276886605) * 1000000000000000 + 610869107453646) * 1000000000000000 + 400488816895171) * 1000000000000000 + 739164721490817) * 1000000000000000 + 881003618079917) * 1000000000000000 + 94167432302262) * 1000000000000000 + 12344286442448) * 1000000000000000 + 95995284564448) * 1000000000000000 + 605761543266) * 1000000000000000 + 342045939851267) * 1000000000000000 + 660473692106116) * 1000000000000000 + 608597954928686) * 1000000000000000 + 398264598867500) * 1000000000000000 + 156258859369365) * 1000000000000000 + 951463925049753) * 1000000000000000 + 489093110014873) * 1000000000000000 + 924991524497091) * 1000000000000000 + 577202208082005) * 1000000000000000 + 939714957632656) * 1000000000000000 + 41790768769137) * 1000000000000000 + 885378626000606) * 1000000000000000 + 951882752931189) * 1000000000000000 + 124362815056304) * 1000000000000000 + 489166769627046) * 1000000000000000 + 136277852382415) * 1000000000000000 + 168272681353216) * 1000000000000000 + 792301327277236) * 1000000000000000 + 137488256720053) * 1000000000000000 + 451288245078996) * 1000000000000000 + 97842735413052) * 1000000000000000 + 411635575526336) * 1000000000000000 + 228644916309555) * 1000000000000000 + 834479147843237) * 1000000000000000 + 827921287033861) * 1000000000000000 + 771637450607520) * 1000000000000000 + 977414436992303) * 1000000000000000 + 680345532564634) * 1000000000000000 + 492468489463634) * 1000000000000000 + 134333511578984) * 1000000000000000 + 589180847267895) * 1000000000000000 + 854562722207089) * 1000000000000000 + 769839139271831) * 1000000000000000 + 777168294810206) * 1000000000000000 + 590711127566842) * 1000000000000000 + 576567217567997) * 1000000000000000 + 403963654191125) * 1000000000000000 + 23697943251941) * 1000000000000000 + 811055334161472) * 1000000000000000 + 255899839371073) * 1000000000000000 + 470436626688516) * 1000000000000000 + 474109019292317) * 1000000000000000 + 940970258154837) * 1000000000000000 + 558105283603016) * 1000000000000000 + 193845326673949) * 1000000000000000 + 410009661878213) * 1000000000000000 + 539631948254386) * 1000000000000000 + 303424744438943) * 1000000000000000 + 850075527151770) * 1000000000000000 + 788540228447182) * 1000000000000000 + 528223045351707) * 1000000000000000 + 649066620050365) * 1000000000000000 + 619736358058944) * 1000000000000000 + 809768317649464) * 1000000000000000 + 279416802962565) * 1000000000000000 + 358749862287247) * 1000000000000000 + 974909585718290) * 1000000000000000 + 688391407817256) * 1000000000000000 + 717451008195171) * 1000000000000000 + 257298991359141) * 1000000000000000 + 266495526047580) * 1000000000000000 + 532806878952822) * 1000000000000000 + 370916650683974) * 1000000000000000 + 882272423521833) * 1000000000000000 + 532105290506025) * 1000000000000000 + 7748833464783) * 1000000000000000 + 64295969905958) * 1000000000000000 + 311390614958243) * 1000000000000000 + 394374769456304) * 1000000000000000 + 56992131684159) * 1000000000000000 + 128294846583108) * 1000000000000000 + 541985564225663) * 1000000000000000 + 923376435400909) * 1000000000000000 + 5664764562708) * 1000000000000000 + 440111803267299) * 1000000000000000 + 865402906537951) * 1000000000000000 + 3730135018600) * 1000000000000000 + 292428878109141) * 1000000000000000 + 41457716247146) * 1000000000000000 + 877015626593974) * 1000000000000000 + 902930488862362) * 1000000000000000 + 483264079942299) * 1000000000000000 + 979349310390693) * 1000000000000000 + 5594628898029) * 1000000000000000 + 303653799345857) * 1000000000000000 + 921083885419816) * 1000000000000000 + 672021668342177) * 1000000000000000 + 662552084998833) * 1000000000000000 + 472950779747132) * 1000000000000000 + 557622292846300) * 1000000000000000 + 158665885226302) * 1000000000000000 + 245227845205311) * 1000000000000000 + 827397862508801) * 1000000000000000 + 839003218467284) * 1000000000000000 + 166688933205133) * 1000000000000000 + 981130589035338) * 1000000000000000 + 253657246083929) * 1000000000000000 + 681173526397755) * 1000000000000000 + 261594181309528) * 1000000000000000 + 409898666963330) * 1000000000000000 + 699600256909741) * 1000000000000000 + 871875464020102) * 1000000000000000 + 138073019405486) * 1000000000000000 + 670719967258492) * 1000000000000000 + 214904302415311) * 1000000000000000 + 339654330952760) * 1000000000000000 + 990913916197755) * 1000000000000000 + 717153822142619) * 1000000000000000 + 949102110497132) * 1000000000000000 + 278694318161480) * 1000000000000000 + 110431485561406) * 1000000000000000 + 526630928994312) * 1000000000000000 + 877272982876375) * 1000000000000000 + 60493599290830) * 1000000000000000 + 649855777609815) * 1000000000000000 + 505363429779845) * 1000000000000000 + 519209561863088) * 1000000000000000 + 209498618324432) * 1000000000000000 + 580547926126589) * 1000000000000000 + 661999183211726) * 1000000000000000 + 914365000732778) * 1000000000000000 + 712460737461928) * 1000000000000000 + 914058297457746) * 1000000000000000 + 649167576227633) * 1000000000000000 + 936598551692303) * 1000000000000000 + 162044797386408)
  | 9 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((787192 * 1000000000000000 + 371394440532837) * 1000000000000000 + 202053199880882) * 1000000000000000 + 91456099469080) * 1000000000000000 + 309576522370402) * 1000000000000000 + 753112728117664) * 1000000000000000 + 313492957642939) * 1000000000000000 + 944726001969942) * 1000000000000000 + 620318851869744) * 1000000000000000 + 757085114149617) * 1000000000000000 + 228937727376987) * 1000000000000000 + 483291793734244) * 1000000000000000 + 292664834364007) * 1000000000000000 + 738509652916651) * 1000000000000000 + 810225812107596) * 1000000000000000 + 180724120176487) * 1000000000000000 + 584178684074452) * 1000000000000000 + 399672657125301) * 1000000000000000 + 812815228527719) * 1000000000000000 + 961553615187833) * 1000000000000000 + 315062080385847) * 1000000000000000 + 630678002478982) * 1000000000000000 + 753810975811720) * 1000000000000000 + 547700960523336) * 1000000000000000 + 15131282632708) * 1000000000000000 + 67781891369234) * 1000000000000000 + 296760089928083) * 1000000000000000 + 553802004843296) * 1000000000000000 + 884101615136188) * 1000000000000000 + 886611795847175) * 1000000000000000 + 838635804672030) * 1000000000000000 + 164251535545395) * 1000000000000000 + 796016384969622) * 1000000000000000 + 368611274509294) * 1000000000000000 + 792133731050403) * 1000000000000000 + 54150347015460) * 1000000000000000 + 598744395008506) * 1000000000000000 + 115385446506547) * 1000000000000000 + 985009389871437) * 1000000000000000 + 103206195837204) * 1000000000000000 + 253829935914132) * 1000000000000000 + 812623796779294) * 1000000000000000 + 500269675560156) * 1000000000000000 + 269696939130330) * 1000000000000000 + 313379258000701) * 1000000000000000 + 856546164060897) * 1000000000000000 + 402985087002521) * 1000000000000000 + 37322222707923) * 1000000000000000 + 525855555436525) * 1000000000000000 + 396138758347597) * 1000000000000000 + 641030741737947) * 1000000000000000 + 218311761653157) * 1000000000000000 + 730370936859177) * 1000000000000000 + 924632008829760) * 1000000000000000 + 180252659063534) * 1000000000000000 + 499109262209783) * 1000000000000000 + 643317995277034) * 1000000000000000 + 22250559499437) * 1000000000000000 + 572643291746316) * 1000000000000000 + 957312335492957) * 1000000000000000 + 430506412711805) * 1000000000000000 + 499311859730568) * 1000000000000000 + 771018712182005) * 1000000000000000 + 122146214880636) * 1000000000000000 + 707688593212344) * 1000000000000000 + 480922917265364) * 1000000000000000 + 639586600112788) * 1000000000000000 + 822623742555878) * 1000000000000000 + 909706786597863) * 1000000000000000 + 956983462079132) * 1000000000000000 + 740626681839228) * 1000000000000000 + 56793881041115) * 1000000000000000 + 943130665249015) * 1000000000000000 + 574754884194263) * 1000000000000000 + 827233610725650) * 1000000000000000 + 57725690465782) * 1000000000000000 + 898970768659599) * 1000000000000000 + 177046770052717) * 1000000000000000 + 855354455232251) * 1000000000000000 + 968117707446318) * 1000000000000000 + 420301356008044) * 1000000000000000 + 118912670373007) * 1000000000000000 + 208148359933541) * 1000000000000000 + 166101543074102) * 1000000000000000 + 317463131448102) * 1000000000000000 + 765251901137543) * 1000000000000000 + 940896028268803) * 1000000000000000 + 564012803156847) * 1000000000000000 + 767792072986385) * 1000000000000000 + 770152086827212) * 1000000000000000 + 298965360030787) * 1000000000000000 + 146596140601360) * 1000000000000000 + 845645748902345) * 1000000000000000 + 496981284377928) * 1000000000000000 + 535925644012675) * 1000000000000000 + 131648789473468) * 1000000000000000 + 627039033858084) * 1000000000000000 + 267806279455498) * 1000000000000000 + 564747702633897) * 1000000000000000 + 378824913545846) * 1000000000000000 + 610795410506966) * 1000000000000000 + 10389873982560) * 1000000000000000 + 816174151951843) * 1000000000000000 + 979653929772527) * 1000000000000000 + 33821850127430) * 1000000000000000 + 100623308119756) * 1000000000000000 + 930396167195589) * 1000000000000000 + 156218588604585) * 1000000000000000 + 223493008341601) * 1000000000000000 + 334252756905564) * 1000000000000000 + 293176871742029) * 1000000000000000 + 625102599474388) * 1000000000000000 + 41825928291810) * 1000000000000000 + 174000991345533) * 1000000000000000 + 780233115463474) * 1000000000000000 + 487347481619304) * 1000000000000000 + 601508079984305) * 1000000000000000 + 128156085327411) * 1000000000000000 + 857394451652757) * 1000000000000000 + 448534560503529) * 1000000000000000 + 116536083375529) * 1000000000000000 + 495604405048959) * 1000000000000000 + 490178097131096) * 1000000000000000 + 653498951065578) * 1000000000000000 + 287027630999093) * 1000000000000000 + 851315202000413) * 1000000000000000 + 299928794475646) * 1000000000000000 + 708505175381599) * 1000000000000000 + 446981583259417) * 1000000000000000 + 581740015852345) * 1000000000000000 + 36046158089592) * 1000000000000000 + 754669159504322) * 1000000000000000 + 728926390486893) * 1000000000000000 + 536258380282880) * 1000000000000000 + 465064154434049) * 1000000000000000 + 118577205194444) * 1000000000000000 + 571041972219326) * 1000000000000000 + 549891820230573) * 1000000000000000 + 315015392585640) * 1000000000000000 + 116812311950723) * 1000000000000000 + 119207869518758) * 1000000000000000 + 327721013795047) * 1000000000000000 + 375040738627977) * 1000000000000000 + 98498936181447) * 1000000000000000 + 209167103649603) * 1000000000000000 + 759179468606722) * 1000000000000000 + 886247207462043) * 1000000000000000 + 317808579989597) * 1000000000000000 + 34009460566567) * 1000000000000000 + 113191055761507) * 1000000000000000 + 792976167802418) * 1000000000000000 + 627926720876371) * 1000000000000000 + 71780596661075) * 1000000000000000 + 667296531212496) * 1000000000000000 + 342577961088205) * 1000000000000000 + 748335695047189) * 1000000000000000 + 886464081941468) * 1000000000000000 + 871920116233932) * 1000000000000000 + 132444385853028) * 1000000000000000 + 828206352980075) * 1000000000000000 + 702474357941594) * 1000000000000000 + 774418370054440) * 1000000000000000 + 708669871462728) * 1000000000000000 + 823609673132250) * 1000000000000000 + 98503665070085)
  | 10 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((24443 * 1000000000000000 + 395807470887693) * 1000000000000000 + 426446493900433) * 1000000000000000 + 232791412724490) * 1000000000000000 + 167285410381887) * 1000000000000000 + 528036022287957) * 1000000000000000 + 440081885974921) * 1000000000000000 + 708886927931801) * 1000000000000000 + 916032884313369) * 1000000000000000 + 419338623545388) * 1000000000000000 + 97629914218781) * 1000000000000000 + 501009958637972) * 1000000000000000 + 261339230138582) * 1000000000000000 + 415039596854052) * 1000000000000000 + 567949433758220) * 1000000000000000 + 532456728210610) * 1000000000000000 + 339670878467562) * 1000000000000000 + 43461269763156) * 1000000000000000 + 251003445494141) * 1000000000000000 + 432157572114958) * 1000000000000000 + 7580800329618) * 1000000000000000 + 924068517313978) * 1000000000000000 + 658593738557519) * 1000000000000000 + 413196431631361) * 1000000000000000 + 220539341441594) * 1000000000000000 + 664776790559190) * 1000000000000000 + 659250771696862) * 1000000000000000 + 97080417521217) * 1000000000000000 + 691948484702357) * 1000000000000000 + 457449285714954) * 1000000000000000 + 956095216044027) * 1000000000000000 + 52864015254228) * 1000000000000000 + 586390646033144) * 1000000000000000 + 139077978033733) * 1000000000000000 + 548888638115740) * 1000000000000000 + 758783385968229) * 1000000000000000 + 928322417800117) * 1000000000000000 + 846316972086035) * 1000000000000000 + 370303576557982) * 1000000000000000 + 2583825450208) * 1000000000000000 + 784748133280339) * 1000000000000000 + 888743804015630) * 1000000000000000 + 538608815041811) * 1000000000000000 + 805432451336573) * 1000000000000000 + 536486505979792) * 1000000000000000 + 59025455213120) * 1000000000000000 + 972689232734914) * 1000000000000000 + 230734443431916) * 1000000000000000 + 212028930597239) * 1000000000000000 + 653443309862639) * 1000000000000000 + 733445613577648) * 1000000000000000 + 780267586980304) * 1000000000000000 + 6394286587495) * 1000000000000000 + 502910020255885) * 1000000000000000 + 716412081354379) * 1000000000000000 + 758525149217858) * 1000000000000000 + 14103899976250) * 1000000000000000 + 575273078516479) * 1000000000000000 + 462257825319862) * 1000000000000000 + 191188626732689) * 1000000000000000 + 704992499100452) * 1000000000000000 + 220743408610118) * 1000000000000000 + 569184240299006) * 1000000000000000 + 19777057637625) * 1000000000000000 + 961265602568615) * 1000000000000000 + 759617581212193) * 1000000000000000 + 585756318137509) * 1000000000000000 + 501920945942335) * 1000000000000000 + 816398687739224) * 1000000000000000 + 645165937525777) * 1000000000000000 + 914518239075123) * 1000000000000000 + 688413020046354) * 1000000000000000 + 282864090869688) * 1000000000000000 + 279792259654095) * 1000000000000000 + 981797955860942) * 1000000000000000 + 655454504296075) * 1000000000000000 + 695901829403399) * 1000000000000000 + 816557561681003) * 1000000000000000 + 852228129313567) * 1000000000000000 + 815624801323070) * 1000000000000000 + 194030346630264) * 1000000000000000 + 998462918369838) * 1000000000000000 + 615021774743058) * 1000000000000000 + 318311188964617) * 1000000000000000 + 493888302461581) * 1000000000000000 + 50838323685139) * 1000000000000000 + 831719773345940) * 1000000000000000 + 576572722710916) * 1000000000000000 + 689888226020896) * 1000000000000000 + 715835985967250) * 1000000000000000 + 513102804823254) * 1000000000000000 + 591998218630070) * 1000000000000000 + 28574080248578) * 1000000000000000 + 93456634046319) * 1000000000000000 + 583528871614155) * 1000000000000000 + 649656506644552) * 1000000000000000 + 524963349805091) * 1000000000000000 + 435711332674209) * 1000000000000000 + 24083760438858) * 1000000000000000 + 938499503302261) * 1000000000000000 + 392567147147004) * 1000000000000000 + 151408495124146) * 1000000000000000 + 24771006931907) * 1000000000000000 + 49044170043015) * 1000000000000000 + 936865341723403) * 1000000000000000 + 719393827924477) * 1000000000000000 + 405158766702744) * 1000000000000000 + 167680434343247) * 1000000000000000 + 401054810456329) * 1000000000000000 + 501314671498133) * 1000000000000000 + 57423257323248) * 1000000000000000 + 465695573930241) * 1000000000000000 + 727060086755887) * 1000000000000000 + 754558060534375) * 1000000000000000 + 428935181696476) * 1000000000000000 + 266167616712196) * 1000000000000000 + 147305242407271) * 1000000000000000 + 433582694260428) * 1000000000000000 + 129734741751541) * 1000000000000000 + 403014983092906) * 1000000000000000 + 363807764771229) * 1000000000000000 + 984658246201905) * 1000000000000000 + 1564560846651) * 1000000000000000 + 334950627827305) * 1000000000000000 + 99294571426541) * 1000000000000000 + 266427070974617) * 1000000000000000 + 126374312780069) * 1000000000000000 + 730779190017709) * 1000000000000000 + 508607153164123) * 1000000000000000 + 918380613768536) * 1000000000000000 + 92605627777096) * 1000000000000000 + 82852197171095) * 1000000000000000 + 901632018726677) * 1000000000000000 + 125428332175569) * 1000000000000000 + 883719846667327) * 1000000000000000 + 918570441479377) * 1000000000000000 + 728653780127322) * 1000000000000000 + 639115544667139) * 1000000000000000 + 662807801569248) * 1000000000000000 + 526897022148407) * 1000000000000000 + 515612725001537) * 1000000000000000 + 423500528157195) * 1000000000000000 + 404735783990193) * 1000000000000000 + 62645106178335) * 1000000000000000 + 151899026812560) * 1000000000000000 + 677056514629797) * 1000000000000000 + 377817677649526) * 1000000000000000 + 175542086991181) * 1000000000000000 + 121384236461613) * 1000000000000000 + 534632713526427) * 1000000000000000 + 241735622035540) * 1000000000000000 + 692373183514922) * 1000000000000000 + 745100127022852) * 1000000000000000 + 441207673162090) * 1000000000000000 + 710737957915708) * 1000000000000000 + 152487150274750) * 1000000000000000 + 759053316392836) * 1000000000000000 + 644477727260592) * 1000000000000000 + 165606364766493) * 1000000000000000 + 434851215119490) * 1000000000000000 + 142189456523352) * 1000000000000000 + 69018624210255) * 1000000000000000 + 932128275766220) * 1000000000000000 + 464005933604501) * 1000000000000000 + 240451956743689)
  | 11 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((6 * 1000000000000000 + 921356567719420) * 1000000000000000 + 202497880559997) * 1000000000000000 + 318732390248548) * 1000000000000000 + 966350663193129) * 1000000000000000 + 879143546417206) * 1000000000000000 + 9749465252155) * 1000000000000000 + 168753687973271) * 1000000000000000 + 219912514935360) * 1000000000000000 + 744365078866016) * 1000000000000000 + 251618939242819) * 1000000000000000 + 278553187788246) * 1000000000000000 + 625433090830544) * 1000000000000000 + 126830717732488) * 1000000000000000 + 524884746500193) * 1000000000000000 + 941486789304110) * 1000000000000000 + 208802331472122) * 1000000000000000 + 911800628953003) * 1000000000000000 + 61474957330966) * 1000000000000000 + 866289580188239) * 1000000000000000 + 191493475691646) * 1000000000000000 + 804538411039298) * 1000000000000000 + 986975378224880) * 1000000000000000 + 308767263595555) * 1000000000000000 + 70834812302039) * 1000000000000000 + 666905542448599) * 1000000000000000 + 504066590951689) * 1000000000000000 + 746698436894515) * 1000000000000000 + 979611866327706) * 1000000000000000 + 72483295266343) * 1000000000000000 + 733391154695696) * 1000000000000000 + 742042646395807) * 1000000000000000 + 966979957410099) * 1000000000000000 + 560838376826573) * 1000000000000000 + 201874989999724) * 1000000000000000 + 662928865308445) * 1000000000000000 + 473828915130949) * 1000000000000000 + 920937336110712) * 1000000000000000 + 554275110466364) * 1000000000000000 + 363767848445379) * 1000000000000000 + 279484515140392) * 1000000000000000 + 324543878375012) * 1000000000000000 + 868900848197386) * 1000000000000000 + 920940987740448) * 1000000000000000 + 455486641662189) * 1000000000000000 + 778770672182552) * 1000000000000000 + 104328298136593) * 1000000000000000 + 94603445396079) * 1000000000000000 + 312597019884545) * 1000000000000000 + 89502846287187) * 1000000000000000 + 788650479104699) * 1000000000000000 + 581041928219760) * 1000000000000000 + 609282799323066) * 1000000000000000 + 480971597747580) * 1000000000000000 + 165736325169556) * 1000000000000000 + 544012898088480) * 1000000000000000 + 209633886398981) * 1000000000000000 + 611999240038875) * 1000000000000000 + 648093531984848) * 1000000000000000 + 272746127939044) * 1000000000000000 + 72885792228195) * 1000000000000000 + 998706427360858) * 1000000000000000 + 133223993644482) * 1000000000000000 + 216690811893235) * 1000000000000000 + 807014545754963) * 1000000000000000 + 603984718790241) * 1000000000000000 + 271414081292021) * 1000000000000000 + 816007000965031) * 1000000000000000 + 414142899664862) * 1000000000000000 + 482645046015073) * 1000000000000000 + 437515532689335) * 1000000000000000 + 648636212637751) * 1000000000000000 + 937386820591595) * 1000000000000000 + 66940577998073) * 1000000000000000 + 335245910328972) * 1000000000000000 + 918488621111612) * 1000000000000000 + 354768214753953) * 1000000000000000 + 979504797713961) * 1000000000000000 + 845266268332672) * 1000000000000000 + 230176560469651) * 1000000000000000 + 519140609188564) * 1000000000000000 + 356513216449470) * 1000000000000000 + 180007378997183) * 1000000000000000 + 2786743552383) * 1000000000000000 + 448521477667188) * 1000000000000000 + 761533964792301) * 1000000000000000 + 467949795453024) * 1000000000000000 + 44022756655805) * 1000000000000000 + 715738990448963) * 1000000000000000 + 707764498422384) * 1000000000000000 + 327157448218870) * 1000000000000000 + 106130523364045) * 1000000000000000 + 337667834526820) * 1000000000000000 + 784898048244430) * 1000000000000000 + 995431830564912) * 1000000000000000 + 611221531523112) * 1000000000000000 + 6619001249330) * 1000000000000000 + 683421401912719) * 1000000000000000 + 848823311043814) * 1000000000000000 + 222999437586049) * 1000000000000000 + 222638361498936) * 1000000000000000 + 78011049599298) * 1000000000000000 + 91282644504798) * 1000000000000000 + 871861964087486) * 1000000000000000 + 887682174202686) * 1000000000000000 + 292494388318178) * 1000000000000000 + 536271685268008) * 1000000000000000 + 648401287089119) * 1000000000000000 + 695743129657918) * 1000000000000000 + 548249884845734) * 1000000000000000 + 152623193270673) * 1000000000000000 + 461553344602218) * 1000000000000000 + 829956579076498) * 1000000000000000 + 759420575030848) * 1000000000000000 + 572231429014374) * 1000000000000000 + 341596153585441) * 1000000000000000 + 830731923073049) * 1000000000000000 + 412343584650628) * 1000000000000000 + 941709694651098) * 1000000000000000 + 401284513494043) * 1000000000000000 + 866784185675792) * 1000000000000000 + 250456811493196) * 1000000000000000 + 136834545640705) * 1000000000000000 + 636913536258714) * 1000000000000000 + 705868621445091) * 1000000000000000 + 689232539892822) * 1000000000000000 + 467565684300554) * 1000000000000000 + 446464733702401) * 1000000000000000 + 45358378916034) * 1000000000000000 + 695409594333831) * 1000000000000000 + 871032236370557) * 1000000000000000 + 553190240880365) * 1000000000000000 + 578597347703855) * 1000000000000000 + 970936924045315) * 1000000000000000 + 678055671415550) * 1000000000000000 + 891074534689129) * 1000000000000000 + 187147723433002) * 1000000000000000 + 196540413015890) * 1000000000000000 + 872179291220058) * 1000000000000000 + 602067917127695) * 1000000000000000 + 753613069567680) * 1000000000000000 + 486421419989741) * 1000000000000000 + 954729367343128) * 1000000000000000 + 573377367343858) * 1000000000000000 + 596503417968679) * 1000000000000000 + 420612066032049) * 1000000000000000 + 808442289773572) * 1000000000000000 + 476533212466794) * 1000000000000000 + 83587395111381) * 1000000000000000 + 980156792273280) * 1000000000000000 + 85126217348433) * 1000000000000000 + 623762610344964) * 1000000000000000 + 72313272456453) * 1000000000000000 + 125810028288593) * 1000000000000000 + 81546568489728) * 1000000000000000 + 332290667181983) * 1000000000000000 + 40308772739411) * 1000000000000000 + 81033658609977) * 1000000000000000 + 592758787603834) * 1000000000000000 + 165266649634126) * 1000000000000000 + 291280175599469) * 1000000000000000 + 721756319716308) * 1000000000000000 + 867097581699396) * 1000000000000000 + 607762614659402) * 1000000000000000 + 118360064931037)
  | 12 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((112 * 1000000000000000 + 151623129631939) * 1000000000000000 + 249984076320635) * 1000000000000000 + 881411626518436) * 1000000000000000 + 660959449807377) * 1000000000000000 + 247968550662509) * 1000000000000000 + 471586890040342) * 1000000000000000 + 667442275646115) * 1000000000000000 + 644935054065561) * 1000000000000000 + 675406165128036) * 1000000000000000 + 789540573855168) * 1000000000000000 + 264121972006890) * 1000000000000000 + 486063409238537) * 1000000000000000 + 599724102635980) * 1000000000000000 + 527944814407788) * 1000000000000000 + 290470089352222) * 1000000000000000 + 343201278209924) * 1000000000000000 + 976516737784098) * 1000000000000000 + 41821104396602) * 1000000000000000 + 652987858014307) * 1000000000000000 + 468269922092838) * 1000000000000000 + 893891059889513) * 1000000000000000 + 277393230860542) * 1000000000000000 + 832501152218421) * 1000000000000000 + 403077745210024) * 1000000000000000 + 931330227331028) * 1000000000000000 + 651914453274138) * 1000000000000000 + 756457668735064) * 1000000000000000 + 355565760307627) * 1000000000000000 + 781293628619876) * 1000000000000000 + 54291289097790) * 1000000000000000 + 678258423975335) * 1000000000000000 + 413686958584372) * 1000000000000000 + 391820803493774) * 1000000000000000 + 976022177125108) * 1000000000000000 + 134081223964043) * 1000000000000000 + 327180458611645) * 1000000000000000 + 178667698456812) * 1000000000000000 + 959150753119544) * 1000000000000000 + 361945070409990) * 1000000000000000 + 153434354139836) * 1000000000000000 + 388053363264365) * 1000000000000000 + 96703857562047) * 1000000000000000 + 878592489071592) * 1000000000000000 + 925743270987352) * 1000000000000000 + 671186974404044) * 1000000000000000 + 711592593472385) * 1000000000000000 + 90124734298638) * 1000000000000000 + 211103511827901) * 1000000000000000 + 897834967113421) * 1000000000000000 + 993089916026898) * 1000000000000000 + 64890476265351) * 1000000000000000 + 10115813081047) * 1000000000000000 + 434272582780123) * 1000000000000000 + 280109701197679) * 1000000000000000 + 692989991651368) * 1000000000000000 + 604094774054269) * 1000000000000000 + 601063079082730) * 1000000000000000 + 107084058110818) * 1000000000000000 + 843391302049235) * 1000000000000000 + 424593153915545) * 1000000000000000 + 204116090553175) * 1000000000000000 + 389543746520854) * 1000000000000000 + 860650374527862) * 1000000000000000 + 918000457611757) * 1000000000000000 + 918114170102812) * 1000000000000000 + 189326839466475) * 1000000000000000 + 647002210831704) * 1000000000000000 + 41508720905967) * 1000000000000000 + 663361016509436) * 1000000000000000 + 309024498458734) * 1000000000000000 + 875818458269218) * 1000000000000000 + 207606426378546) * 1000000000000000 + 762272552182127) * 1000000000000000 + 711677209185241) * 1000000000000000 + 66561282419271) * 1000000000000000 + 140861515994296) * 1000000000000000 + 903073450754680) * 1000000000000000 + 634781772133357) * 1000000000000000 + 987982033533179) * 1000000000000000 + 138913754970503) * 1000000000000000 + 197300868473867) * 1000000000000000 + 948039821972503) * 1000000000000000 + 742084856882754) * 1000000000000000 + 326769695103977) * 1000000000000000 + 502967870888425) * 1000000000000000 + 849427966125516) * 1000000000000000 + 197693084156823) * 1000000000000000 + 361637334890631) * 1000000000000000 + 252592628837223) * 1000000000000000 + 784265966619736) * 1000000000000000 + 786903169452290) * 1000000000000000 + 878331728145248) * 1000000000000000 + 35934068913807) * 1000000000000000 + 941064752474176)
  | _ => 0
def gbK5 : Nat → Nat
  | 0 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((912680 * 1000000000000000 + 354161637908750) * 1000000000000000 + 131152550548035) * 1000000000000000 + 735753065300600) * 1000000000000000 + 781426991730045) * 1000000000000000 + 728663568313988) * 1000000000000000 + 467388665506339) * 1000000000000000 + 658588946283334) * 1000000000000000 + 110805912249549) * 1000000000000000 + 337212457962134) * 1000000000000000 + 783789790497672) * 1000000000000000 + 664165729786599) * 1000000000000000 + 297891910875235) * 1000000000000000 + 46396961786902) * 1000000000000000 + 507781154774293) * 1000000000000000 + 271620872418579) * 1000000000000000 + 522192025916586) * 1000000000000000 + 471624335378590) * 1000000000000000 + 407434635606582) * 1000000000000000 + 323070763946065) * 1000000000000000 + 991380796578088) * 1000000000000000 + 505130537821373) * 1000000000000000 + 56148112677298) * 1000000000000000 + 971058471077965) * 1000000000000000 + 939772463100133) * 1000000000000000 + 946290958813326) * 1000000000000000 + 870843595548929) * 1000000000000000 + 474574786468955) * 1000000000000000 + 195476313623359) * 1000000000000000 + 53561819467552) * 1000000000000000 + 231090068181029) * 1000000000000000 + 547227343064477) * 1000000000000000 + 299986411115416) * 1000000000000000 + 430379264639679) * 1000000000000000 + 424393931711129) * 1000000000000000 + 489730289699564) * 1000000000000000 + 211960584225595) * 1000000000000000 + 863651131476052) * 1000000000000000 + 538317573097534) * 1000000000000000 + 575855055935412) * 1000000000000000 + 473476211433622) * 1000000000000000 + 649937184692092) * 1000000000000000 + 484047623198585) * 1000000000000000 + 689030941731313) * 1000000000000000 + 582574754694427) * 1000000000000000 + 731002776037873) * 1000000000000000 + 131709288461644) * 1000000000000000 + 207822897025027) * 1000000000000000 + 1772609897707) * 1000000000000000 + 795283693486800) * 1000000000000000 + 883551122162197) * 1000000000000000 + 67173963961821) * 1000000000000000 + 637212431431802) * 1000000000000000 + 449734246425772) * 1000000000000000 + 121329170365269) * 1000000000000000 + 150038497061679) * 1000000000000000 + 221311688820837) * 1000000000000000 + 802571757203339) * 1000000000000000 + 271804095110516) * 1000000000000000 + 715369853064378) * 1000000000000000 + 991085121923417) * 1000000000000000 + 832406608701580) * 1000000000000000 + 557335512793021) * 1000000000000000 + 654813959702906) * 1000000000000000 + 534326978865636) * 1000000000000000 + 889633845352414) * 1000000000000000 + 698137954278118) * 1000000000000000 + 86054055711212) * 1000000000000000 + 367090069037653) * 1000000000000000 + 830648590887634) * 1000000000000000 + 352321459398591) * 1000000000000000 + 513812297008164) * 1000000000000000 + 718258334916807) * 1000000000000000 + 769234500770710) * 1000000000000000 + 747344635787388) * 1000000000000000 + 37391953908375) * 1000000000000000 + 831980951465289) * 1000000000000000 + 392376729495763) * 1000000000000000 + 898612808001229) * 1000000000000000 + 601158249254551) * 1000000000000000 + 977592175294726) * 1000000000000000 + 3724825216312) * 1000000000000000 + 646968586411988) * 1000000000000000 + 849727105190613) * 1000000000000000 + 632374788767113) * 1000000000000000 + 753578480768847) * 1000000000000000 + 528393617768369) * 1000000000000000 + 73935467065196) * 1000000000000000 + 673326069312328) * 1000000000000000 + 744911338675943) * 1000000000000000 + 407477083485867) * 1000000000000000 + 174221482506817) * 1000000000000000 + 700435745609498) * 1000000000000000 + 148674679790274) * 1000000000000000 + 483756379227325) * 1000000000000000 + 98436602322162) * 1000000000000000 + 138576102599115) * 1000000000000000 + 775957453024803) * 1000000000000000 + 103715901591766) * 1000000000000000 + 206578490938860) * 1000000000000000 + 896752561284026) * 1000000000000000 + 736517880676332) * 1000000000000000 + 891265777031872) * 1000000000000000 + 370518128932038) * 1000000000000000 + 570300965020632) * 1000000000000000 + 354467063700354) * 1000000000000000 + 593446887331394) * 1000000000000000 + 449812334951687) * 1000000000000000 + 181128485702115) * 1000000000000000 + 435100642285881) * 1000000000000000 + 975057494099274) * 1000000000000000 + 365252909479858) * 1000000000000000 + 372900047656623) * 1000000000000000 + 96191523180612) * 1000000000000000 + 451127774819950) * 1000000000000000 + 849530736951040) * 1000000000000000 + 274538272786821) * 1000000000000000 + 265538193864552) * 1000000000000000 + 685492725766648) * 1000000000000000 + 210847794117266) * 1000000000000000 + 678862618082941) * 1000000000000000 + 639870787011477) * 1000000000000000 + 94182633734133) * 1000000000000000 + 282055960537604) * 1000000000000000 + 318913256608899) * 1000000000000000 + 415544214402104) * 1000000000000000 + 192876833872830) * 1000000000000000 + 519740380179798) * 1000000000000000 + 223175219598077) * 1000000000000000 + 662410638952646) * 1000000000000000 + 643659685753683) * 1000000000000000 + 738274373397291) * 1000000000000000 + 560084605902361) * 1000000000000000 + 853530166030198) * 1000000000000000 + 66068606013093) * 1000000000000000 + 871303820615256) * 1000000000000000 + 497943549911629) * 1000000000000000 + 472419245371157) * 1000000000000000 + 306738643623701) * 1000000000000000 + 394623847159498) * 1000000000000000 + 149455676017391) * 1000000000000000 + 415577206720656) * 1000000000000000 + 280208223070738) * 1000000000000000 + 23310789733634) * 1000000000000000 + 253135964114765) * 1000000000000000 + 765842885097723) * 1000000000000000 + 767324937385037) * 1000000000000000 + 627255749991341) * 1000000000000000 + 133986856771248) * 1000000000000000 + 454818438426786) * 1000000000000000 + 425830635752213) * 1000000000000000 + 520571563164510) * 1000000000000000 + 441011599002637) * 1000000000000000 + 21921713860716) * 1000000000000000 + 603138131755432) * 1000000000000000 + 669017705384524) * 1000000000000000 + 672991996525817) * 1000000000000000 + 130713716010554) * 1000000000000000 + 740133228798019) * 1000000000000000 + 901001946246273) * 1000000000000000 + 332752337323776) * 1000000000000000 + 88216818398962) * 1000000000000000 + 656564074334034) * 1000000000000000 + 490995712358237) * 1000000000000000 + 232777338865680)
  | 1 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((17841 * 1000000000000000 + 879212900641595) * 1000000000000000 + 638620445495070) * 1000000000000000 + 416667199947295) * 1000000000000000 + 157629327855732) * 1000000000000000 + 514738102708902) * 1000000000000000 + 300644073287092) * 1000000000000000 + 750020243536986) * 1000000000000000 + 138087523634861) * 1000000000000000 + 87542580873915) * 1000000000000000 + 552460529329070) * 1000000000000000 + 653816021427458) * 1000000000000000 + 840035236282418) * 1000000000000000 + 231343750843891) * 1000000000000000 + 724644923303404) * 1000000000000000 + 462616860311170) * 1000000000000000 + 700141309736197) * 1000000000000000 + 395565993603409) * 1000000000000000 + 790993273835042) * 1000000000000000 + 869180676280652) * 1000000000000000 + 588216273302326) * 1000000000000000 + 428642936876005) * 1000000000000000 + 667497549431689) * 1000000000000000 + 18745168550373) * 1000000000000000 + 689568128020494) * 1000000000000000 + 496992847195596) * 1000000000000000 + 708799012225827) * 1000000000000000 + 629433011382056) * 1000000000000000 + 206966805559332) * 1000000000000000 + 634528572021543) * 1000000000000000 + 778575275501116) * 1000000000000000 + 545332313313430) * 1000000000000000 + 302414049490873) * 1000000000000000 + 490009637485769) * 1000000000000000 + 897601456284446) * 1000000000000000 + 636788835190459) * 1000000000000000 + 97199897425549) * 1000000000000000 + 395651122895826) * 1000000000000000 + 475404026726213) * 1000000000000000 + 526823644055711) * 1000000000000000 + 204661693868412) * 1000000000000000 + 999409674161169) * 1000000000000000 + 666178748577639) * 1000000000000000 + 187900664120796) * 1000000000000000 + 903160253286659) * 1000000000000000 + 415375042826357) * 1000000000000000 + 369055392386497) * 1000000000000000 + 384709628590651) * 1000000000000000 + 908031284879136) * 1000000000000000 + 219750358758604) * 1000000000000000 + 12340695284516) * 1000000000000000 + 690508050126003) * 1000000000000000 + 585792859973662) * 1000000000000000 + 512527176583325) * 1000000000000000 + 481037835085753) * 1000000000000000 + 612943358184482) * 1000000000000000 + 94398363641333) * 1000000000000000 + 946074276435185) * 1000000000000000 + 24131672955304) * 1000000000000000 + 733039160803245) * 1000000000000000 + 454841600241339) * 1000000000000000 + 705580092737592) * 1000000000000000 + 962640699422326) * 1000000000000000 + 702730329788329) * 1000000000000000 + 302368190388952) * 1000000000000000 + 634387757180431) * 1000000000000000 + 117218947288628) * 1000000000000000 + 692747192301434) * 1000000000000000 + 694881378528421) * 1000000000000000 + 850418024241298) * 1000000000000000 + 70706434385368) * 1000000000000000 + 677497961920961) * 1000000000000000 + 597468933404225) * 1000000000000000 + 269312471300143) * 1000000000000000 + 636385758543375) * 1000000000000000 + 409000480162936) * 1000000000000000 + 879431338006917) * 1000000000000000 + 139636129368052) * 1000000000000000 + 777486644399267) * 1000000000000000 + 78288652999722) * 1000000000000000 + 429786535799695) * 1000000000000000 + 230471640204002) * 1000000000000000 + 572971367528598) * 1000000000000000 + 884269273084771) * 1000000000000000 + 711483527157874) * 1000000000000000 + 66169254676783) * 1000000000000000 + 45487930762903) * 1000000000000000 + 723344225914525) * 1000000000000000 + 47736256024393) * 1000000000000000 + 980506890029157) * 1000000000000000 + 43208267378916) * 1000000000000000 + 881883816002141) * 1000000000000000 + 828992256214146) * 1000000000000000 + 89610360961857) * 1000000000000000 + 989473856225257) * 1000000000000000 + 31430292163258) * 1000000000000000 + 184777607863607) * 1000000000000000 + 13907385649229) * 1000000000000000 + 320356268172418) * 1000000000000000 + 306026152185167) * 1000000000000000 + 909991049470007) * 1000000000000000 + 558981339994621) * 1000000000000000 + 236653831659861) * 1000000000000000 + 755661964199128) * 1000000000000000 + 763577423014209) * 1000000000000000 + 989682755848823) * 1000000000000000 + 254720790860424) * 1000000000000000 + 285077059301687) * 1000000000000000 + 862751760936445) * 1000000000000000 + 386100726346662) * 1000000000000000 + 177022554965396) * 1000000000000000 + 854081051417336) * 1000000000000000 + 639725723502515) * 1000000000000000 + 683809084691612) * 1000000000000000 + 155844171403089) * 1000000000000000 + 540515465483853) * 1000000000000000 + 121172170277466) * 1000000000000000 + 651673128334724) * 1000000000000000 + 34532283817160) * 1000000000000000 + 625310126384330) * 1000000000000000 + 927565681487457) * 1000000000000000 + 373440119787389) * 1000000000000000 + 851596903650371) * 1000000000000000 + 930035076563420) * 1000000000000000 + 563942813071535) * 1000000000000000 + 247886128937710) * 1000000000000000 + 467328411398794) * 1000000000000000 + 877761335683305) * 1000000000000000 + 316800979334022) * 1000000000000000 + 431156454477746) * 1000000000000000 + 32015297024173) * 1000000000000000 + 156687166520369) * 1000000000000000 + 268834558382554) * 1000000000000000 + 449324237057034) * 1000000000000000 + 464190919228289) * 1000000000000000 + 494987458918426) * 1000000000000000 + 96388428901577) * 1000000000000000 + 511718119971683) * 1000000000000000 + 799061673781278) * 1000000000000000 + 991977484882175) * 1000000000000000 + 601308725498788) * 1000000000000000 + 706148261614306) * 1000000000000000 + 735749582033819) * 1000000000000000 + 374924956133573) * 1000000000000000 + 141532706799377) * 1000000000000000 + 440159020039200) * 1000000000000000 + 505659772130014) * 1000000000000000 + 695992142202854) * 1000000000000000 + 766167579187979) * 1000000000000000 + 398716217347949) * 1000000000000000 + 118087805671195) * 1000000000000000 + 641234047365700) * 1000000000000000 + 590151131770524) * 1000000000000000 + 109127482175834) * 1000000000000000 + 26804333649801) * 1000000000000000 + 375470923179848) * 1000000000000000 + 516391425689664) * 1000000000000000 + 684117164116658) * 1000000000000000 + 844415607971654) * 1000000000000000 + 472484277496088) * 1000000000000000 + 409314138710055) * 1000000000000000 + 381659937331353) * 1000000000000000 + 934769984310075) * 1000000000000000 + 926605162353423) * 1000000000000000 + 955890805932137)
  | 2 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((5786 * 1000000000000000 + 150555020957751) * 1000000000000000 + 507160764130272) * 1000000000000000 + 478713920378641) * 1000000000000000 + 568891409121902) * 1000000000000000 + 452043941732391) * 1000000000000000 + 478965177387971) * 1000000000000000 + 261158033399068) * 1000000000000000 + 173028097446108) * 1000000000000000 + 458049130241902) * 1000000000000000 + 36787666787412) * 1000000000000000 + 954182802840742) * 1000000000000000 + 684403527660224) * 1000000000000000 + 712947989652387) * 1000000000000000 + 725080231441654) * 1000000000000000 + 653488312322518) * 1000000000000000 + 112887380183185) * 1000000000000000 + 43911940736172) * 1000000000000000 + 780219340598341) * 1000000000000000 + 163318190555174) * 1000000000000000 + 743431614836988) * 1000000000000000 + 594127449110528) * 1000000000000000 + 715730521038660) * 1000000000000000 + 821077682709306) * 1000000000000000 + 854568261935290) * 1000000000000000 + 330182934286758) * 1000000000000000 + 900947570785332) * 1000000000000000 + 892720046414658) * 1000000000000000 + 835932013029480) * 1000000000000000 + 702899597278411) * 1000000000000000 + 978357398281673) * 1000000000000000 + 401789252017200) * 1000000000000000 + 298726359556336) * 1000000000000000 + 491246274040779) * 1000000000000000 + 11393864314960) * 1000000000000000 + 802913450454455) * 1000000000000000 + 218180382687320) * 1000000000000000 + 705130008442473) * 1000000000000000 + 399180278465186) * 1000000000000000 + 593915705612564) * 1000000000000000 + 690724297971257) * 1000000000000000 + 378105786158747) * 1000000000000000 + 864444817340526) * 1000000000000000 + 376371838847736) * 1000000000000000 + 336791812911437) * 1000000000000000 + 110308370360513) * 1000000000000000 + 902059856767724) * 1000000000000000 + 640942556421761) * 1000000000000000 + 8203604013869) * 1000000000000000 + 27697396075242) * 1000000000000000 + 895891295624962) * 1000000000000000 + 240454073552562) * 1000000000000000 + 869146219117916) * 1000000000000000 + 751219696800885) * 1000000000000000 + 402620402258194) * 1000000000000000 + 83882515986707) * 1000000000000000 + 767481236599877) * 1000000000000000 + 210148283326062) * 1000000000000000 + 613934262833371) * 1000000000000000 + 597346875003612) * 1000000000000000 + 171228765656328) * 1000000000000000 + 169175407822717) * 1000000000000000 + 299339596543351) * 1000000000000000 + 770467124962253) * 1000000000000000 + 300365235129597) * 1000000000000000 + 706331649279531) * 1000000000000000 + 159681634464747) * 1000000000000000 + 571270994278817) * 1000000000000000 + 259906641817706) * 1000000000000000 + 426055569030241) * 1000000000000000 + 223636479782994) * 1000000000000000 + 997837536653080) * 1000000000000000 + 621592624116103) * 1000000000000000 + 487270091129159) * 1000000000000000 + 963264922978091) * 1000000000000000 + 613630104036633) * 1000000000000000 + 906824257886680) * 1000000000000000 + 113477105419768) * 1000000000000000 + 395323066772166) * 1000000000000000 + 189669850928084) * 1000000000000000 + 509389456704442) * 1000000000000000 + 968527591989884) * 1000000000000000 + 817906281726765) * 1000000000000000 + 734756081876301) * 1000000000000000 + 260389363769791) * 1000000000000000 + 505423663367992) * 1000000000000000 + 503541544256033) * 1000000000000000 + 366839144946290) * 1000000000000000 + 853928804517669) * 1000000000000000 + 143098938859489) * 1000000000000000 + 880591881822659) * 1000000000000000 + 480115122932414) * 1000000000000000 + 946580991210755) * 1000000000000000 + 421264005608660) * 1000000000000000 + 959296219783576) * 1000000000000000 + 682761139996406) * 1000000000000000 + 421975707164613) * 1000000000000000 + 375100593248279) * 1000000000000000 + 932481201499407) * 1000000000000000 + 794009805268374) * 1000000000000000 + 363840490833529) * 1000000000000000 + 927004003060853) * 1000000000000000 + 81517548423758) * 1000000000000000 + 265887150494973) * 1000000000000000 + 553135524443541) * 1000000000000000 + 84103886570971) * 1000000000000000 + 150927932889418) * 1000000000000000 + 921323926229592) * 1000000000000000 + 392016248286293) * 1000000000000000 + 63831840133768) * 1000000000000000 + 324453498132133) * 1000000000000000 + 510849074292171) * 1000000000000000 + 283562976439191) * 1000000000000000 + 559741492592154) * 1000000000000000 + 325046230197271) * 1000000000000000 + 78357154633463) * 1000000000000000 + 432377330061630) * 1000000000000000 + 171097275209788) * 1000000000000000 + 495341684919801) * 1000000000000000 + 132283022527066) * 1000000000000000 + 818811154538027) * 1000000000000000 + 147547397334448) * 1000000000000000 + 812210514949258) * 1000000000000000 + 945388394098253) * 1000000000000000 + 615160889359705) * 1000000000000000 + 371987524089489) * 1000000000000000 + 238509963448889) * 1000000000000000 + 666552437837491) * 1000000000000000 + 165854163709001) * 1000000000000000 + 704123428622407) * 1000000000000000 + 894509919211455) * 1000000000000000 + 234998544491140) * 1000000000000000 + 537331237139136) * 1000000000000000 + 815059752365114) * 1000000000000000 + 13050477375824) * 1000000000000000 + 747811079364586) * 1000000000000000 + 491199401759924) * 1000000000000000 + 712616460616942) * 1000000000000000 + 178549926288032) * 1000000000000000 + 142617810059684) * 1000000000000000 + 515228865997882) * 1000000000000000 + 336814428496741) * 1000000000000000 + 961009850464836) * 1000000000000000 + 170580870204238) * 1000000000000000 + 29751202167887) * 1000000000000000 + 913554959608782) * 1000000000000000 + 568138170015508) * 1000000000000000 + 837277772930158) * 1000000000000000 + 364827063173563) * 1000000000000000 + 307659808004559) * 1000000000000000 + 605450226671042) * 1000000000000000 + 478743060793189) * 1000000000000000 + 61047404428552) * 1000000000000000 + 393215572717177) * 1000000000000000 + 592611977893510) * 1000000000000000 + 342660953230448) * 1000000000000000 + 742467827536295) * 1000000000000000 + 618397248569599) * 1000000000000000 + 758586096545996) * 1000000000000000 + 112046526747553) * 1000000000000000 + 785373551986858) * 1000000000000000 + 270597767734251) * 1000000000000000 + 31623552255835) * 1000000000000000 + 684879525876554) * 1000000000000000 + 90059618014745)
  | 3 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((908627 * 1000000000000000 + 289125939355821) * 1000000000000000 + 203252508205817) * 1000000000000000 + 170632736598556) * 1000000000000000 + 419845026079348) * 1000000000000000 + 135454228518468) * 1000000000000000 + 277261219779150) * 1000000000000000 + 196963545597824) * 1000000000000000 + 267114160521491) * 1000000000000000 + 315178716942899) * 1000000000000000 + 353485647020787) * 1000000000000000 + 899070417732078) * 1000000000000000 + 119689475921381) * 1000000000000000 + 932299969596052) * 1000000000000000 + 707798527599344) * 1000000000000000 + 328859465892034) * 1000000000000000 + 427832087295539) * 1000000000000000 + 47987431100812) * 1000000000000000 + 332366823659167) * 1000000000000000 + 989957830900510) * 1000000000000000 + 74258928971860) * 1000000000000000 + 180752023657093) * 1000000000000000 + 780662033955221) * 1000000000000000 + 137720522585344) * 1000000000000000 + 453640252442285) * 1000000000000000 + 188657757899612) * 1000000000000000 + 833422858139892) * 1000000000000000 + 518777771746966) * 1000000000000000 + 662155986054737) * 1000000000000000 + 829776766426814) * 1000000000000000 + 328128332033454) * 1000000000000000 + 146766025733641) * 1000000000000000 + 696437494897647) * 1000000000000000 + 49559728901312) * 1000000000000000 + 886573495267978) * 1000000000000000 + 517650910152939) * 1000000000000000 + 300711229876799) * 1000000000000000 + 653390457309951) * 1000000000000000 + 623335190928266) * 1000000000000000 + 417884270906711) * 1000000000000000 + 951546065336362) * 1000000000000000 + 761707369606647) * 1000000000000000 + 996772882520793) * 1000000000000000 + 688106523011270) * 1000000000000000 + 306798661386127) * 1000000000000000 + 349818392666730) * 1000000000000000 + 938135590874677) * 1000000000000000 + 426220362701236) * 1000000000000000 + 755752037645097) * 1000000000000000 + 179977362363689) * 1000000000000000 + 203682416747754) * 1000000000000000 + 713708467921404) * 1000000000000000 + 623598485330891) * 1000000000000000 + 212819965247379) * 1000000000000000 + 91585807310594) * 1000000000000000 + 209522390334857) * 1000000000000000 + 798602016620019) * 1000000000000000 + 138800429761640) * 1000000000000000 + 690554706095882) * 1000000000000000 + 34068232411219) * 1000000000000000 + 468528702446460) * 1000000000000000 + 920588179115312) * 1000000000000000 + 666940010664040) * 1000000000000000 + 87940782222080) * 1000000000000000 + 557504089778672) * 1000000000000000 + 951392332832204) * 1000000000000000 + 497779195623197) * 1000000000000000 + 46780769438233) * 1000000000000000 + 841877939363753) * 1000000000000000 + 801864698191819) * 1000000000000000 + 425740755911659) * 1000000000000000 + 429564264603838) * 1000000000000000 + 462013733868712) * 1000000000000000 + 811725370485960) * 1000000000000000 + 987084728865936) * 1000000000000000 + 132463028206969) * 1000000000000000 + 609561617582220) * 1000000000000000 + 358265852874681) * 1000000000000000 + 953196083233545) * 1000000000000000 + 691297900540264) * 1000000000000000 + 586487528540909) * 1000000000000000 + 722289363674003) * 1000000000000000 + 211227618719621) * 1000000000000000 + 83347679046561) * 1000000000000000 + 611118749654498) * 1000000000000000 + 36376637448043) * 1000000000000000 + 157688588165598) * 1000000000000000 + 767973588362057) * 1000000000000000 + 140905564674949) * 1000000000000000 + 189524145741996) * 1000000000000000 + 381622103028522) * 1000000000000000 + 672681294628201) * 1000000000000000 + 204481450597287) * 1000000000000000 + 429493617484627) * 1000000000000000 + 862251097674616) * 1000000000000000 + 238889059684455) * 1000000000000000 + 556198063257124) * 1000000000000000 + 757453107085142) * 1000000000000000 + 100526525975286) * 1000000000000000 + 870543633839855) * 1000000000000000 + 191353090317540) * 1000000000000000 + 297809139833756) * 1000000000000000 + 394323240793846) * 1000000000000000 + 139813548795128) * 1000000000000000 + 593370970040866) * 1000000000000000 + 764831383809548) * 1000000000000000 + 432995428189378) * 1000000000000000 + 380925824481410) * 1000000000000000 + 482589830331161) * 1000000000000000 + 387678937977906) * 1000000000000000 + 370887831265610) * 1000000000000000 + 280926408834747) * 1000000000000000 + 773115160530074) * 1000000000000000 + 892079889472275) * 1000000000000000 + 165607197198289) * 1000000000000000 + 865446235795925) * 1000000000000000 + 191186459021420) * 1000000000000000 + 977859576130582) * 1000000000000000 + 529590041025969) * 1000000000000000 + 341324922911505) * 1000000000000000 + 181208927379309) * 1000000000000000 + 390972464807939) * 1000000000000000 + 163364992534019) * 1000000000000000 + 382307496054391) * 1000000000000000 + 590847153641503) * 1000000000000000 + 517658598376272) * 1000000000000000 + 964142604695992) * 1000000000000000 + 274085242311843) * 1000000000000000 + 937467335761489) * 1000000000000000 + 546665127117668) * 1000000000000000 + 894171080403430) * 1000000000000000 + 158201165937942) * 1000000000000000 + 609592691951824) * 1000000000000000 + 496788472642099) * 1000000000000000 + 906856716496191) * 1000000000000000 + 486082852142962) * 1000000000000000 + 244230455058396) * 1000000000000000 + 208309898278154) * 1000000000000000 + 500395629604070) * 1000000000000000 + 345349410339504) * 1000000000000000 + 804449858839594) * 1000000000000000 + 688489713613937) * 1000000000000000 + 300833416391545) * 1000000000000000 + 702240942376700) * 1000000000000000 + 804001038731083) * 1000000000000000 + 531718961993692) * 1000000000000000 + 995086338438302) * 1000000000000000 + 225115156262778) * 1000000000000000 + 536616587121965) * 1000000000000000 + 112419087047750) * 1000000000000000 + 985213871069439) * 1000000000000000 + 206181960783363) * 1000000000000000 + 821507108715444) * 1000000000000000 + 447122028409574) * 1000000000000000 + 162533884804604) * 1000000000000000 + 821130915450776) * 1000000000000000 + 420526407256788) * 1000000000000000 + 859867493312075) * 1000000000000000 + 385434116498015) * 1000000000000000 + 266210603999089) * 1000000000000000 + 617048649537716) * 1000000000000000 + 464833235393458) * 1000000000000000 + 677003778846637) * 1000000000000000 + 345967287414467) * 1000000000000000 + 909066198943040)
  | 4 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((626877 * 1000000000000000 + 391028547932036) * 1000000000000000 + 483839688641391) * 1000000000000000 + 24109286405700) * 1000000000000000 + 811042737057256) * 1000000000000000 + 726452913328987) * 1000000000000000 + 284926759362872) * 1000000000000000 + 904642827396890) * 1000000000000000 + 498230183847283) * 1000000000000000 + 623900817003615) * 1000000000000000 + 306725105384334) * 1000000000000000 + 647075508971151) * 1000000000000000 + 283465155122996) * 1000000000000000 + 371721515332720) * 1000000000000000 + 766310442300100) * 1000000000000000 + 707920537024164) * 1000000000000000 + 139038579864968) * 1000000000000000 + 709615021727869) * 1000000000000000 + 108843462391211) * 1000000000000000 + 969859819197238) * 1000000000000000 + 599464109143609) * 1000000000000000 + 491527851974378) * 1000000000000000 + 203085951797636) * 1000000000000000 + 79154665710838) * 1000000000000000 + 723932275641724) * 1000000000000000 + 615627851785740) * 1000000000000000 + 10072998126869) * 1000000000000000 + 261436224062362) * 1000000000000000 + 630277291566490) * 1000000000000000 + 328780253305310) * 1000000000000000 + 670611293583640) * 1000000000000000 + 941732792573998) * 1000000000000000 + 687558884874103) * 1000000000000000 + 532884710150464) * 1000000000000000 + 796850870032378) * 1000000000000000 + 661318672212542) * 1000000000000000 + 840271329394820) * 1000000000000000 + 570229893454558) * 1000000000000000 + 261527327336875) * 1000000000000000 + 893866134401205) * 1000000000000000 + 983939859277167) * 1000000000000000 + 341463636915706) * 1000000000000000 + 950090348994757) * 1000000000000000 + 426434939081064) * 1000000000000000 + 866453765340108) * 1000000000000000 + 113133786462194) * 1000000000000000 + 900546944812422) * 1000000000000000 + 106512027668419) * 1000000000000000 + 379059943702486) * 1000000000000000 + 870604506762270) * 1000000000000000 + 410058495776945) * 1000000000000000 + 521118970637662) * 1000000000000000 + 684414023992149) * 1000000000000000 + 908250107817938) * 1000000000000000 + 276539319129648) * 1000000000000000 + 837175409094205) * 1000000000000000 + 32708085299931) * 1000000000000000 + 565274459899734) * 1000000000000000 + 934053450789536) * 1000000000000000 + 628056532007420) * 1000000000000000 + 249842657249551) * 1000000000000000 + 227469221005027) * 1000000000000000 + 883349355646352) * 1000000000000000 + 987349928104195) * 1000000000000000 + 949609417206791) * 1000000000000000 + 968126650702166) * 1000000000000000 + 156248987296471) * 1000000000000000 + 143908617654802) * 1000000000000000 + 771343491928200) * 1000000000000000 + 217796214936985) * 1000000000000000 + 788738686418821) * 1000000000000000 + 478031228659669) * 1000000000000000 + 91179648735978) * 1000000000000000 + 693950866911694) * 1000000000000000 + 597065707182618) * 1000000000000000 + 862327284894142) * 1000000000000000 + 829947462718794) * 1000000000000000 + 703203629317596) * 1000000000000000 + 930764978856484) * 1000000000000000 + 336158777322877) * 1000000000000000 + 686758759157454) * 1000000000000000 + 555379772314942) * 1000000000000000 + 53785493841414) * 1000000000000000 + 101264088897441) * 1000000000000000 + 996749769400145) * 1000000000000000 + 165968590693630) * 1000000000000000 + 22277368996025) * 1000000000000000 + 479673964147744) * 1000000000000000 + 296750232890321) * 1000000000000000 + 666064070784823) * 1000000000000000 + 997969382930554) * 1000000000000000 + 21244009801906) * 1000000000000000 + 416562238381760) * 1000000000000000 + 26624597906654) * 1000000000000000 + 431092438495703) * 1000000000000000 + 505260133102351) * 1000000000000000 + 552302149644320) * 1000000000000000 + 744597958581966) * 1000000000000000 + 654158441800478) * 1000000000000000 + 475714640499252) * 1000000000000000 + 785290316366588) * 1000000000000000 + 867116806249467) * 1000000000000000 + 159938780751637) * 1000000000000000 + 737718452934088) * 1000000000000000 + 806629986288223) * 1000000000000000 + 224230156462188) * 1000000000000000 + 729367691215622) * 1000000000000000 + 741444824890398) * 1000000000000000 + 743527383952965) * 1000000000000000 + 443192449097679) * 1000000000000000 + 513999307432071) * 1000000000000000 + 618389550856750) * 1000000000000000 + 997367894823495) * 1000000000000000 + 882242736944568) * 1000000000000000 + 911755306909504) * 1000000000000000 + 237383273104133) * 1000000000000000 + 647776780716849) * 1000000000000000 + 168776799146279) * 1000000000000000 + 274886047927939) * 1000000000000000 + 529738397614659) * 1000000000000000 + 753076364400759) * 1000000000000000 + 461297875795480) * 1000000000000000 + 62949064485282) * 1000000000000000 + 677303552801037) * 1000000000000000 + 475999064703477) * 1000000000000000 + 207153318077076) * 1000000000000000 + 222206948182899) * 1000000000000000 + 696084272316631) * 1000000000000000 + 51463888229148) * 1000000000000000 + 806787010278882) * 1000000000000000 + 215838847581659) * 1000000000000000 + 203503964986545) * 1000000000000000 + 389995633584464) * 1000000000000000 + 550046102852605) * 1000000000000000 + 38859767521412) * 1000000000000000 + 322855481473861) * 1000000000000000 + 926965714512000) * 1000000000000000 + 241390486207081) * 1000000000000000 + 394815914244648) * 1000000000000000 + 882310507399769) * 1000000000000000 + 748481572674911) * 1000000000000000 + 111737073568469) * 1000000000000000 + 783543378478523) * 1000000000000000 + 609702571793086) * 1000000000000000 + 770436620283328) * 1000000000000000 + 728146401991863) * 1000000000000000 + 131932806827162) * 1000000000000000 + 107062605217220) * 1000000000000000 + 276189722407543) * 1000000000000000 + 925534599383118) * 1000000000000000 + 359031200387941) * 1000000000000000 + 825482525389405) * 1000000000000000 + 481731061738490) * 1000000000000000 + 861979837070669) * 1000000000000000 + 626380038984841) * 1000000000000000 + 68919702866194) * 1000000000000000 + 476664363483310) * 1000000000000000 + 415321013574567) * 1000000000000000 + 395762777640595) * 1000000000000000 + 976945166919282) * 1000000000000000 + 476682224610644) * 1000000000000000 + 74545774333416) * 1000000000000000 + 652153294422146) * 1000000000000000 + 274455110601231) * 1000000000000000 + 656078814478442)
  | 5 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((16726 * 1000000000000000 + 84596974316189) * 1000000000000000 + 72593987233947) * 1000000000000000 + 182496115132746) * 1000000000000000 + 643674069231888) * 1000000000000000 + 491469347996285) * 1000000000000000 + 832537741416257) * 1000000000000000 + 268515436818229) * 1000000000000000 + 663608036044522) * 1000000000000000 + 147074130831012) * 1000000000000000 + 208763381617740) * 1000000000000000 + 533848219377208) * 1000000000000000 + 473707160402221) * 1000000000000000 + 869517038293385) * 1000000000000000 + 529223613285967) * 1000000000000000 + 243123438458775) * 1000000000000000 + 167600466261230) * 1000000000000000 + 341369791140416) * 1000000000000000 + 156189556817777) * 1000000000000000 + 348886729738108) * 1000000000000000 + 988183520352587) * 1000000000000000 + 528963392110695) * 1000000000000000 + 28082138146169) * 1000000000000000 + 105573501357964) * 1000000000000000 + 188672827858017) * 1000000000000000 + 816303396488470) * 1000000000000000 + 763607244588615) * 1000000000000000 + 364502680511240) * 1000000000000000 + 637502946258270) * 1000000000000000 + 5214324899810) * 1000000000000000 + 816897660260431) * 1000000000000000 + 488699583867671) * 1000000000000000 + 135089172711695) * 1000000000000000 + 77667332881341) * 1000000000000000 + 551520539131522) * 1000000000000000 + 100912171280219) * 1000000000000000 + 464869725686597) * 1000000000000000 + 948250319242954) * 1000000000000000 + 931785401232972) * 1000000000000000 + 449489641187430) * 1000000000000000 + 628305210747923) * 1000000000000000 + 744525048983904) * 1000000000000000 + 919521735938394) * 1000000000000000 + 682424808332148) * 1000000000000000 + 803681784722988) * 1000000000000000 + 610944281068300) * 1000000000000000 + 88751697301803) * 1000000000000000 + 987734970851553) * 1000000000000000 + 98146014263903) * 1000000000000000 + 206638175878691) * 1000000000000000 + 639028582339949) * 1000000000000000 + 422085517231683) * 1000000000000000 + 795920987324758) * 1000000000000000 + 821148230330343) * 1000000000000000 + 147251282730294) * 1000000000000000 + 292766927709208) * 1000000000000000 + 389357843847369) * 1000000000000000 + 188142765389662) * 1000000000000000 + 670756640241293) * 1000000000000000 + 722148795439446) * 1000000000000000 + 781537955446394) * 1000000000000000 + 742783742161871) * 1000000000000000 + 990380160653185) * 1000000000000000 + 573536314156444) * 1000000000000000 + 476232092464002) * 1000000000000000 + 616463248031043) * 1000000000000000 + 754160054782710) * 1000000000000000 + 622885804363156) * 1000000000000000 + 944549986759767) * 1000000000000000 + 150639576811997) * 1000000000000000 + 594260281283898) * 1000000000000000 + 123073017196128) * 1000000000000000 + 950544707993256) * 1000000000000000 + 790520426089808) * 1000000000000000 + 299536549109052) * 1000000000000000 + 243088148114408) * 1000000000000000 + 930220526416527) * 1000000000000000 + 157220633233420) * 1000000000000000 + 2606292968631) * 1000000000000000 + 551429466142250) * 1000000000000000 + 702810194356754) * 1000000000000000 + 130188429738145) * 1000000000000000 + 351707465718464) * 1000000000000000 + 825470709209305) * 1000000000000000 + 906258434074350) * 1000000000000000 + 805220467511241) * 1000000000000000 + 771185550713310) * 1000000000000000 + 352128144386910) * 1000000000000000 + 633848819982486) * 1000000000000000 + 666072181245124) * 1000000000000000 + 929917849121823) * 1000000000000000 + 280677218715567) * 1000000000000000 + 145389014045213) * 1000000000000000 + 679180568993815) * 1000000000000000 + 849060643744739) * 1000000000000000 + 296738512470141) * 1000000000000000 + 199009362278352) * 1000000000000000 + 645839485328428) * 1000000000000000 + 588735929730357) * 1000000000000000 + 179049182524766) * 1000000000000000 + 823959368032761) * 1000000000000000 + 236480716090119) * 1000000000000000 + 206715736032491) * 1000000000000000 + 783344384834437) * 1000000000000000 + 184020285244912) * 1000000000000000 + 547958608974587) * 1000000000000000 + 527309089244272) * 1000000000000000 + 165991522207556) * 1000000000000000 + 511463875116950) * 1000000000000000 + 639553845984596) * 1000000000000000 + 852803869848747) * 1000000000000000 + 929811076687021) * 1000000000000000 + 440131138931128) * 1000000000000000 + 967324073496232) * 1000000000000000 + 324836408502016) * 1000000000000000 + 407282821046077) * 1000000000000000 + 353063132436865) * 1000000000000000 + 910020138042348) * 1000000000000000 + 5546530023817) * 1000000000000000 + 763306450576821) * 1000000000000000 + 782097305368363) * 1000000000000000 + 779388900783515) * 1000000000000000 + 526769481236948) * 1000000000000000 + 16087044392887) * 1000000000000000 + 213178365948429) * 1000000000000000 + 352251295127713) * 1000000000000000 + 218696917093292) * 1000000000000000 + 539504650806934) * 1000000000000000 + 8122059271212) * 1000000000000000 + 263596951037286) * 1000000000000000 + 198640668463015) * 1000000000000000 + 954175952718650) * 1000000000000000 + 675128732366309) * 1000000000000000 + 122022063640090) * 1000000000000000 + 730808392393590) * 1000000000000000 + 34587049204684) * 1000000000000000 + 458447951086008) * 1000000000000000 + 347135048325443) * 1000000000000000 + 947004021024115) * 1000000000000000 + 701848367182895) * 1000000000000000 + 262306728169160) * 1000000000000000 + 441382825471182) * 1000000000000000 + 424439843917070) * 1000000000000000 + 482381213994999) * 1000000000000000 + 852736146078452) * 1000000000000000 + 105650644739163) * 1000000000000000 + 754772898872384) * 1000000000000000 + 935662692688742) * 1000000000000000 + 963324096461418) * 1000000000000000 + 689737401012983) * 1000000000000000 + 386018010268757) * 1000000000000000 + 767849011519448) * 1000000000000000 + 598392241915933) * 1000000000000000 + 400787339585515) * 1000000000000000 + 281645715966131) * 1000000000000000 + 43053985348274) * 1000000000000000 + 237167017214018) * 1000000000000000 + 304563223155152) * 1000000000000000 + 126116381191802) * 1000000000000000 + 267721928791513) * 1000000000000000 + 19581691295602) * 1000000000000000 + 829416067728088) * 1000000000000000 + 781025275997175) * 1000000000000000 + 480727128359350) * 1000000000000000 + 994309435086649)
  | 6 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((839723 * 1000000000000000 + 408068537802262) * 1000000000000000 + 998458437343673) * 1000000000000000 + 555390357200282) * 1000000000000000 + 933223782402642) * 1000000000000000 + 158253058120297) * 1000000000000000 + 244614016525090) * 1000000000000000 + 531057871030737) * 1000000000000000 + 496882118021859) * 1000000000000000 + 429826491968886) * 1000000000000000 + 164533011709912) * 1000000000000000 + 137052127405201) * 1000000000000000 + 721169668010641) * 1000000000000000 + 992646146051304) * 1000000000000000 + 747863819328816) * 1000000000000000 + 293213637677714) * 1000000000000000 + 287100427726956) * 1000000000000000 + 92959616209695) * 1000000000000000 + 539722937849403) * 1000000000000000 + 509897637683605) * 1000000000000000 + 536399482086251) * 1000000000000000 + 176015187738808) * 1000000000000000 + 969385736740362) * 1000000000000000 + 834668243501602) * 1000000000000000 + 223797509447947) * 1000000000000000 + 607394682764584) * 1000000000000000 + 476371413981702) * 1000000000000000 + 333481356676612) * 1000000000000000 + 842319579523458) * 1000000000000000 + 434199268233130) * 1000000000000000 + 107942451487381) * 1000000000000000 + 456714746254496) * 1000000000000000 + 233085773586551) * 1000000000000000 + 294174766710910) * 1000000000000000 + 90840790780154) * 1000000000000000 + 724824355345157) * 1000000000000000 + 354895952262480) * 1000000000000000 + 82164483882954) * 1000000000000000 + 398493833934645) * 1000000000000000 + 494228462364069) * 1000000000000000 + 85564844008858) * 1000000000000000 + 433769384706020) * 1000000000000000 + 415423729917178) * 1000000000000000 + 807425810610107) * 1000000000000000 + 552108301679751) * 1000000000000000 + 441073786672211) * 1000000000000000 + 153829276026403) * 1000000000000000 + 939516838362633) * 1000000000000000 + 925548946310762) * 1000000000000000 + 321033510592334) * 1000000000000000 + 124134328006565) * 1000000000000000 + 50574565285515) * 1000000000000000 + 795298284911875) * 1000000000000000 + 387444618510273) * 1000000000000000 + 28554798798609) * 1000000000000000 + 767564274270029) * 1000000000000000 + 105069034627010) * 1000000000000000 + 850412275042812) * 1000000000000000 + 401913791889441) * 1000000000000000 + 824731395719262) * 1000000000000000 + 555578934623707) * 1000000000000000 + 126908809793281) * 1000000000000000 + 570498902272233) * 1000000000000000 + 829253722871351) * 1000000000000000 + 503249565991570) * 1000000000000000 + 650606870034725) * 1000000000000000 + 875265678939960) * 1000000000000000 + 159483442864186) * 1000000000000000 + 788938927086509) * 1000000000000000 + 452362049984280) * 1000000000000000 + 38780875920488) * 1000000000000000 + 728634687559116) * 1000000000000000 + 896934608457933) * 1000000000000000 + 915254012653758) * 1000000000000000 + 519158014124190) * 1000000000000000 + 792949899023172) * 1000000000000000 + 976319938640178) * 1000000000000000 + 803425524193440) * 1000000000000000 + 494845804845065) * 1000000000000000 + 35837491221952) * 1000000000000000 + 477057850119042) * 1000000000000000 + 301877798884221) * 1000000000000000 + 274475193928459) * 1000000000000000 + 200514974391656) * 1000000000000000 + 938521725500830) * 1000000000000000 + 681555216942053) * 1000000000000000 + 591982226785269) * 1000000000000000 + 122837802132565) * 1000000000000000 + 52198139717091) * 1000000000000000 + 823477298001258) * 1000000000000000 + 81175859210465) * 1000000000000000 + 43412940145046) * 1000000000000000 + 428398649404150) * 1000000000000000 + 512908653060214) * 1000000000000000 + 777637867828828) * 1000000000000000 + 746210279618434) * 1000000000000000 + 492735767495076) * 1000000000000000 + 933176771853278) * 1000000000000000 + 977518273370799) * 1000000000000000 + 201511178112622) * 1000000000000000 + 373775388345471) * 1000000000000000 + 570522409429901) * 1000000000000000 + 864217325363689) * 1000000000000000 + 747976142871939) * 1000000000000000 + 56965965235819) * 1000000000000000 + 883274611728489) * 1000000000000000 + 439007536343444) * 1000000000000000 + 240573096132903) * 1000000000000000 + 524045383507399) * 1000000000000000 + 553604423686424) * 1000000000000000 + 978067871949596) * 1000000000000000 + 879547138482433) * 1000000000000000 + 536627737723915) * 1000000000000000 + 269966241681496) * 1000000000000000 + 231866343812524) * 1000000000000000 + 706118028491255) * 1000000000000000 + 841206851384869) * 1000000000000000 + 981941175157050) * 1000000000000000 + 339013209212071) * 1000000000000000 + 144285475991754) * 1000000000000000 + 99854494750560) * 1000000000000000 + 980070693530107) * 1000000000000000 + 370057489348801) * 1000000000000000 + 535338820027072) * 1000000000000000 + 628873554550892) * 1000000000000000 + 3036424391068) * 1000000000000000 + 721203565689742) * 1000000000000000 + 832073742963585) * 1000000000000000 + 394309550018908) * 1000000000000000 + 455432290565156) * 1000000000000000 + 503979745371501) * 1000000000000000 + 796509367909619) * 1000000000000000 + 574558184030282) * 1000000000000000 + 217794836051904) * 1000000000000000 + 272382891032437) * 1000000000000000 + 469965495254066) * 1000000000000000 + 555504805568056) * 1000000000000000 + 482296091612269) * 1000000000000000 + 267378604307093) * 1000000000000000 + 304411231446615) * 1000000000000000 + 100628671433320) * 1000000000000000 + 798333380561818) * 1000000000000000 + 251999981459866) * 1000000000000000 + 877471689420617) * 1000000000000000 + 825246038306312) * 1000000000000000 + 820723560156121) * 1000000000000000 + 548172392820148) * 1000000000000000 + 54482769103897) * 1000000000000000 + 710387696013293) * 1000000000000000 + 338996458940626) * 1000000000000000 + 651000851521872) * 1000000000000000 + 482586879815401) * 1000000000000000 + 905969046041875) * 1000000000000000 + 752066741470695) * 1000000000000000 + 554872063028493) * 1000000000000000 + 51161490199530) * 1000000000000000 + 744214493438565) * 1000000000000000 + 915862565315816) * 1000000000000000 + 267973961998605) * 1000000000000000 + 279582134924485) * 1000000000000000 + 917768086395508) * 1000000000000000 + 647467293376526) * 1000000000000000 + 900500399309765) * 1000000000000000 + 724555186805542) * 1000000000000000 + 477426135976497)
  | 7 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((857489 * 1000000000000000 + 730984925947978) * 1000000000000000 + 918100240577379) * 1000000000000000 + 78732315618339) * 1000000000000000 + 879317950999625) * 1000000000000000 + 987736986301137) * 1000000000000000 + 848668027528019) * 1000000000000000 + 264096997805929) * 1000000000000000 + 335234179939119) * 1000000000000000 + 434823349190753) * 1000000000000000 + 867491825639721) * 1000000000000000 + 568559942737752) * 1000000000000000 + 31183644701534) * 1000000000000000 + 192078066954069) * 1000000000000000 + 42700966503985) * 1000000000000000 + 746825942030714) * 1000000000000000 + 17484252492457) * 1000000000000000 + 36992518595513) * 1000000000000000 + 889940779255341) * 1000000000000000 + 745853549304109) * 1000000000000000 + 254251074917209) * 1000000000000000 + 425796040333036) * 1000000000000000 + 802303979564303) * 1000000000000000 + 271286449094106) * 1000000000000000 + 810355785075777) * 1000000000000000 + 157101123529177) * 1000000000000000 + 646834356601795) * 1000000000000000 + 241424912706813) * 1000000000000000 + 550044348997675) * 1000000000000000 + 798753117145047) * 1000000000000000 + 988086288635683) * 1000000000000000 + 769715172480588) * 1000000000000000 + 180038705985367) * 1000000000000000 + 753801214787963) * 1000000000000000 + 191477240029211) * 1000000000000000 + 918664346233207) * 1000000000000000 + 381298130312963) * 1000000000000000 + 667261647812475) * 1000000000000000 + 975428814564558) * 1000000000000000 + 336689749459577) * 1000000000000000 + 118165599329844) * 1000000000000000 + 91753923053118) * 1000000000000000 + 747363288120380) * 1000000000000000 + 734339256844095) * 1000000000000000 + 900527246095051) * 1000000000000000 + 778705305526758) * 1000000000000000 + 339460231185428) * 1000000000000000 + 505727423038837) * 1000000000000000 + 264250127102847) * 1000000000000000 + 623251295282485) * 1000000000000000 + 737193134886723) * 1000000000000000 + 70638066341162) * 1000000000000000 + 621541341592438) * 1000000000000000 + 696294475443327) * 1000000000000000 + 299108658858579) * 1000000000000000 + 228935586858767) * 1000000000000000 + 863882704008695) * 1000000000000000 + 120232502697764) * 1000000000000000 + 793143681899148) * 1000000000000000 + 210920232437386) * 1000000000000000 + 733828127518408) * 1000000000000000 + 80111874148274) * 1000000000000000 + 809000363464517) * 1000000000000000 + 332128736195369) * 1000000000000000 + 667689289300397) * 1000000000000000 + 276060393099698) * 1000000000000000 + 689806628692370) * 1000000000000000 + 607584000692331) * 1000000000000000 + 626437016904741) * 1000000000000000 + 586438967192328) * 1000000000000000 + 284952389157952) * 1000000000000000 + 488486355664823) * 1000000000000000 + 535827277552489) * 1000000000000000 + 737510950743937) * 1000000000000000 + 663482040355467) * 1000000000000000 + 562997967112303) * 1000000000000000 + 478385568810693) * 1000000000000000 + 357035406642792) * 1000000000000000 + 375092125685593) * 1000000000000000 + 32807984822972) * 1000000000000000 + 667549207600195) * 1000000000000000 + 796060053693995) * 1000000000000000 + 495034726592863) * 1000000000000000 + 460297027605623) * 1000000000000000 + 500572377064613) * 1000000000000000 + 440134141914253) * 1000000000000000 + 242779963326575) * 1000000000000000 + 992768067417191) * 1000000000000000 + 92140438381201) * 1000000000000000 + 782616611978680) * 1000000000000000 + 574216363727681) * 1000000000000000 + 629770687635787) * 1000000000000000 + 9469364376234) * 1000000000000000 + 967111926258833) * 1000000000000000 + 608220098080243) * 1000000000000000 + 643733550109509) * 1000000000000000 + 903644511778979) * 1000000000000000 + 816089597680867) * 1000000000000000 + 140424473900866) * 1000000000000000 + 608625719015312) * 1000000000000000 + 24867166229254) * 1000000000000000 + 412889486509624) * 1000000000000000 + 945065165250706) * 1000000000000000 + 425223615015365) * 1000000000000000 + 145360489082524) * 1000000000000000 + 294335634847005) * 1000000000000000 + 168636795835251) * 1000000000000000 + 626502090946764) * 1000000000000000 + 723909886738741) * 1000000000000000 + 620625649353460) * 1000000000000000 + 722947513115286) * 1000000000000000 + 44940941110064) * 1000000000000000 + 903104306537094) * 1000000000000000 + 485247753193760) * 1000000000000000 + 359844282141698) * 1000000000000000 + 520052966238846) * 1000000000000000 + 438423714294946) * 1000000000000000 + 442516553593774) * 1000000000000000 + 653106429057485) * 1000000000000000 + 292680356979984) * 1000000000000000 + 28198395575927) * 1000000000000000 + 542815775308252) * 1000000000000000 + 145067064648814) * 1000000000000000 + 187544032837443) * 1000000000000000 + 198022247753348) * 1000000000000000 + 853626672204882) * 1000000000000000 + 12110785598726) * 1000000000000000 + 808358810744755) * 1000000000000000 + 635981959085243) * 1000000000000000 + 652599697986540) * 1000000000000000 + 254499775978760) * 1000000000000000 + 483276389404849) * 1000000000000000 + 852074808076008) * 1000000000000000 + 466392892523126) * 1000000000000000 + 263287434119801) * 1000000000000000 + 226928280069820) * 1000000000000000 + 484945361242715) * 1000000000000000 + 367770039869601) * 1000000000000000 + 818719581287898) * 1000000000000000 + 542823865592484) * 1000000000000000 + 102448260952686) * 1000000000000000 + 163422820647849) * 1000000000000000 + 528975947430051) * 1000000000000000 + 704799573157324) * 1000000000000000 + 913061006869681) * 1000000000000000 + 622733903941432) * 1000000000000000 + 814020120403747) * 1000000000000000 + 437438057622928) * 1000000000000000 + 236555053802869) * 1000000000000000 + 141383365587732) * 1000000000000000 + 693229897825748) * 1000000000000000 + 377477685244963) * 1000000000000000 + 910970463276095) * 1000000000000000 + 138369861218557) * 1000000000000000 + 208574216256217) * 1000000000000000 + 565108335144868) * 1000000000000000 + 988315233786161) * 1000000000000000 + 234808800707327) * 1000000000000000 + 599722728590821) * 1000000000000000 + 564584428702860) * 1000000000000000 + 646024555640862) * 1000000000000000 + 284574728669902) * 1000000000000000 + 580638897140318) * 1000000000000000 + 536396231795242) * 1000000000000000 + 240014695858409)
  | 8 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((3794 * 1000000000000000 + 7350665627207) * 1000000000000000 + 751628799661453) * 1000000000000000 + 374663338296577) * 1000000000000000 + 84247579720601) * 1000000000000000 + 634836282645374) * 1000000000000000 + 3518064572780) * 1000000000000000 + 920903955649920) * 1000000000000000 + 254618156472654) * 1000000000000000 + 758665245662063) * 1000000000000000 + 704422712718020) * 1000000000000000 + 133928819681042) * 1000000000000000 + 59697025527018) * 1000000000000000 + 719056556883288) * 1000000000000000 + 199244051130191) * 1000000000000000 + 128285113771779) * 1000000000000000 + 872259711455193) * 1000000000000000 + 379776340890216) * 1000000000000000 + 315383658686500) * 1000000000000000 + 435374369222956) * 1000000000000000 + 687953369012557) * 1000000000000000 + 589027577696470) * 1000000000000000 + 813369573331448) * 1000000000000000 + 190346957595946) * 1000000000000000 + 965876089381320) * 1000000000000000 + 627304109609768) * 1000000000000000 + 113347757077253) * 1000000000000000 + 787343664271998) * 1000000000000000 + 887871545024073) * 1000000000000000 + 327980573428904) * 1000000000000000 + 331945646155454) * 1000000000000000 + 376492365242717) * 1000000000000000 + 563114592797147) * 1000000000000000 + 747843548669757) * 1000000000000000 + 555436175967141) * 1000000000000000 + 565675484063912) * 1000000000000000 + 2491390734498) * 1000000000000000 + 6118358921425) * 1000000000000000 + 156449744403817) * 1000000000000000 + 136052373907021) * 1000000000000000 + 326802694859655) * 1000000000000000 + 999464812691021) * 1000000000000000 + 217872082131646) * 1000000000000000 + 128619139207613) * 1000000000000000 + 245872405195533) * 1000000000000000 + 59433957150576) * 1000000000000000 + 537539557746213) * 1000000000000000 + 116788133763264) * 1000000000000000 + 407670224523788) * 1000000000000000 + 173162903423582) * 1000000000000000 + 19846795470787) * 1000000000000000 + 369985842995624) * 1000000000000000 + 945611810093684) * 1000000000000000 + 8663081792264) * 1000000000000000 + 6188042097032) * 1000000000000000 + 487782494836504) * 1000000000000000 + 531875696977353) * 1000000000000000 + 908037298779252) * 1000000000000000 + 914232797310809) * 1000000000000000 + 559377442128657) * 1000000000000000 + 190123860917729) * 1000000000000000 + 27660180308285) * 1000000000000000 + 11287151647373) * 1000000000000000 + 424034077031432) * 1000000000000000 + 613116105051734) * 1000000000000000 + 981102967600381) * 1000000000000000 + 725036379636189) * 1000000000000000 + 926186732010435) * 1000000000000000 + 797820415251989) * 1000000000000000 + 811564099067082) * 1000000000000000 + 633959056026036) * 1000000000000000 + 736065513619023) * 1000000000000000 + 890986688948410) * 1000000000000000 + 259505512500455) * 1000000000000000 + 424142748197561) * 1000000000000000 + 235792266789471) * 1000000000000000 + 596831259070303) * 1000000000000000 + 720831620182581) * 1000000000000000 + 408180005620529) * 1000000000000000 + 743202543817765) * 1000000000000000 + 766811135891468) * 1000000000000000 + 928338017840552) * 1000000000000000 + 593518841970426) * 1000000000000000 + 876773718877237) * 1000000000000000 + 753568851648102) * 1000000000000000 + 704775027890339) * 1000000000000000 + 439459134427942) * 1000000000000000 + 478110634691724) * 1000000000000000 + 598648931756738) * 1000000000000000 + 828256056534582) * 1000000000000000 + 355080717284581) * 1000000000000000 + 140633849913426) * 1000000000000000 + 576325836519219) * 1000000000000000 + 676426985119812) * 1000000000000000 + 789376789004646) * 1000000000000000 + 402479892969131) * 1000000000000000 + 382866422126165) * 1000000000000000 + 65284696621796) * 1000000000000000 + 969724943894636) * 1000000000000000 + 208163054735385) * 1000000000000000 + 145848581640865) * 1000000000000000 + 167322987985421) * 1000000000000000 + 317306404385003) * 1000000000000000 + 785607693554293) * 1000000000000000 + 429048583337520) * 1000000000000000 + 645564226672959) * 1000000000000000 + 753879537343523) * 1000000000000000 + 988022497722780) * 1000000000000000 + 927002145671668) * 1000000000000000 + 294708261869271) * 1000000000000000 + 329485774876639) * 1000000000000000 + 380378289010754) * 1000000000000000 + 396627868140708) * 1000000000000000 + 633793649627685) * 1000000000000000 + 450140262608967) * 1000000000000000 + 758949386031816) * 1000000000000000 + 430215432701984) * 1000000000000000 + 79553615052227) * 1000000000000000 + 845309152681488) * 1000000000000000 + 899078901972061) * 1000000000000000 + 666724295630177) * 1000000000000000 + 483122428266437) * 1000000000000000 + 747384977803592) * 1000000000000000 + 602646426273872) * 1000000000000000 + 470966365837055) * 1000000000000000 + 308538428907356) * 1000000000000000 + 401153875316225) * 1000000000000000 + 694689817213496) * 1000000000000000 + 92656794895720) * 1000000000000000 + 760161188778656) * 1000000000000000 + 561290124592422) * 1000000000000000 + 76431435032406) * 1000000000000000 + 565780739443888) * 1000000000000000 + 260597076650342) * 1000000000000000 + 981171777166328) * 1000000000000000 + 335243738692722) * 1000000000000000 + 872483193136498) * 1000000000000000 + 188743023041811) * 1000000000000000 + 480517258023475) * 1000000000000000 + 614667567617517) * 1000000000000000 + 523778159505999) * 1000000000000000 + 167723714463915) * 1000000000000000 + 447735543560496) * 1000000000000000 + 472527127123860) * 1000000000000000 + 251490597163467) * 1000000000000000 + 385859029805747) * 1000000000000000 + 710831644688400) * 1000000000000000 + 551775109552108) * 1000000000000000 + 879742537917918) * 1000000000000000 + 422557352340419) * 1000000000000000 + 331458075760375) * 1000000000000000 + 667853069124202) * 1000000000000000 + 406400842440243) * 1000000000000000 + 413504014754456) * 1000000000000000 + 996948986501853) * 1000000000000000 + 923067679984034) * 1000000000000000 + 764198990400171) * 1000000000000000 + 276383287876398) * 1000000000000000 + 730360159484010) * 1000000000000000 + 522473722775702) * 1000000000000000 + 362715100047230) * 1000000000000000 + 174156505966662) * 1000000000000000 + 107990288984822) * 1000000000000000 + 341850615117537) * 1000000000000000 + 677749849216052)
  | 9 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1053817 * 1000000000000000 + 76488741705245) * 1000000000000000 + 454619626281181) * 1000000000000000 + 410717457090349) * 1000000000000000 + 981509753796584) * 1000000000000000 + 892471201844420) * 1000000000000000 + 407316740271864) * 1000000000000000 + 460309388246251) * 1000000000000000 + 618882624497237) * 1000000000000000 + 796597970654554) * 1000000000000000 + 732304653749690) * 1000000000000000 + 192859026391245) * 1000000000000000 + 535632235595626) * 1000000000000000 + 625352038872029) * 1000000000000000 + 594792286964006) * 1000000000000000 + 45523452525666) * 1000000000000000 + 166975385200845) * 1000000000000000 + 571137090468666) * 1000000000000000 + 632845798940562) * 1000000000000000 + 874881878475667) * 1000000000000000 + 494400244570058) * 1000000000000000 + 965239309175412) * 1000000000000000 + 205914449950263) * 1000000000000000 + 482596533990927) * 1000000000000000 + 680335722066948) * 1000000000000000 + 333856624028573) * 1000000000000000 + 649499335774167) * 1000000000000000 + 331556386810841) * 1000000000000000 + 56626735983981) * 1000000000000000 + 852030605470611) * 1000000000000000 + 329092943443119) * 1000000000000000 + 378923153215454) * 1000000000000000 + 956825975532082) * 1000000000000000 + 458369300809760) * 1000000000000000 + 615872832696890) * 1000000000000000 + 216223187881833) * 1000000000000000 + 793854683228138) * 1000000000000000 + 194545793525276) * 1000000000000000 + 247801908452728) * 1000000000000000 + 160940155973998) * 1000000000000000 + 213004701384529) * 1000000000000000 + 63242670998660) * 1000000000000000 + 23107343151356) * 1000000000000000 + 786962720465808) * 1000000000000000 + 169819456657683) * 1000000000000000 + 346143051354646) * 1000000000000000 + 486027112213603) * 1000000000000000 + 957308722169058) * 1000000000000000 + 338600976423483) * 1000000000000000 + 334419739658157) * 1000000000000000 + 512764198184539) * 1000000000000000 + 105799989670120) * 1000000000000000 + 780772930900154) * 1000000000000000 + 817936945336586) * 1000000000000000 + 77008233793276) * 1000000000000000 + 430664647399967) * 1000000000000000 + 917381412823823) * 1000000000000000 + 978287655053954) * 1000000000000000 + 875492361733016) * 1000000000000000 + 783166072461538) * 1000000000000000 + 553088948938039) * 1000000000000000 + 219505338431854) * 1000000000000000 + 331982983297830) * 1000000000000000 + 217846277536592) * 1000000000000000 + 52734787232952) * 1000000000000000 + 520701208224925) * 1000000000000000 + 562024809090646) * 1000000000000000 + 317380208826357) * 1000000000000000 + 953247662264744) * 1000000000000000 + 970384003697139) * 1000000000000000 + 449553597985416) * 1000000000000000 + 625291259338128) * 1000000000000000 + 981391015169908) * 1000000000000000 + 509950732977435) * 1000000000000000 + 625046132586493) * 1000000000000000 + 781997541500204) * 1000000000000000 + 756514722094297) * 1000000000000000 + 387496939649944) * 1000000000000000 + 443450071312450) * 1000000000000000 + 804084643071067) * 1000000000000000 + 305181329382644) * 1000000000000000 + 917780216660563) * 1000000000000000 + 316254185744797) * 1000000000000000 + 383960873041827) * 1000000000000000 + 177514208715013) * 1000000000000000 + 181236542753398) * 1000000000000000 + 848454259486225) * 1000000000000000 + 592095526349039) * 1000000000000000 + 316187599994826) * 1000000000000000 + 761853274213010) * 1000000000000000 + 852793472001875) * 1000000000000000 + 284928287158899) * 1000000000000000 + 452116751520919) * 1000000000000000 + 73067912371810) * 1000000000000000 + 687959593397261) * 1000000000000000 + 486686790344700) * 1000000000000000 + 504970496567606) * 1000000000000000 + 136225846609853) * 1000000000000000 + 412586183166068) * 1000000000000000 + 473443055137648) * 1000000000000000 + 475750993412227) * 1000000000000000 + 963068427200269) * 1000000000000000 + 281513702371055) * 1000000000000000 + 712221139987637) * 1000000000000000 + 899317594635041) * 1000000000000000 + 160880109047663) * 1000000000000000 + 603949509789387) * 1000000000000000 + 409273170153473) * 1000000000000000 + 649513290691186) * 1000000000000000 + 630066703390327) * 1000000000000000 + 299749839692876) * 1000000000000000 + 574800693194247) * 1000000000000000 + 348290594550613) * 1000000000000000 + 666980412517620) * 1000000000000000 + 216673153458781) * 1000000000000000 + 577123253814829) * 1000000000000000 + 4790581570615) * 1000000000000000 + 472713517911509) * 1000000000000000 + 406522089264104) * 1000000000000000 + 267096817023267) * 1000000000000000 + 697690167847216) * 1000000000000000 + 908512561195053) * 1000000000000000 + 908069988334889) * 1000000000000000 + 396342573070314) * 1000000000000000 + 616514153668497) * 1000000000000000 + 422355297683602) * 1000000000000000 + 264338275242230) * 1000000000000000 + 757015526555707) * 1000000000000000 + 898453675411660) * 1000000000000000 + 471120462472503) * 1000000000000000 + 661442333218325) * 1000000000000000 + 675521331043065) * 1000000000000000 + 13242012769817) * 1000000000000000 + 906431664063318) * 1000000000000000 + 147177325114286) * 1000000000000000 + 984118936714843) * 1000000000000000 + 146274710061435) * 1000000000000000 + 446087030342193) * 1000000000000000 + 602477513754575) * 1000000000000000 + 299393777760867) * 1000000000000000 + 363835415845512) * 1000000000000000 + 635634967748631) * 1000000000000000 + 745592392762774) * 1000000000000000 + 916308106537836) * 1000000000000000 + 587795811683596) * 1000000000000000 + 577485241788338) * 1000000000000000 + 857663813138131) * 1000000000000000 + 910634872823867) * 1000000000000000 + 31815562425555) * 1000000000000000 + 249874147507279) * 1000000000000000 + 277105756327541) * 1000000000000000 + 447323401881264) * 1000000000000000 + 585779070931115) * 1000000000000000 + 809893663026137) * 1000000000000000 + 231563901850187) * 1000000000000000 + 917576978677886) * 1000000000000000 + 339103496318242) * 1000000000000000 + 664122808722956) * 1000000000000000 + 782527663481298) * 1000000000000000 + 41396866691322) * 1000000000000000 + 545906292192164) * 1000000000000000 + 718719832335876) * 1000000000000000 + 894326711730798) * 1000000000000000 + 876172017257417) * 1000000000000000 + 54190405259345)
  | 10 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((64743 * 1000000000000000 + 217649806781773) * 1000000000000000 + 460881096413830) * 1000000000000000 + 894752602727518) * 1000000000000000 + 501016948538838) * 1000000000000000 + 690721137784236) * 1000000000000000 + 246918478451814) * 1000000000000000 + 933637702768463) * 1000000000000000 + 245363698543110) * 1000000000000000 + 695502210884670) * 1000000000000000 + 99143559364211) * 1000000000000000 + 209802111279684) * 1000000000000000 + 511974145026243) * 1000000000000000 + 274028265173165) * 1000000000000000 + 401576394682218) * 1000000000000000 + 740672229116210) * 1000000000000000 + 431600657272870) * 1000000000000000 + 830053682693852) * 1000000000000000 + 246725807586132) * 1000000000000000 + 850603264239756) * 1000000000000000 + 992735016904020) * 1000000000000000 + 414098922399743) * 1000000000000000 + 913555188663440) * 1000000000000000 + 762013951306274) * 1000000000000000 + 367917749306144) * 1000000000000000 + 22302721018770) * 1000000000000000 + 120715614690825) * 1000000000000000 + 921961365193081) * 1000000000000000 + 754851067845632) * 1000000000000000 + 246890316922750) * 1000000000000000 + 480162562343826) * 1000000000000000 + 848340186145306) * 1000000000000000 + 290486356747513) * 1000000000000000 + 955837790950325) * 1000000000000000 + 258090914909149) * 1000000000000000 + 238585592015403) * 1000000000000000 + 261226446007156) * 1000000000000000 + 28959211622564) * 1000000000000000 + 170442457956986) * 1000000000000000 + 956818042567876) * 1000000000000000 + 761754265742069) * 1000000000000000 + 45840054299415) * 1000000000000000 + 75552360944660) * 1000000000000000 + 229835389596129) * 1000000000000000 + 656953139697689) * 1000000000000000 + 590086114540606) * 1000000000000000 + 680906089751946) * 1000000000000000 + 647882512720908) * 1000000000000000 + 709468284017877) * 1000000000000000 + 630241319261719) * 1000000000000000 + 96016879176160) * 1000000000000000 + 152286477811646) * 1000000000000000 + 338327553810774) * 1000000000000000 + 499373560115201) * 1000000000000000 + 971593443267543) * 1000000000000000 + 202100417944132) * 1000000000000000 + 101264482836649) * 1000000000000000 + 418527163167144) * 1000000000000000 + 305955683775087) * 1000000000000000 + 941940429674596) * 1000000000000000 + 971608886250074) * 1000000000000000 + 961807984903419) * 1000000000000000 + 412956096965232) * 1000000000000000 + 980790922252233) * 1000000000000000 + 166917505416504) * 1000000000000000 + 150304102283017) * 1000000000000000 + 882210128198507) * 1000000000000000 + 276006837619475) * 1000000000000000 + 990051781322926) * 1000000000000000 + 135014724444261) * 1000000000000000 + 266770223672947) * 1000000000000000 + 725884459831120) * 1000000000000000 + 377707643855279) * 1000000000000000 + 527587662292532) * 1000000000000000 + 107107189756572) * 1000000000000000 + 280057392305146) * 1000000000000000 + 914903422888707) * 1000000000000000 + 381016341150006) * 1000000000000000 + 228968642778806) * 1000000000000000 + 995277357117974) * 1000000000000000 + 3911162466942) * 1000000000000000 + 849134446271081) * 1000000000000000 + 157431217164230) * 1000000000000000 + 581665863241866) * 1000000000000000 + 114214869298923) * 1000000000000000 + 736419108800520) * 1000000000000000 + 654043522997983) * 1000000000000000 + 927977714336809) * 1000000000000000 + 778701568457207) * 1000000000000000 + 191432555192382) * 1000000000000000 + 35323017148347) * 1000000000000000 + 91593554747187) * 1000000000000000 + 664119906521150) * 1000000000000000 + 520171368978155) * 1000000000000000 + 2244172503657) * 1000000000000000 + 573487152056631) * 1000000000000000 + 536963125778388) * 1000000000000000 + 62051942733140) * 1000000000000000 + 317020660998081) * 1000000000000000 + 220245493799618) * 1000000000000000 + 949380250944647) * 1000000000000000 + 616523212093395) * 1000000000000000 + 177369019063365) * 1000000000000000 + 444239643518692) * 1000000000000000 + 224342945010965) * 1000000000000000 + 563177597028280) * 1000000000000000 + 702815887711584) * 1000000000000000 + 180072877625490) * 1000000000000000 + 655506011597657) * 1000000000000000 + 948387126080589) * 1000000000000000 + 121014130884546) * 1000000000000000 + 41273020829177) * 1000000000000000 + 206646061116861) * 1000000000000000 + 434070650969966) * 1000000000000000 + 167353150357782) * 1000000000000000 + 224857292931865) * 1000000000000000 + 637706958805489) * 1000000000000000 + 234985427164408) * 1000000000000000 + 458517131598594) * 1000000000000000 + 701780529438856) * 1000000000000000 + 121944443526676) * 1000000000000000 + 947651941974859) * 1000000000000000 + 843384385434392) * 1000000000000000 + 497947928676634) * 1000000000000000 + 130260423552749) * 1000000000000000 + 334307143608523) * 1000000000000000 + 544251014056845) * 1000000000000000 + 621069676064131) * 1000000000000000 + 905457755864605) * 1000000000000000 + 739492477943311) * 1000000000000000 + 817047021780727) * 1000000000000000 + 433490170972182) * 1000000000000000 + 953532255957598) * 1000000000000000 + 715679782135208) * 1000000000000000 + 137780949799195) * 1000000000000000 + 249158697194218) * 1000000000000000 + 540622544622405) * 1000000000000000 + 471358480384019) * 1000000000000000 + 451645835679801) * 1000000000000000 + 116608247289180) * 1000000000000000 + 114275784379609) * 1000000000000000 + 59857838981489) * 1000000000000000 + 618935486551881) * 1000000000000000 + 376195998095456) * 1000000000000000 + 200748532802864) * 1000000000000000 + 325576541580256) * 1000000000000000 + 595444520367040) * 1000000000000000 + 423126143728614) * 1000000000000000 + 92112715336890) * 1000000000000000 + 192738631701826) * 1000000000000000 + 131059962553445) * 1000000000000000 + 580659902914582) * 1000000000000000 + 564901123012051) * 1000000000000000 + 243882345770634) * 1000000000000000 + 887046645590390) * 1000000000000000 + 898133813137493) * 1000000000000000 + 380406856416029) * 1000000000000000 + 835887951001743) * 1000000000000000 + 536132324162386) * 1000000000000000 + 310354883491526) * 1000000000000000 + 218679999691057) * 1000000000000000 + 139556604138634) * 1000000000000000 + 425836839971465) * 1000000000000000 + 673217727413312) * 1000000000000000 + 350419227377754)
  | 11 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((3391 * 1000000000000000 + 572830112454574) * 1000000000000000 + 54642326091463) * 1000000000000000 + 469569042540080) * 1000000000000000 + 508974154219157) * 1000000000000000 + 462379245669090) * 1000000000000000 + 117318134510703) * 1000000000000000 + 801445450383495) * 1000000000000000 + 636058767559277) * 1000000000000000 + 645359350853749) * 1000000000000000 + 45675876274176) * 1000000000000000 + 288606442468520) * 1000000000000000 + 535301240355482) * 1000000000000000 + 287767417313986) * 1000000000000000 + 820354544723586) * 1000000000000000 + 355076603076359) * 1000000000000000 + 408261905852170) * 1000000000000000 + 43664394178887) * 1000000000000000 + 756589523821489) * 1000000000000000 + 214846126247724) * 1000000000000000 + 24651130320361) * 1000000000000000 + 665134670194606) * 1000000000000000 + 895418779268746) * 1000000000000000 + 998919910313893) * 1000000000000000 + 620818518983838) * 1000000000000000 + 524790034057298) * 1000000000000000 + 520563834436318) * 1000000000000000 + 592040916581045) * 1000000000000000 + 929325055852668) * 1000000000000000 + 838688304378685) * 1000000000000000 + 938921133250888) * 1000000000000000 + 952258772053047) * 1000000000000000 + 326368611736864) * 1000000000000000 + 19102726028183) * 1000000000000000 + 204235380074212) * 1000000000000000 + 630398446441478) * 1000000000000000 + 983360558542543) * 1000000000000000 + 704522245631898) * 1000000000000000 + 544141461911341) * 1000000000000000 + 378575731370708) * 1000000000000000 + 646296836516365) * 1000000000000000 + 522231844716005) * 1000000000000000 + 202225635369340) * 1000000000000000 + 850462592644312) * 1000000000000000 + 186499706957949) * 1000000000000000 + 257040580454655) * 1000000000000000 + 439628818494947) * 1000000000000000 + 33405280385848) * 1000000000000000 + 741648630653608) * 1000000000000000 + 526579762012583) * 1000000000000000 + 953047945635779) * 1000000000000000 + 975501075926050) * 1000000000000000 + 971079672459259) * 1000000000000000 + 920591284797471) * 1000000000000000 + 307110291166116) * 1000000000000000 + 452198027979644) * 1000000000000000 + 383546294701743) * 1000000000000000 + 760398612056446) * 1000000000000000 + 889454761794653) * 1000000000000000 + 678135064168893) * 1000000000000000 + 148052962367797) * 1000000000000000 + 736567252263040) * 1000000000000000 + 62176418411185) * 1000000000000000 + 346649793747147) * 1000000000000000 + 624807891805184) * 1000000000000000 + 294534106254772) * 1000000000000000 + 941690738860036) * 1000000000000000 + 14876983681058) * 1000000000000000 + 142784322037706) * 1000000000000000 + 355923576045967) * 1000000000000000 + 991610086971621) * 1000000000000000 + 469041544083893) * 1000000000000000 + 1614950370932) * 1000000000000000 + 845593880969371) * 1000000000000000 + 571459543274117) * 1000000000000000 + 99268068321527) * 1000000000000000 + 754923454498785) * 1000000000000000 + 499538414938327) * 1000000000000000 + 789065707000718) * 1000000000000000 + 713540110476759) * 1000000000000000 + 314072140003619) * 1000000000000000 + 572109947058766) * 1000000000000000 + 989163180286038) * 1000000000000000 + 844318685802379) * 1000000000000000 + 722987649198556) * 1000000000000000 + 520335905256784) * 1000000000000000 + 528850373297318) * 1000000000000000 + 659198654134409) * 1000000000000000 + 249053914923019) * 1000000000000000 + 529256644299481) * 1000000000000000 + 515578744230226) * 1000000000000000 + 808991573988122) * 1000000000000000 + 23351085300770) * 1000000000000000 + 439149611666119) * 1000000000000000 + 925279966453439) * 1000000000000000 + 431185974574613) * 1000000000000000 + 542852026592904) * 1000000000000000 + 616978720448249) * 1000000000000000 + 496343016006896) * 1000000000000000 + 862776664100335) * 1000000000000000 + 847255945831916) * 1000000000000000 + 864266110906880) * 1000000000000000 + 169362127271438) * 1000000000000000 + 754845220693938) * 1000000000000000 + 97958448726058) * 1000000000000000 + 82105581110742) * 1000000000000000 + 542968841882372) * 1000000000000000 + 838520842718544) * 1000000000000000 + 988538869961909) * 1000000000000000 + 422804496909678) * 1000000000000000 + 151306977917909) * 1000000000000000 + 367776851300788) * 1000000000000000 + 372538045189751) * 1000000000000000 + 853795361345832) * 1000000000000000 + 731514313473459) * 1000000000000000 + 790702882491111) * 1000000000000000 + 298661454051857) * 1000000000000000 + 782180223809121) * 1000000000000000 + 840404807998597) * 1000000000000000 + 642093522864526) * 1000000000000000 + 370915789966214) * 1000000000000000 + 819496145753782) * 1000000000000000 + 997396075310448) * 1000000000000000 + 332787965298235) * 1000000000000000 + 60753402084997) * 1000000000000000 + 723398989199682) * 1000000000000000 + 76369310621076) * 1000000000000000 + 500591504836061) * 1000000000000000 + 481674643417708) * 1000000000000000 + 489585150314545) * 1000000000000000 + 860517612987030) * 1000000000000000 + 689047051834043) * 1000000000000000 + 616210383806869) * 1000000000000000 + 927561544619500) * 1000000000000000 + 278068191901883) * 1000000000000000 + 164773501548227) * 1000000000000000 + 284090917856608) * 1000000000000000 + 414707042814622) * 1000000000000000 + 52135501094033) * 1000000000000000 + 891639191161403) * 1000000000000000 + 279358278426914) * 1000000000000000 + 251894808446097) * 1000000000000000 + 631734052309703) * 1000000000000000 + 712590836898386) * 1000000000000000 + 887228514497921) * 1000000000000000 + 504788459103607) * 1000000000000000 + 10286703772809) * 1000000000000000 + 779074211177508) * 1000000000000000 + 993093743630079) * 1000000000000000 + 568331085521519) * 1000000000000000 + 781957061783144) * 1000000000000000 + 642598276191335) * 1000000000000000 + 820402437119865) * 1000000000000000 + 467611296171525) * 1000000000000000 + 467040519946151) * 1000000000000000 + 420898365201368) * 1000000000000000 + 442031775968393) * 1000000000000000 + 508810785257860) * 1000000000000000 + 576299663622366) * 1000000000000000 + 594529745908291) * 1000000000000000 + 595177573508097) * 1000000000000000 + 793844901594567) * 1000000000000000 + 921666017304209) * 1000000000000000 + 254656438387728) * 1000000000000000 + 64198997559061)
  | 12 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((917877 * 1000000000000000 + 498013479568306) * 1000000000000000 + 676885139123390) * 1000000000000000 + 588193620629451) * 1000000000000000 + 609069625555536) * 1000000000000000 + 98458825911075) * 1000000000000000 + 861110971440127) * 1000000000000000 + 740973642994799) * 1000000000000000 + 305196880982729) * 1000000000000000 + 430266452634278) * 1000000000000000 + 848856321362251) * 1000000000000000 + 553126596551453) * 1000000000000000 + 466350013806027) * 1000000000000000 + 132834200132132) * 1000000000000000 + 600856962732247) * 1000000000000000 + 372557837209570) * 1000000000000000 + 667537206874663) * 1000000000000000 + 50725717905633) * 1000000000000000 + 568222290788123) * 1000000000000000 + 836973284642563) * 1000000000000000 + 839774801188719) * 1000000000000000 + 414832405995900) * 1000000000000000 + 909922165266687) * 1000000000000000 + 351754978120158) * 1000000000000000 + 435706355169786) * 1000000000000000 + 527289603714986) * 1000000000000000 + 749545779588103) * 1000000000000000 + 619674105697935) * 1000000000000000 + 851723221604167) * 1000000000000000 + 494016359556730) * 1000000000000000 + 762209585457754) * 1000000000000000 + 957380884545728) * 1000000000000000 + 773037160328675) * 1000000000000000 + 125724653776388) * 1000000000000000 + 512177124432817) * 1000000000000000 + 239521383968456) * 1000000000000000 + 182933835777061) * 1000000000000000 + 136674070429182) * 1000000000000000 + 370101322612189) * 1000000000000000 + 93184056287223) * 1000000000000000 + 410449327686791) * 1000000000000000 + 366808778866159) * 1000000000000000 + 30674808955555) * 1000000000000000 + 213907758759393) * 1000000000000000 + 683982697635031) * 1000000000000000 + 18882935738955) * 1000000000000000 + 198494217097908) * 1000000000000000 + 818220048314301) * 1000000000000000 + 799263089802212) * 1000000000000000 + 942818915472529) * 1000000000000000 + 415798042217378) * 1000000000000000 + 316763303248437) * 1000000000000000 + 204778847826978) * 1000000000000000 + 706489290976145) * 1000000000000000 + 361980404591435) * 1000000000000000 + 262929454242907) * 1000000000000000 + 13885291684032) * 1000000000000000 + 670081519946249) * 1000000000000000 + 750039191678786) * 1000000000000000 + 233184073636850) * 1000000000000000 + 40910928355574) * 1000000000000000 + 262985280929665) * 1000000000000000 + 916300668970726) * 1000000000000000 + 835640349944716) * 1000000000000000 + 688416758494208) * 1000000000000000 + 142734019772974) * 1000000000000000 + 834686428015500) * 1000000000000000 + 871892369250453) * 1000000000000000 + 508348203532578) * 1000000000000000 + 537055331947414) * 1000000000000000 + 664417569424763) * 1000000000000000 + 376225975185118) * 1000000000000000 + 215708816464719) * 1000000000000000 + 491135615082224) * 1000000000000000 + 343977194621575) * 1000000000000000 + 213541637308516) * 1000000000000000 + 786005628809753) * 1000000000000000 + 609257623450483) * 1000000000000000 + 654712475017769) * 1000000000000000 + 677322502919091) * 1000000000000000 + 362222842155235) * 1000000000000000 + 500221694680055) * 1000000000000000 + 107233793744439) * 1000000000000000 + 636032650780721) * 1000000000000000 + 722224123800322) * 1000000000000000 + 529027715654226) * 1000000000000000 + 25847562479232) * 1000000000000000 + 141322192450030) * 1000000000000000 + 720311619736054) * 1000000000000000 + 841708668801516) * 1000000000000000 + 515729568730232) * 1000000000000000 + 364051723249711) * 1000000000000000 + 316995570383751) * 1000000000000000 + 123799360202969) * 1000000000000000 + 138475686354795) * 1000000000000000 + 580492992543628) * 1000000000000000 + 889192498498636) * 1000000000000000 + 570582858995852) * 1000000000000000 + 94920116838197) * 1000000000000000 + 623214477072532) * 1000000000000000 + 284669936478370) * 1000000000000000 + 694526374307947) * 1000000000000000 + 182603047543156) * 1000000000000000 + 649705168606063) * 1000000000000000 + 723268497636619) * 1000000000000000 + 897236314068787) * 1000000000000000 + 728882281287978) * 1000000000000000 + 408699050379590) * 1000000000000000 + 331051210804270) * 1000000000000000 + 922409102471398) * 1000000000000000 + 812887657468934) * 1000000000000000 + 800388564776006) * 1000000000000000 + 122227631542559) * 1000000000000000 + 886915749643310) * 1000000000000000 + 78538866122696) * 1000000000000000 + 434218962955474) * 1000000000000000 + 33190504508899) * 1000000000000000 + 835135451554908) * 1000000000000000 + 85992328764322) * 1000000000000000 + 807189908328922) * 1000000000000000 + 516109289121825) * 1000000000000000 + 960926540271331) * 1000000000000000 + 72987415600209) * 1000000000000000 + 535520638282729) * 1000000000000000 + 821566343118658) * 1000000000000000 + 340678000030361) * 1000000000000000 + 722446533721113) * 1000000000000000 + 414674982256687) * 1000000000000000 + 236037632383467) * 1000000000000000 + 917773137036913) * 1000000000000000 + 232368009168012) * 1000000000000000 + 430464257588642) * 1000000000000000 + 424631864730140) * 1000000000000000 + 870372589180704) * 1000000000000000 + 781113809119119) * 1000000000000000 + 257427328617332) * 1000000000000000 + 401068131324076) * 1000000000000000 + 894100847726302) * 1000000000000000 + 824069010720876) * 1000000000000000 + 472815603373783) * 1000000000000000 + 246059814590117) * 1000000000000000 + 955452138137610) * 1000000000000000 + 105940089555617) * 1000000000000000 + 734727822379734) * 1000000000000000 + 621433511800060) * 1000000000000000 + 975291564241588) * 1000000000000000 + 399722614654425) * 1000000000000000 + 630230879157576) * 1000000000000000 + 173583631358722) * 1000000000000000 + 465030485641463) * 1000000000000000 + 797280552665051) * 1000000000000000 + 59089503852350) * 1000000000000000 + 435395582083373) * 1000000000000000 + 637134070620514) * 1000000000000000 + 405348749533313) * 1000000000000000 + 993443288966942) * 1000000000000000 + 693994112907532) * 1000000000000000 + 506260018250713) * 1000000000000000 + 780556019664169) * 1000000000000000 + 594431734179362) * 1000000000000000 + 830817337270861) * 1000000000000000 + 531692887722210) * 1000000000000000 + 655512949823207) * 1000000000000000 + 829190407945087) * 1000000000000000 + 996325459760451)
  | 13 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((136360 * 1000000000000000 + 160448148723229) * 1000000000000000 + 896202029054608) * 1000000000000000 + 735392745542669) * 1000000000000000 + 833368125300590) * 1000000000000000 + 510493613183552) * 1000000000000000 + 772345365849947) * 1000000000000000 + 407821561630431) * 1000000000000000 + 573163898520194) * 1000000000000000 + 655731121803235) * 1000000000000000 + 967704429668789) * 1000000000000000 + 892141128986695) * 1000000000000000 + 126244289425229) * 1000000000000000 + 795839436887152) * 1000000000000000 + 602134089032281) * 1000000000000000 + 534174304154787) * 1000000000000000 + 234889841013198) * 1000000000000000 + 498872163352234) * 1000000000000000 + 548360338603745) * 1000000000000000 + 476094062591166) * 1000000000000000 + 415396992209006) * 1000000000000000 + 955569014858072) * 1000000000000000 + 795653943169796) * 1000000000000000 + 865428539504671) * 1000000000000000 + 379002357145395) * 1000000000000000 + 6246372736582) * 1000000000000000 + 680223214142525) * 1000000000000000 + 880681997320190) * 1000000000000000 + 111616937049661) * 1000000000000000 + 753078634855531) * 1000000000000000 + 873268160539599) * 1000000000000000 + 997656105126416) * 1000000000000000 + 594235634281966) * 1000000000000000 + 700546483490764) * 1000000000000000 + 766040218948570) * 1000000000000000 + 854012427618972) * 1000000000000000 + 948064012149627) * 1000000000000000 + 810934489733474) * 1000000000000000 + 181578050315279) * 1000000000000000 + 35334961373097) * 1000000000000000 + 780512490916379) * 1000000000000000 + 75207219628300) * 1000000000000000 + 389201575374819) * 1000000000000000 + 655016011221348) * 1000000000000000 + 349274316807445) * 1000000000000000 + 605234252535748) * 1000000000000000 + 150733965274481) * 1000000000000000 + 704435485014274) * 1000000000000000 + 228506208648074) * 1000000000000000 + 514862774512165) * 1000000000000000 + 117640891695532) * 1000000000000000 + 863767259738576) * 1000000000000000 + 759138741145086) * 1000000000000000 + 813647145968800) * 1000000000000000 + 542056374131692) * 1000000000000000 + 597284325465967) * 1000000000000000 + 233789961342204) * 1000000000000000 + 846456994491979) * 1000000000000000 + 476076883750556) * 1000000000000000 + 211660411983595) * 1000000000000000 + 602707229867827) * 1000000000000000 + 324483714158803) * 1000000000000000 + 477890713041200) * 1000000000000000 + 959570731503577) * 1000000000000000 + 832957172958797) * 1000000000000000 + 351116702924639) * 1000000000000000 + 784685210487684) * 1000000000000000 + 768564793375496) * 1000000000000000 + 310840211179577) * 1000000000000000 + 873817492897118) * 1000000000000000 + 799782456434930) * 1000000000000000 + 335248218236488) * 1000000000000000 + 181142372456108) * 1000000000000000 + 766359060507048) * 1000000000000000 + 717711841638488) * 1000000000000000 + 500850020930425) * 1000000000000000 + 165614255586797) * 1000000000000000 + 158790392755785) * 1000000000000000 + 424402673261215) * 1000000000000000 + 675328854174134) * 1000000000000000 + 964220625524888) * 1000000000000000 + 12848945208673) * 1000000000000000 + 202512902349156) * 1000000000000000 + 59520714463133) * 1000000000000000 + 479660422238451) * 1000000000000000 + 663428296990163) * 1000000000000000 + 649965077829491) * 1000000000000000 + 363759992625189) * 1000000000000000 + 634692271611896) * 1000000000000000 + 292135937433534) * 1000000000000000 + 373838770579316) * 1000000000000000 + 400720422923009) * 1000000000000000 + 706117071942234) * 1000000000000000 + 287202217873843) * 1000000000000000 + 228041287332738) * 1000000000000000 + 470528376424697) * 1000000000000000 + 432015996370767) * 1000000000000000 + 137545539474943) * 1000000000000000 + 18221688353722) * 1000000000000000 + 145699255832041) * 1000000000000000 + 287496818376569) * 1000000000000000 + 62360917996734) * 1000000000000000 + 553324895749058) * 1000000000000000 + 271787702517998) * 1000000000000000 + 899231270655557) * 1000000000000000 + 501492376492837) * 1000000000000000 + 888774056309110) * 1000000000000000 + 595022347717673) * 1000000000000000 + 328725292808474) * 1000000000000000 + 435300888345462) * 1000000000000000 + 223217631095511) * 1000000000000000 + 629795292656671) * 1000000000000000 + 560745313991635) * 1000000000000000 + 939763926336334) * 1000000000000000 + 416612582673834) * 1000000000000000 + 13414958261991) * 1000000000000000 + 836266190871500) * 1000000000000000 + 183904513919242) * 1000000000000000 + 28702581305248) * 1000000000000000 + 567471779328580) * 1000000000000000 + 88757756581322) * 1000000000000000 + 119422887131935) * 1000000000000000 + 939008827496818) * 1000000000000000 + 916059635799487) * 1000000000000000 + 974439141632154) * 1000000000000000 + 37142411296847) * 1000000000000000 + 908422204491106) * 1000000000000000 + 64881559056483) * 1000000000000000 + 824915600143158) * 1000000000000000 + 940371931101206) * 1000000000000000 + 5457900799216) * 1000000000000000 + 797402926085193) * 1000000000000000 + 329759566369821) * 1000000000000000 + 65005528274670) * 1000000000000000 + 319464647200206) * 1000000000000000 + 478796992185487) * 1000000000000000 + 569825749760235) * 1000000000000000 + 668315500683618) * 1000000000000000 + 555669307758819) * 1000000000000000 + 597801273621653) * 1000000000000000 + 24564794492974) * 1000000000000000 + 201885915435900) * 1000000000000000 + 284173641574720) * 1000000000000000 + 112649724129060) * 1000000000000000 + 223319065913388) * 1000000000000000 + 160332064682251) * 1000000000000000 + 976154313358807) * 1000000000000000 + 256910716066843) * 1000000000000000 + 688465462655979) * 1000000000000000 + 712893583062253) * 1000000000000000 + 41889407069709) * 1000000000000000 + 563724045345830) * 1000000000000000 + 356007469750) * 1000000000000000 + 135792793921187) * 1000000000000000 + 756657194442047) * 1000000000000000 + 894064832891113) * 1000000000000000 + 547275368675100) * 1000000000000000 + 786988501386724) * 1000000000000000 + 392586892300572) * 1000000000000000 + 551165253592026) * 1000000000000000 + 779612073133910) * 1000000000000000 + 531433486037063) * 1000000000000000 + 489298339858798) * 1000000000000000 + 178004874563670) * 1000000000000000 + 82404271260371)
  | 14 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((132118 * 1000000000000000 + 734598969050153) * 1000000000000000 + 269729636511172) * 1000000000000000 + 806262431894011) * 1000000000000000 + 490420600621534) * 1000000000000000 + 845167468333546) * 1000000000000000 + 508248184204577) * 1000000000000000 + 794479601463778) * 1000000000000000 + 268940669266386) * 1000000000000000 + 819967423656126) * 1000000000000000 + 708078913834148) * 1000000000000000 + 440044315326039) * 1000000000000000 + 921166542454678) * 1000000000000000 + 278108455949108) * 1000000000000000 + 929062682952473) * 1000000000000000 + 907950148335674) * 1000000000000000 + 378582945109478) * 1000000000000000 + 101670445717184) * 1000000000000000 + 787314942239521) * 1000000000000000 + 267515480434612) * 1000000000000000 + 182507396070110) * 1000000000000000 + 889164790843805) * 1000000000000000 + 98680608922138) * 1000000000000000 + 312833619579590) * 1000000000000000 + 989524846924890) * 1000000000000000 + 755204930279209) * 1000000000000000 + 634169404836112) * 1000000000000000 + 188880705410152) * 1000000000000000 + 783178071666633) * 1000000000000000 + 278277391380191) * 1000000000000000 + 154043052333228) * 1000000000000000 + 108279117262637) * 1000000000000000 + 472223315361329) * 1000000000000000 + 66089829201979) * 1000000000000000 + 384812356390770) * 1000000000000000 + 572817848969367) * 1000000000000000 + 984115718198027) * 1000000000000000 + 162838845048787) * 1000000000000000 + 557202938681228) * 1000000000000000 + 950875217970112) * 1000000000000000 + 386041735304508) * 1000000000000000 + 367273888210131) * 1000000000000000 + 413529236582355) * 1000000000000000 + 438017822124305) * 1000000000000000 + 682109542188844) * 1000000000000000 + 303058737838287) * 1000000000000000 + 292322005325468) * 1000000000000000 + 176644156175154) * 1000000000000000 + 634298035206108) * 1000000000000000 + 994365721944125) * 1000000000000000 + 988937517722046) * 1000000000000000 + 829497162787371) * 1000000000000000 + 181827509757074) * 1000000000000000 + 229325549828913) * 1000000000000000 + 635954373063094) * 1000000000000000 + 665938877359521) * 1000000000000000 + 417783704807572) * 1000000000000000 + 302356766046491) * 1000000000000000 + 246931862918585) * 1000000000000000 + 418606142787665) * 1000000000000000 + 429016311930102) * 1000000000000000 + 679074807671995) * 1000000000000000 + 978054314350263) * 1000000000000000 + 602661598866218) * 1000000000000000 + 340558272497940) * 1000000000000000 + 186915014255514) * 1000000000000000 + 136296306447370) * 1000000000000000 + 445810778888942) * 1000000000000000 + 706796683669420) * 1000000000000000 + 38809094817840) * 1000000000000000 + 38200926694745) * 1000000000000000 + 777155110604911) * 1000000000000000 + 757654126981147) * 1000000000000000 + 701711788643712) * 1000000000000000 + 240948947139320) * 1000000000000000 + 258382793447339) * 1000000000000000 + 404852147643889) * 1000000000000000 + 628062014056103) * 1000000000000000 + 91508002899411) * 1000000000000000 + 875704050539702) * 1000000000000000 + 866478542709811) * 1000000000000000 + 361121111593363) * 1000000000000000 + 625410055584504) * 1000000000000000 + 950893274432263) * 1000000000000000 + 985596720161870) * 1000000000000000 + 316803235540939) * 1000000000000000 + 23977582249388) * 1000000000000000 + 176757534326732) * 1000000000000000 + 99015860582412) * 1000000000000000 + 473594733489255) * 1000000000000000 + 526468742449468) * 1000000000000000 + 388642135700839) * 1000000000000000 + 767482536698049) * 1000000000000000 + 756862578418534) * 1000000000000000 + 200247516261390) * 1000000000000000 + 47767576059761) * 1000000000000000 + 955294769916420) * 1000000000000000 + 664162412699482) * 1000000000000000 + 236688876439140) * 1000000000000000 + 813510354995549) * 1000000000000000 + 562585320372188) * 1000000000000000 + 548193006770474) * 1000000000000000 + 355414794340423) * 1000000000000000 + 833707915800960) * 1000000000000000 + 122022248807585) * 1000000000000000 + 79866319693663) * 1000000000000000 + 525281233245210) * 1000000000000000 + 731685353543599) * 1000000000000000 + 704519938943933) * 1000000000000000 + 55867143594834) * 1000000000000000 + 654083604735929) * 1000000000000000 + 960098776274752) * 1000000000000000 + 142924708501674) * 1000000000000000 + 177155314185944) * 1000000000000000 + 710640527270036) * 1000000000000000 + 503205290015398) * 1000000000000000 + 404952713747034) * 1000000000000000 + 566526145175223) * 1000000000000000 + 69644826915840) * 1000000000000000 + 763686688216746) * 1000000000000000 + 24815878550427) * 1000000000000000 + 49957842560055) * 1000000000000000 + 188117868979251) * 1000000000000000 + 287520947072957) * 1000000000000000 + 686762092390213) * 1000000000000000 + 515470091034485) * 1000000000000000 + 181011090015192) * 1000000000000000 + 721207259880159) * 1000000000000000 + 643534230326272) * 1000000000000000 + 704327666351937) * 1000000000000000 + 953834669599009) * 1000000000000000 + 781750074055788) * 1000000000000000 + 441879038085522) * 1000000000000000 + 691019514622313) * 1000000000000000 + 993984899019508) * 1000000000000000 + 700538370755312) * 1000000000000000 + 42428810004438) * 1000000000000000 + 71417007375909) * 1000000000000000 + 822069445488213) * 1000000000000000 + 268978344448832) * 1000000000000000 + 186748761388234) * 1000000000000000 + 122738917915730) * 1000000000000000 + 577242355886655) * 1000000000000000 + 44342305962106) * 1000000000000000 + 624068442486875) * 1000000000000000 + 16691736989966) * 1000000000000000 + 435547000672342) * 1000000000000000 + 545509693688837) * 1000000000000000 + 867964157434763) * 1000000000000000 + 24638508615055) * 1000000000000000 + 8271464167374) * 1000000000000000 + 965112032244987) * 1000000000000000 + 594509174431513) * 1000000000000000 + 424362183913590) * 1000000000000000 + 772588415348634) * 1000000000000000 + 269773931509476) * 1000000000000000 + 836844720509854) * 1000000000000000 + 906273921835803) * 1000000000000000 + 45412808987761) * 1000000000000000 + 761167862617020) * 1000000000000000 + 38801425116167) * 1000000000000000 + 311729887447592) * 1000000000000000 + 194973839966043) * 1000000000000000 + 22324713632204) * 1000000000000000 + 999962663060224)
  | 15 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((221957 * 1000000000000000 + 659958869726745) * 1000000000000000 + 284512783182615) * 1000000000000000 + 402916412110279) * 1000000000000000 + 283892573781795) * 1000000000000000 + 960271275831778) * 1000000000000000 + 601181209144840) * 1000000000000000 + 345291309639710) * 1000000000000000 + 219416579985071) * 1000000000000000 + 929196660816285) * 1000000000000000 + 163584624031579) * 1000000000000000 + 849382439926284) * 1000000000000000 + 276910697822401) * 1000000000000000 + 146747036088975) * 1000000000000000 + 507735505590885) * 1000000000000000 + 906627414296442) * 1000000000000000 + 953548348896651) * 1000000000000000 + 621173269429154) * 1000000000000000 + 642189463632292) * 1000000000000000 + 108101047813719) * 1000000000000000 + 970564561185243) * 1000000000000000 + 699230660894394) * 1000000000000000 + 413651503573996) * 1000000000000000 + 171784555607526) * 1000000000000000 + 60455744423940) * 1000000000000000 + 669740232181520) * 1000000000000000 + 993362112897799) * 1000000000000000 + 918689616343495) * 1000000000000000 + 389681549541654) * 1000000000000000 + 787321471583590) * 1000000000000000 + 223727083010880) * 1000000000000000 + 921314922852519) * 1000000000000000 + 377151996523151) * 1000000000000000 + 30884141727174) * 1000000000000000 + 802465016629576) * 1000000000000000 + 255800949720218) * 1000000000000000 + 231238873801170) * 1000000000000000 + 154137377930782) * 1000000000000000 + 146510157426219) * 1000000000000000 + 478942426737325) * 1000000000000000 + 581491506477892) * 1000000000000000 + 785319830158415) * 1000000000000000 + 127205965050835) * 1000000000000000 + 396344429169322) * 1000000000000000 + 448054675170304) * 1000000000000000 + 555595978133062) * 1000000000000000 + 390008421154722) * 1000000000000000 + 493499128256231) * 1000000000000000 + 469937880908515) * 1000000000000000 + 68164563653075) * 1000000000000000 + 439148445988344) * 1000000000000000 + 768273272084814) * 1000000000000000 + 28298364901295) * 1000000000000000 + 63630057575703) * 1000000000000000 + 996583317310326) * 1000000000000000 + 697292633754694) * 1000000000000000 + 465385418008622) * 1000000000000000 + 229555269271531) * 1000000000000000 + 823161113802986) * 1000000000000000 + 482720511367861) * 1000000000000000 + 269034399804700) * 1000000000000000 + 45354229624483) * 1000000000000000 + 196610840836986) * 1000000000000000 + 668243696139009) * 1000000000000000 + 486603692026788) * 1000000000000000 + 33019892216949) * 1000000000000000 + 593628652066598) * 1000000000000000 + 530731594533800) * 1000000000000000 + 268106989440917) * 1000000000000000 + 462543495192030) * 1000000000000000 + 140928375113562) * 1000000000000000 + 209132396663662) * 1000000000000000 + 941516384898236) * 1000000000000000 + 559352557582223) * 1000000000000000 + 388782670660080) * 1000000000000000 + 473635121683605) * 1000000000000000 + 250223803853256) * 1000000000000000 + 948979272629463) * 1000000000000000 + 437278585062026) * 1000000000000000 + 633053983840821) * 1000000000000000 + 626482714175250) * 1000000000000000 + 959992379870137) * 1000000000000000 + 80441571979268) * 1000000000000000 + 313948391584733) * 1000000000000000 + 443360596730577) * 1000000000000000 + 373660413793460) * 1000000000000000 + 413567837395049) * 1000000000000000 + 161029324248391) * 1000000000000000 + 517832357751124) * 1000000000000000 + 275031812717611) * 1000000000000000 + 252023112953921) * 1000000000000000 + 940613067056358) * 1000000000000000 + 448069591068033) * 1000000000000000 + 714479375450911) * 1000000000000000 + 132521242104884) * 1000000000000000 + 259752575332266) * 1000000000000000 + 687144402065706) * 1000000000000000 + 422735629041901) * 1000000000000000 + 931788831162729) * 1000000000000000 + 999003353329375) * 1000000000000000 + 494065833124233) * 1000000000000000 + 480485342214207) * 1000000000000000 + 20766285994335) * 1000000000000000 + 535737977294607) * 1000000000000000 + 103293654779227) * 1000000000000000 + 854373510490949) * 1000000000000000 + 574497543843222) * 1000000000000000 + 108514575606991) * 1000000000000000 + 372126237632880) * 1000000000000000 + 529535899002907) * 1000000000000000 + 958961060588421) * 1000000000000000 + 732617645081163) * 1000000000000000 + 627963863726588) * 1000000000000000 + 846650152387545) * 1000000000000000 + 31005137502705) * 1000000000000000 + 922498377825921) * 1000000000000000 + 24459625064351) * 1000000000000000 + 419031411243790) * 1000000000000000 + 518578585899304) * 1000000000000000 + 548544294717232) * 1000000000000000 + 882337220427612) * 1000000000000000 + 873769361312758) * 1000000000000000 + 923356308612189) * 1000000000000000 + 158578103382707) * 1000000000000000 + 532001011879984) * 1000000000000000 + 142062387511079) * 1000000000000000 + 616910439746936) * 1000000000000000 + 915040102011206) * 1000000000000000 + 300921766323226) * 1000000000000000 + 117212341319666) * 1000000000000000 + 616443986049878) * 1000000000000000 + 485059939513950) * 1000000000000000 + 65959432231267) * 1000000000000000 + 497683472911186) * 1000000000000000 + 186609816717195) * 1000000000000000 + 958174899032143) * 1000000000000000 + 996530397824989) * 1000000000000000 + 803347554752833) * 1000000000000000 + 210046364886095) * 1000000000000000 + 171673219146625) * 1000000000000000 + 969625438265844) * 1000000000000000 + 661154883233896) * 1000000000000000 + 504900681242482) * 1000000000000000 + 689410028004715) * 1000000000000000 + 231254383875369) * 1000000000000000 + 548536409379810) * 1000000000000000 + 446208823958620) * 1000000000000000 + 944226452885568) * 1000000000000000 + 869641698934838) * 1000000000000000 + 267720596102171) * 1000000000000000 + 625077056018671) * 1000000000000000 + 84314146127699) * 1000000000000000 + 129850644298846) * 1000000000000000 + 101702410539693) * 1000000000000000 + 991038390694397) * 1000000000000000 + 453254145393421) * 1000000000000000 + 351720105235160) * 1000000000000000 + 661686157807986) * 1000000000000000 + 868937702292116) * 1000000000000000 + 641909925270721) * 1000000000000000 + 957368373875573) * 1000000000000000 + 278294036653290) * 1000000000000000 + 65794245959649) * 1000000000000000 + 63155234145355) * 1000000000000000 + 839269114452460)
  | 16 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1014932130410 * 1000000000000000 + 328613051001700) * 1000000000000000 + 415195982004276) * 1000000000000000 + 999060998019876) * 1000000000000000 + 198590090218086) * 1000000000000000 + 787206397392867) * 1000000000000000 + 343537221779626) * 1000000000000000 + 775324044787845) * 1000000000000000 + 594577809014477) * 1000000000000000 + 471038122982822) * 1000000000000000 + 794724907184029) * 1000000000000000 + 817935253160954) * 1000000000000000 + 437468877635118) * 1000000000000000 + 228547516479065) * 1000000000000000 + 640814487359499) * 1000000000000000 + 780755763343405) * 1000000000000000 + 812364671350257) * 1000000000000000 + 833039228069795) * 1000000000000000 + 444437112803523) * 1000000000000000 + 375296340806971) * 1000000000000000 + 161610377436574) * 1000000000000000 + 102223722752456) * 1000000000000000 + 496225848608418) * 1000000000000000 + 764310658388204) * 1000000000000000 + 112550294782296) * 1000000000000000 + 975484871899621) * 1000000000000000 + 838567224216959) * 1000000000000000 + 61066194381862) * 1000000000000000 + 265828361066502) * 1000000000000000 + 667782455588532) * 1000000000000000 + 944672406421855) * 1000000000000000 + 833771386505754) * 1000000000000000 + 321412704447561) * 1000000000000000 + 169200471262532) * 1000000000000000 + 818251488547960) * 1000000000000000 + 647845831078957) * 1000000000000000 + 559266220513892) * 1000000000000000 + 416030935663311) * 1000000000000000 + 5943607178388) * 1000000000000000 + 392283147086508) * 1000000000000000 + 950127162086223) * 1000000000000000 + 826185148723293) * 1000000000000000 + 471452975835612) * 1000000000000000 + 288136017983975) * 1000000000000000 + 360972724565369) * 1000000000000000 + 241719333637554) * 1000000000000000 + 529684475873994) * 1000000000000000 + 257481577150060) * 1000000000000000 + 11048262235253) * 1000000000000000 + 643857262165525) * 1000000000000000 + 357663507003720) * 1000000000000000 + 975373764591250) * 1000000000000000 + 611662286470018) * 1000000000000000 + 315890863476404) * 1000000000000000 + 997430507551966) * 1000000000000000 + 774809468997202) * 1000000000000000 + 649375291042093) * 1000000000000000 + 895201533811373) * 1000000000000000 + 328277218969291) * 1000000000000000 + 265603529363221) * 1000000000000000 + 562605654741755) * 1000000000000000 + 83381390682138) * 1000000000000000 + 558075263789530) * 1000000000000000 + 968117130438667) * 1000000000000000 + 791696249417926) * 1000000000000000 + 840776855862727) * 1000000000000000 + 13585049673298) * 1000000000000000 + 736561947397233) * 1000000000000000 + 852591280544752) * 1000000000000000 + 390295749200651) * 1000000000000000 + 583807547396341) * 1000000000000000 + 312618799422265) * 1000000000000000 + 880286430278060) * 1000000000000000 + 277773778304520) * 1000000000000000 + 193398868504080) * 1000000000000000 + 186828132474567) * 1000000000000000 + 557196610239487) * 1000000000000000 + 79222108708001) * 1000000000000000 + 803125859004757) * 1000000000000000 + 185542311490078) * 1000000000000000 + 573966724656945) * 1000000000000000 + 392673824023982) * 1000000000000000 + 529971430279292) * 1000000000000000 + 309263884353176) * 1000000000000000 + 773501620502065) * 1000000000000000 + 800624400403936) * 1000000000000000 + 287447586515657) * 1000000000000000 + 401412102383685) * 1000000000000000 + 784198828821529) * 1000000000000000 + 341579276502730) * 1000000000000000 + 457588140593259) * 1000000000000000 + 870587562081224) * 1000000000000000 + 272547520655008) * 1000000000000000 + 502917703842871) * 1000000000000000 + 334688007582395) * 1000000000000000 + 449977441567251) * 1000000000000000 + 675300981745358) * 1000000000000000 + 911223777734249) * 1000000000000000 + 65069858214234) * 1000000000000000 + 793223689917660) * 1000000000000000 + 188388362361609) * 1000000000000000 + 848128536854303) * 1000000000000000 + 61701368019898) * 1000000000000000 + 266518865919595) * 1000000000000000 + 534080002980877) * 1000000000000000 + 6688046536481) * 1000000000000000 + 798301074278022) * 1000000000000000 + 278682042731483) * 1000000000000000 + 598370054929035) * 1000000000000000 + 565576247564067) * 1000000000000000 + 950530054062891) * 1000000000000000 + 753751377287051) * 1000000000000000 + 916170631938039) * 1000000000000000 + 422593842634472) * 1000000000000000 + 594177303643233) * 1000000000000000 + 19766959331823) * 1000000000000000 + 431232991769469) * 1000000000000000 + 34357123143867) * 1000000000000000 + 692079986348983) * 1000000000000000 + 424543114299014) * 1000000000000000 + 663749470941814) * 1000000000000000 + 348358589224651) * 1000000000000000 + 220739708870823) * 1000000000000000 + 931391595526402) * 1000000000000000 + 809311877379739) * 1000000000000000 + 614481649756304) * 1000000000000000 + 57864027497351) * 1000000000000000 + 679882442721119) * 1000000000000000 + 416572864505228) * 1000000000000000 + 392300560399615) * 1000000000000000 + 799926852694213) * 1000000000000000 + 415688355667069) * 1000000000000000 + 553020016087440) * 1000000000000000 + 118966667772053) * 1000000000000000 + 184761847672814) * 1000000000000000 + 668794820004099) * 1000000000000000 + 884915621777797) * 1000000000000000 + 528011594990037) * 1000000000000000 + 179857041059374) * 1000000000000000 + 82578472240192) * 1000000000000000 + 959848298024033) * 1000000000000000 + 397074250766914) * 1000000000000000 + 798308663877306) * 1000000000000000 + 663804758360866) * 1000000000000000 + 93576964842096) * 1000000000000000 + 136767999475532) * 1000000000000000 + 665835775697245) * 1000000000000000 + 107960632803563) * 1000000000000000 + 337941982787792) * 1000000000000000 + 856621509098951) * 1000000000000000 + 305089696772168) * 1000000000000000 + 501615747155333) * 1000000000000000 + 414689017455280) * 1000000000000000 + 946453882504817) * 1000000000000000 + 436077054243125) * 1000000000000000 + 270638208626172) * 1000000000000000 + 927267783563034) * 1000000000000000 + 4165757361765) * 1000000000000000 + 808888388418150) * 1000000000000000 + 794256130921634) * 1000000000000000 + 298626498457699) * 1000000000000000 + 442376145235015) * 1000000000000000 + 943921132624248) * 1000000000000000 + 47566977245184)
  | 17 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((340858 * 1000000000000000 + 792381067477957) * 1000000000000000 + 438388751609667) * 1000000000000000 + 214716741560583) * 1000000000000000 + 377267535721512) * 1000000000000000 + 710488810215107) * 1000000000000000 + 852868477335443) * 1000000000000000 + 451100729953936) * 1000000000000000 + 507026541899898) * 1000000000000000 + 663723981733550) * 1000000000000000 + 950359610166116) * 1000000000000000 + 164327260837627) * 1000000000000000 + 877687070409520) * 1000000000000000 + 527518128215111) * 1000000000000000 + 144824594590981) * 1000000000000000 + 951153914158112) * 1000000000000000 + 470927883985870) * 1000000000000000 + 34070493114885) * 1000000000000000 + 544145808895979) * 1000000000000000 + 839648115697992) * 1000000000000000 + 958704071672304) * 1000000000000000 + 669533743319980) * 1000000000000000 + 783956598506183) * 1000000000000000 + 390516349538662) * 1000000000000000 + 774070394385422) * 1000000000000000 + 81672007478295) * 1000000000000000 + 145144170520088) * 1000000000000000 + 286730011779501) * 1000000000000000 + 956055032501825) * 1000000000000000 + 95152422315312) * 1000000000000000 + 896856519008267) * 1000000000000000 + 220447424576807) * 1000000000000000 + 957402011367760) * 1000000000000000 + 132286130396682) * 1000000000000000 + 35299713261894) * 1000000000000000 + 42821939124959) * 1000000000000000 + 140801827208137) * 1000000000000000 + 562552297336549) * 1000000000000000 + 38020115285949) * 1000000000000000 + 714696693368126) * 1000000000000000 + 798702742798096) * 1000000000000000 + 330721614542402) * 1000000000000000 + 271981225379655) * 1000000000000000 + 579301457246215) * 1000000000000000 + 617770530373882) * 1000000000000000 + 206732747691589) * 1000000000000000 + 929251212165474) * 1000000000000000 + 670054809443541) * 1000000000000000 + 104872679064450) * 1000000000000000 + 138373048912746) * 1000000000000000 + 358917198407768) * 1000000000000000 + 86155556085436) * 1000000000000000 + 956505175842391) * 1000000000000000 + 447376267957340) * 1000000000000000 + 155523343350337) * 1000000000000000 + 496925061794655) * 1000000000000000 + 465826083627047) * 1000000000000000 + 562076336205076) * 1000000000000000 + 556641398247496) * 1000000000000000 + 837583521998735) * 1000000000000000 + 876398438154146) * 1000000000000000 + 856981887875202) * 1000000000000000 + 322009598296213) * 1000000000000000 + 933653734136837) * 1000000000000000 + 764061040317776) * 1000000000000000 + 758683336922419) * 1000000000000000 + 779337180651525) * 1000000000000000 + 954585488736940) * 1000000000000000 + 610766625394131) * 1000000000000000 + 748924751800951) * 1000000000000000 + 129334000773111) * 1000000000000000 + 222391525670325) * 1000000000000000 + 781580576176473) * 1000000000000000 + 995798786201740) * 1000000000000000 + 572868746792439) * 1000000000000000 + 100331970910269) * 1000000000000000 + 785133029403765) * 1000000000000000 + 489294787704224) * 1000000000000000 + 789828951103597) * 1000000000000000 + 920890894347711) * 1000000000000000 + 832982651829729) * 1000000000000000 + 549211864533776) * 1000000000000000 + 220278042542443) * 1000000000000000 + 581603010595425) * 1000000000000000 + 522936937593396) * 1000000000000000 + 777145454064964) * 1000000000000000 + 122916333607516) * 1000000000000000 + 758417638815594) * 1000000000000000 + 449203062419114) * 1000000000000000 + 307634796950018) * 1000000000000000 + 476840192217157) * 1000000000000000 + 406951847111415) * 1000000000000000 + 810365494741032) * 1000000000000000 + 700622028140444) * 1000000000000000 + 848766003449359) * 1000000000000000 + 905635957620466) * 1000000000000000 + 847364804868781) * 1000000000000000 + 439936507311553) * 1000000000000000 + 413334120843901) * 1000000000000000 + 225032727959613) * 1000000000000000 + 705060788945509) * 1000000000000000 + 229828563940129) * 1000000000000000 + 132945842176398) * 1000000000000000 + 910259136806641) * 1000000000000000 + 939801874471171) * 1000000000000000 + 39104031678375) * 1000000000000000 + 28205352390464) * 1000000000000000 + 992603044454887) * 1000000000000000 + 956276787345680) * 1000000000000000 + 227573987021750) * 1000000000000000 + 474351761141127) * 1000000000000000 + 59450990095391) * 1000000000000000 + 832533916520701) * 1000000000000000 + 698070609480069) * 1000000000000000 + 39589284944476) * 1000000000000000 + 799488405515290) * 1000000000000000 + 780426180415073) * 1000000000000000 + 468613355404942) * 1000000000000000 + 719600712120188) * 1000000000000000 + 238524606928666) * 1000000000000000 + 794853395875173) * 1000000000000000 + 232468683634561) * 1000000000000000 + 226881303240318) * 1000000000000000 + 612940642954086) * 1000000000000000 + 929258588712637) * 1000000000000000 + 869435153737344) * 1000000000000000 + 765128353479995) * 1000000000000000 + 432311154917231) * 1000000000000000 + 574870349767683) * 1000000000000000 + 663364694640050) * 1000000000000000 + 330496339480232) * 1000000000000000 + 595649910829082) * 1000000000000000 + 496276745109220) * 1000000000000000 + 758266265366559) * 1000000000000000 + 540188844589673) * 1000000000000000 + 964267773983329) * 1000000000000000 + 118183036287929) * 1000000000000000 + 925884018431091) * 1000000000000000 + 486600060824475) * 1000000000000000 + 576775413683994) * 1000000000000000 + 612020363804024) * 1000000000000000 + 836342697546779) * 1000000000000000 + 67261414555152) * 1000000000000000 + 378589612516400) * 1000000000000000 + 996730669317652) * 1000000000000000 + 434912477028771) * 1000000000000000 + 727568638520425) * 1000000000000000 + 576333158515172) * 1000000000000000 + 471495258990789) * 1000000000000000 + 134632754899419) * 1000000000000000 + 501603248367298) * 1000000000000000 + 473984354203431) * 1000000000000000 + 341840812967372) * 1000000000000000 + 752038093061471) * 1000000000000000 + 775942430073919) * 1000000000000000 + 78310193926126) * 1000000000000000 + 997373949579158) * 1000000000000000 + 297056720956949) * 1000000000000000 + 660635097677230) * 1000000000000000 + 977944220383200) * 1000000000000000 + 758787851529306) * 1000000000000000 + 685605355362012) * 1000000000000000 + 201974496506653) * 1000000000000000 + 585456060012428) * 1000000000000000 + 857869487876096)
  | 18 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((988490 * 1000000000000000 + 926363359787624) * 1000000000000000 + 633590418216729) * 1000000000000000 + 67100034605102) * 1000000000000000 + 403613521918522) * 1000000000000000 + 212008786039159) * 1000000000000000 + 870679247262262) * 1000000000000000 + 958429279334890) * 1000000000000000 + 782441548097046) * 1000000000000000 + 45062571393547) * 1000000000000000 + 402452718886531) * 1000000000000000 + 359034802027333) * 1000000000000000 + 932724154776822) * 1000000000000000 + 512624088301335) * 1000000000000000 + 681293736752122) * 1000000000000000 + 50742984431384) * 1000000000000000 + 582423290908369) * 1000000000000000 + 881213826703638) * 1000000000000000 + 351494849769579) * 1000000000000000 + 302469419990168) * 1000000000000000 + 802824737206238) * 1000000000000000 + 212124698968408) * 1000000000000000 + 649341802554914) * 1000000000000000 + 223357774158648) * 1000000000000000 + 342171310898984) * 1000000000000000 + 832574805082328) * 1000000000000000 + 906625703191828) * 1000000000000000 + 368494463451665) * 1000000000000000 + 587387176061774) * 1000000000000000 + 771609660237314) * 1000000000000000 + 344220418354255) * 1000000000000000 + 43154792340913) * 1000000000000000 + 577699232203521) * 1000000000000000 + 380375164041017) * 1000000000000000 + 898286881571822) * 1000000000000000 + 818435714570601) * 1000000000000000 + 734542557089834) * 1000000000000000 + 334958406995096) * 1000000000000000 + 954751738626999) * 1000000000000000 + 158984892866217) * 1000000000000000 + 615721073169341) * 1000000000000000 + 921714815189776) * 1000000000000000 + 579026419281466) * 1000000000000000 + 750500035397969) * 1000000000000000 + 537824151801514) * 1000000000000000 + 267181212685133) * 1000000000000000 + 918224432365110) * 1000000000000000 + 835658019010616) * 1000000000000000 + 867987826831061) * 1000000000000000 + 444238457320124) * 1000000000000000 + 565249813083617) * 1000000000000000 + 650595364640056) * 1000000000000000 + 542213979871775) * 1000000000000000 + 374250907979189) * 1000000000000000 + 976703861770929) * 1000000000000000 + 983723789752416) * 1000000000000000 + 841887432873545) * 1000000000000000 + 995664345639845) * 1000000000000000 + 889485780507164) * 1000000000000000 + 170482666487789) * 1000000000000000 + 308587959809675) * 1000000000000000 + 738965083545795) * 1000000000000000 + 724122400018555) * 1000000000000000 + 849603162609192) * 1000000000000000 + 55139222438152) * 1000000000000000 + 431273868241933) * 1000000000000000 + 769142844822095) * 1000000000000000 + 174352919089808) * 1000000000000000 + 375183019581416) * 1000000000000000 + 490105495714023) * 1000000000000000 + 409633067896580) * 1000000000000000 + 580364042845795) * 1000000000000000 + 26331416639010) * 1000000000000000 + 456729407142985) * 1000000000000000 + 897991130597777) * 1000000000000000 + 102117121903033) * 1000000000000000 + 867485751177865) * 1000000000000000 + 608789883680226) * 1000000000000000 + 273633131430981) * 1000000000000000 + 230027077852220) * 1000000000000000 + 388138299222686) * 1000000000000000 + 344437561271016) * 1000000000000000 + 831922465740957) * 1000000000000000 + 541642340656597) * 1000000000000000 + 616413858914379) * 1000000000000000 + 155625965792688) * 1000000000000000 + 451207754687633) * 1000000000000000 + 669737326618984) * 1000000000000000 + 16968021483372) * 1000000000000000 + 388113253535819) * 1000000000000000 + 619915725961992) * 1000000000000000 + 871087728761193) * 1000000000000000 + 202792562122732) * 1000000000000000 + 804989600130640) * 1000000000000000 + 501658091402687) * 1000000000000000 + 788252689431663) * 1000000000000000 + 893402681799522) * 1000000000000000 + 121832303444582) * 1000000000000000 + 529756334994039) * 1000000000000000 + 12722863312254) * 1000000000000000 + 917822864978412) * 1000000000000000 + 931006220572945) * 1000000000000000 + 707006752969818) * 1000000000000000 + 170775905168884) * 1000000000000000 + 117903233682707) * 1000000000000000 + 937915410798647) * 1000000000000000 + 81363747676905) * 1000000000000000 + 348228790214404) * 1000000000000000 + 683864657265232) * 1000000000000000 + 120968387839588) * 1000000000000000 + 358459110519443) * 1000000000000000 + 282075908563737) * 1000000000000000 + 234105802747022) * 1000000000000000 + 942624344544697) * 1000000000000000 + 295541325391362) * 1000000000000000 + 326867027089216) * 1000000000000000 + 380964815029018) * 1000000000000000 + 598165727733372) * 1000000000000000 + 669649941187489) * 1000000000000000 + 96546644791807) * 1000000000000000 + 423523976371803) * 1000000000000000 + 465817131562311) * 1000000000000000 + 918454634020717) * 1000000000000000 + 73143384332998) * 1000000000000000 + 238976160394550) * 1000000000000000 + 937858739513494) * 1000000000000000 + 88751504346729) * 1000000000000000 + 866158685340366) * 1000000000000000 + 303228020526086) * 1000000000000000 + 944674384928042) * 1000000000000000 + 708896581336556) * 1000000000000000 + 662069693334411) * 1000000000000000 + 922773951297354) * 1000000000000000 + 819066795688988) * 1000000000000000 + 436927323852549) * 1000000000000000 + 139269434478370) * 1000000000000000 + 207200697918458) * 1000000000000000 + 493110326915434) * 1000000000000000 + 687338821895520) * 1000000000000000 + 37719300409892) * 1000000000000000 + 263013197618723) * 1000000000000000 + 899422699803903) * 1000000000000000 + 42413108163493) * 1000000000000000 + 919810616516449) * 1000000000000000 + 561934261328572) * 1000000000000000 + 997740735635615) * 1000000000000000 + 666823314435520) * 1000000000000000 + 3973260780061) * 1000000000000000 + 397756007043977) * 1000000000000000 + 975735118673856) * 1000000000000000 + 553450287217912) * 1000000000000000 + 42976887130385) * 1000000000000000 + 219468866918873) * 1000000000000000 + 761859376265736) * 1000000000000000 + 835986576351050) * 1000000000000000 + 363264690681618) * 1000000000000000 + 193311355241690) * 1000000000000000 + 950688389387002) * 1000000000000000 + 865916793232971) * 1000000000000000 + 823140255450534) * 1000000000000000 + 949914544100791) * 1000000000000000 + 740228188201620) * 1000000000000000 + 34998746312846) * 1000000000000000 + 432082455227756) * 1000000000000000 + 997466287767589)
  | 19 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((225 * 1000000000000000 + 898281564958194) * 1000000000000000 + 804927564565687) * 1000000000000000 + 342405694687955) * 1000000000000000 + 58300812630402) * 1000000000000000 + 80982273021830) * 1000000000000000 + 87432587517588) * 1000000000000000 + 903930828926472) * 1000000000000000 + 18599481746748) * 1000000000000000 + 897846274819881) * 1000000000000000 + 518846759148296) * 1000000000000000 + 531602914668060) * 1000000000000000 + 545019799070638) * 1000000000000000 + 54894962846214) * 1000000000000000 + 679915465006726) * 1000000000000000 + 12462248926163) * 1000000000000000 + 646193498861151) * 1000000000000000 + 148273120069312) * 1000000000000000 + 970624633979672) * 1000000000000000 + 190704206673039) * 1000000000000000 + 305521047883407) * 1000000000000000 + 18420119069292) * 1000000000000000 + 540900318406386) * 1000000000000000 + 301257213581229) * 1000000000000000 + 335506258505815) * 1000000000000000 + 963282910160120) * 1000000000000000 + 830469683264482) * 1000000000000000 + 264229846747398) * 1000000000000000 + 39082433416846) * 1000000000000000 + 602455272763441) * 1000000000000000 + 520209522453775) * 1000000000000000 + 178634121279215) * 1000000000000000 + 753710979577963) * 1000000000000000 + 851464484948572) * 1000000000000000 + 13906444615170) * 1000000000000000 + 875333561365080) * 1000000000000000 + 497190984326043) * 1000000000000000 + 34298290555759) * 1000000000000000 + 349109344819304) * 1000000000000000 + 569330648273688) * 1000000000000000 + 462504861246887) * 1000000000000000 + 195456766236815) * 1000000000000000 + 287246831319778) * 1000000000000000 + 116442476780703) * 1000000000000000 + 653014138451186) * 1000000000000000 + 86282747561889) * 1000000000000000 + 437218302837651) * 1000000000000000 + 58945746860714) * 1000000000000000 + 367962718324998) * 1000000000000000 + 609530215342483) * 1000000000000000 + 211042513950279) * 1000000000000000 + 894853817118560) * 1000000000000000 + 174575764976005) * 1000000000000000 + 338798396674015) * 1000000000000000 + 943077558368331) * 1000000000000000 + 877557711051123) * 1000000000000000 + 308708155827827) * 1000000000000000 + 877473588758974) * 1000000000000000 + 479734074473908) * 1000000000000000 + 394593755631433) * 1000000000000000 + 437572759011438) * 1000000000000000 + 695124938191979) * 1000000000000000 + 141779925084844) * 1000000000000000 + 686213213790547) * 1000000000000000 + 946949270768023) * 1000000000000000 + 397886416410453) * 1000000000000000 + 611876140605459) * 1000000000000000 + 30987951996224) * 1000000000000000 + 10180648364157) * 1000000000000000 + 348785814728192) * 1000000000000000 + 102400993817007) * 1000000000000000 + 607293931475689) * 1000000000000000 + 266208444848321) * 1000000000000000 + 13378968526772) * 1000000000000000 + 545892513905510) * 1000000000000000 + 380752424535092) * 1000000000000000 + 114689148703929) * 1000000000000000 + 826735762581560) * 1000000000000000 + 456945484152600) * 1000000000000000 + 888168875979137) * 1000000000000000 + 539984496746891) * 1000000000000000 + 436943044777043) * 1000000000000000 + 773970947041776) * 1000000000000000 + 504933218094646) * 1000000000000000 + 842223372653215) * 1000000000000000 + 167155568119207) * 1000000000000000 + 276999271788166) * 1000000000000000 + 681506108059583) * 1000000000000000 + 849690619512345) * 1000000000000000 + 297463702613029) * 1000000000000000 + 628924856290576) * 1000000000000000 + 319022879450008) * 1000000000000000 + 968508742129411) * 1000000000000000 + 342319973973871) * 1000000000000000 + 994145311523177) * 1000000000000000 + 94879342192641) * 1000000000000000 + 986062358112821) * 1000000000000000 + 404962810125369) * 1000000000000000 + 918570550923025) * 1000000000000000 + 568413283085678) * 1000000000000000 + 648187972279458) * 1000000000000000 + 239556437091284) * 1000000000000000 + 104865322830939) * 1000000000000000 + 329746065068235) * 1000000000000000 + 73411030820394) * 1000000000000000 + 433352728281857) * 1000000000000000 + 975711450207403) * 1000000000000000 + 925289528906247) * 1000000000000000 + 647043392312858) * 1000000000000000 + 879067757444101) * 1000000000000000 + 351878514381860) * 1000000000000000 + 326991391723111) * 1000000000000000 + 689055664203603) * 1000000000000000 + 45074707881572) * 1000000000000000 + 987436991095212) * 1000000000000000 + 778363195276512) * 1000000000000000 + 202010377980948)
  | _ => 0
def gbK4 : Nat → Nat
  | 0 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((865563 * 1000000000000000 + 52616424276557) * 1000000000000000 + 433034189383447) * 1000000000000000 + 951939728521580) * 1000000000000000 + 960651894740869) * 1000000000000000 + 19211568804887) * 1000000000000000 + 15129502740543) * 1000000000000000 + 240014941309620) * 1000000000000000 + 615463841626008) * 1000000000000000 + 565907339495491) * 1000000000000000 + 384300550625454) * 1000000000000000 + 443895105702136) * 1000000000000000 + 176252065157967) * 1000000000000000 + 980057517270657) * 1000000000000000 + 398969004814510) * 1000000000000000 + 220462271709310) * 1000000000000000 + 22589006852146) * 1000000000000000 + 207858662845276) * 1000000000000000 + 225110088949536) * 1000000000000000 + 120966926781045) * 1000000000000000 + 64367092270331) * 1000000000000000 + 37169828899594) * 1000000000000000 + 46122160126404) * 1000000000000000 + 360594440804516) * 1000000000000000 + 556138266397447) * 1000000000000000 + 590301880157186) * 1000000000000000 + 718603956679415) * 1000000000000000 + 726131129341451) * 1000000000000000 + 853566532248232) * 1000000000000000 + 393268816016564) * 1000000000000000 + 295265117207756) * 1000000000000000 + 533051898907987) * 1000000000000000 + 109067192160300) * 1000000000000000 + 979233128306701) * 1000000000000000 + 80338831809379) * 1000000000000000 + 710705853999449) * 1000000000000000 + 1116309377902) * 1000000000000000 + 310082275609922) * 1000000000000000 + 299763392388503) * 1000000000000000 + 522964219532584) * 1000000000000000 + 4233350674093) * 1000000000000000 + 858386898452147) * 1000000000000000 + 216325700333123) * 1000000000000000 + 709264601973027) * 1000000000000000 + 318548780914866) * 1000000000000000 + 848795272056626) * 1000000000000000 + 557575302056576) * 1000000000000000 + 285743615088608) * 1000000000000000 + 571440695847555) * 1000000000000000 + 740031597152323) * 1000000000000000 + 395897187815761) * 1000000000000000 + 136446734888730) * 1000000000000000 + 750125245442871) * 1000000000000000 + 937072600227257) * 1000000000000000 + 980139729043964) * 1000000000000000 + 691374880258389) * 1000000000000000 + 467843879541811) * 1000000000000000 + 657081364589161) * 1000000000000000 + 992883378778789) * 1000000000000000 + 837265442175354) * 1000000000000000 + 265063374666323) * 1000000000000000 + 449475154699639) * 1000000000000000 + 284499186057221) * 1000000000000000 + 878025771180728) * 1000000000000000 + 665966869347294) * 1000000000000000 + 382644390012641) * 1000000000000000 + 149451601131541) * 1000000000000000 + 957099766207765) * 1000000000000000 + 540657833621813) * 1000000000000000 + 627403711642165) * 1000000000000000 + 203341973228571) * 1000000000000000 + 818828598118992) * 1000000000000000 + 267399088063379) * 1000000000000000 + 162474407221863) * 1000000000000000 + 846693427416843) * 1000000000000000 + 582725038120146) * 1000000000000000 + 927600170683103) * 1000000000000000 + 593612381577284) * 1000000000000000 + 894140099425714) * 1000000000000000 + 732122810075856) * 1000000000000000 + 791019616063451) * 1000000000000000 + 545011361531272) * 1000000000000000 + 967589818455233) * 1000000000000000 + 467080356780016) * 1000000000000000 + 237316753030069) * 1000000000000000 + 370166567462882) * 1000000000000000 + 652462244813182) * 1000000000000000 + 102708677998121) * 1000000000000000 + 960150477501953) * 1000000000000000 + 937154459802275) * 1000000000000000 + 164193591602154) * 1000000000000000 + 532107709544623) * 1000000000000000 + 397916248993177) * 1000000000000000 + 493820553305241) * 1000000000000000 + 940911003759812) * 1000000000000000 + 591451658843315) * 1000000000000000 + 109153187708732) * 1000000000000000 + 523959562878442) * 1000000000000000 + 139835566516303) * 1000000000000000 + 779876697477352) * 1000000000000000 + 448511911636307) * 1000000000000000 + 340032568806257) * 1000000000000000 + 774465786610669) * 1000000000000000 + 225040568698669) * 1000000000000000 + 38872608918139) * 1000000000000000 + 740330708563973) * 1000000000000000 + 365621674820639) * 1000000000000000 + 679778232889503) * 1000000000000000 + 489323136791907) * 1000000000000000 + 206563490416705) * 1000000000000000 + 693580421305323) * 1000000000000000 + 129131673556131) * 1000000000000000 + 799260173329834) * 1000000000000000 + 899919423406723) * 1000000000000000 + 198650888713436) * 1000000000000000 + 60831368059425) * 1000000000000000 + 242435021649020) * 1000000000000000 + 351453669611551) * 1000000000000000 + 912922150098600) * 1000000000000000 + 504749276747977) * 1000000000000000 + 520860569486978) * 1000000000000000 + 470376205741010) * 1000000000000000 + 718544366253236) * 1000000000000000 + 839335913069521) * 1000000000000000 + 243033213576569) * 1000000000000000 + 186121185176354) * 1000000000000000 + 197389846862214) * 1000000000000000 + 771368764141013) * 1000000000000000 + 400104614705374) * 1000000000000000 + 74925931265588) * 1000000000000000 + 855863873648140) * 1000000000000000 + 76005673657786) * 1000000000000000 + 528410703836021) * 1000000000000000 + 49776775474180) * 1000000000000000 + 346864550741076) * 1000000000000000 + 185981009856022) * 1000000000000000 + 322885144087014) * 1000000000000000 + 610433880781175) * 1000000000000000 + 372069606697250) * 1000000000000000 + 835226259806621) * 1000000000000000 + 771555601777388) * 1000000000000000 + 475444118751351) * 1000000000000000 + 178206523713963) * 1000000000000000 + 247892410889312) * 1000000000000000 + 984382874790213) * 1000000000000000 + 185780119063995) * 1000000000000000 + 101265176248460) * 1000000000000000 + 276779726740026) * 1000000000000000 + 537403240474403) * 1000000000000000 + 672634981313104) * 1000000000000000 + 964228342462994) * 1000000000000000 + 833290609930815) * 1000000000000000 + 646036376173670) * 1000000000000000 + 505983658026891) * 1000000000000000 + 16598310867691) * 1000000000000000 + 760454052860303) * 1000000000000000 + 789878160565768) * 1000000000000000 + 611780072668180) * 1000000000000000 + 869205249851317) * 1000000000000000 + 988603821744097) * 1000000000000000 + 915612298381854) * 1000000000000000 + 176679693086724) * 1000000000000000 + 118959636361133) * 1000000000000000 + 633106912849305) * 1000000000000000 + 43669934440720)
  | 1 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((963112 * 1000000000000000 + 52958490489198) * 1000000000000000 + 194855403072645) * 1000000000000000 + 857477437613507) * 1000000000000000 + 11543417701725) * 1000000000000000 + 973870421772553) * 1000000000000000 + 204258613521079) * 1000000000000000 + 205134383067323) * 1000000000000000 + 112332048605157) * 1000000000000000 + 511686767598445) * 1000000000000000 + 53472576569655) * 1000000000000000 + 38338357414864) * 1000000000000000 + 652330365416608) * 1000000000000000 + 461038260773718) * 1000000000000000 + 745600064085150) * 1000000000000000 + 740092113268376) * 1000000000000000 + 71871212421694) * 1000000000000000 + 723998937017562) * 1000000000000000 + 214211057994567) * 1000000000000000 + 195259328514167) * 1000000000000000 + 689524653974865) * 1000000000000000 + 980459784818473) * 1000000000000000 + 356057120093295) * 1000000000000000 + 409533196352968) * 1000000000000000 + 946957587479461) * 1000000000000000 + 510884349568854) * 1000000000000000 + 911616760022910) * 1000000000000000 + 615250193038780) * 1000000000000000 + 109533310007844) * 1000000000000000 + 961774558780636) * 1000000000000000 + 630084001775898) * 1000000000000000 + 265641950470551) * 1000000000000000 + 155061206097657) * 1000000000000000 + 171836608124717) * 1000000000000000 + 494146644715970) * 1000000000000000 + 527299769004752) * 1000000000000000 + 743782408613289) * 1000000000000000 + 176259762579491) * 1000000000000000 + 697617427476142) * 1000000000000000 + 638468628161670) * 1000000000000000 + 549302944041834) * 1000000000000000 + 999849743778068) * 1000000000000000 + 206087517431073) * 1000000000000000 + 267296707324773) * 1000000000000000 + 747804840730857) * 1000000000000000 + 670451121753161) * 1000000000000000 + 960996737951563) * 1000000000000000 + 670422969270786) * 1000000000000000 + 864521238227752) * 1000000000000000 + 491907393745422) * 1000000000000000 + 902990144296964) * 1000000000000000 + 617486530524012) * 1000000000000000 + 250334400816328) * 1000000000000000 + 335964110737442) * 1000000000000000 + 379201974666427) * 1000000000000000 + 986996467142127) * 1000000000000000 + 189854298018396) * 1000000000000000 + 252230887341429) * 1000000000000000 + 514087460347421) * 1000000000000000 + 179037690775624) * 1000000000000000 + 371742511097240) * 1000000000000000 + 235984161375435) * 1000000000000000 + 852531718453140) * 1000000000000000 + 242861692357081) * 1000000000000000 + 940486607634447) * 1000000000000000 + 787062253496955) * 1000000000000000 + 728252344436189) * 1000000000000000 + 441161172624303) * 1000000000000000 + 410841439231250) * 1000000000000000 + 390435520625641) * 1000000000000000 + 277628355569702) * 1000000000000000 + 843181109682461) * 1000000000000000 + 688597971759089) * 1000000000000000 + 859609994313374) * 1000000000000000 + 933939756543447) * 1000000000000000 + 87601957464751) * 1000000000000000 + 107279618589440) * 1000000000000000 + 955085130014945) * 1000000000000000 + 256921955823709) * 1000000000000000 + 344947415539992) * 1000000000000000 + 150247613195278) * 1000000000000000 + 170009531916015) * 1000000000000000 + 834848608711581) * 1000000000000000 + 958925859194326) * 1000000000000000 + 334293910732077) * 1000000000000000 + 943027282520848) * 1000000000000000 + 287462755699017) * 1000000000000000 + 655028074344751) * 1000000000000000 + 382205574643103) * 1000000000000000 + 558062030903592) * 1000000000000000 + 402867092739318) * 1000000000000000 + 329967624673534) * 1000000000000000 + 390211493466105) * 1000000000000000 + 165267441401346) * 1000000000000000 + 897799500665056) * 1000000000000000 + 992194920051435) * 1000000000000000 + 237367645584038) * 1000000000000000 + 224006067317937) * 1000000000000000 + 592742814058852) * 1000000000000000 + 342441186122243) * 1000000000000000 + 249369178011494) * 1000000000000000 + 679319048449980) * 1000000000000000 + 371737294650140) * 1000000000000000 + 402328730704772) * 1000000000000000 + 879568045756434) * 1000000000000000 + 424591306928454) * 1000000000000000 + 993257030643233) * 1000000000000000 + 627286651140650) * 1000000000000000 + 397012122902026) * 1000000000000000 + 647521841475594) * 1000000000000000 + 143578876714367) * 1000000000000000 + 172462077381074) * 1000000000000000 + 142450937444372) * 1000000000000000 + 140394720895808) * 1000000000000000 + 675593623128667) * 1000000000000000 + 943545602039521) * 1000000000000000 + 543676619728937) * 1000000000000000 + 344126260554117) * 1000000000000000 + 259429717127027) * 1000000000000000 + 477573733410261) * 1000000000000000 + 278087394861970) * 1000000000000000 + 586955942903557) * 1000000000000000 + 843291030254038) * 1000000000000000 + 415266003357050) * 1000000000000000 + 473012355554263) * 1000000000000000 + 122402189160483) * 1000000000000000 + 994437217554584) * 1000000000000000 + 496209166561649) * 1000000000000000 + 681454691377033) * 1000000000000000 + 103099317477183) * 1000000000000000 + 992883681719726) * 1000000000000000 + 578002103233730) * 1000000000000000 + 809608298556008) * 1000000000000000 + 29364177702109) * 1000000000000000 + 635790256366776) * 1000000000000000 + 948293110470351) * 1000000000000000 + 552367868580714) * 1000000000000000 + 940118940849387) * 1000000000000000 + 254564034117315) * 1000000000000000 + 3081590081483) * 1000000000000000 + 641475260618190) * 1000000000000000 + 692263056137444) * 1000000000000000 + 230263513362529) * 1000000000000000 + 469078012908941) * 1000000000000000 + 14326591465110) * 1000000000000000 + 470633899159404) * 1000000000000000 + 13183923898348) * 1000000000000000 + 435278053942553) * 1000000000000000 + 195386411925504) * 1000000000000000 + 216869077248316) * 1000000000000000 + 26085906606826) * 1000000000000000 + 404249520845999) * 1000000000000000 + 321975383152651) * 1000000000000000 + 323270056582997) * 1000000000000000 + 616706600651987) * 1000000000000000 + 102372955837859) * 1000000000000000 + 171839591047631) * 1000000000000000 + 121429418075695) * 1000000000000000 + 441531846779959) * 1000000000000000 + 978911100549829) * 1000000000000000 + 200265238875884) * 1000000000000000 + 395092503044128) * 1000000000000000 + 471269634778073) * 1000000000000000 + 666666964647255) * 1000000000000000 + 308305471143937)
  | 2 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((984521 * 1000000000000000 + 101887516486184) * 1000000000000000 + 947274148831471) * 1000000000000000 + 190370254632438) * 1000000000000000 + 241655286897009) * 1000000000000000 + 819604961020639) * 1000000000000000 + 116152639876128) * 1000000000000000 + 344877564328169) * 1000000000000000 + 108647363084361) * 1000000000000000 + 789537884281640) * 1000000000000000 + 400384744806422) * 1000000000000000 + 708601931960476) * 1000000000000000 + 425061690188349) * 1000000000000000 + 25892421625370) * 1000000000000000 + 266761700176259) * 1000000000000000 + 233844179483584) * 1000000000000000 + 280304417468698) * 1000000000000000 + 420485433291731) * 1000000000000000 + 21102770076500) * 1000000000000000 + 702779730718537) * 1000000000000000 + 259061542595379) * 1000000000000000 + 43035026353841) * 1000000000000000 + 333151536465771) * 1000000000000000 + 323352777775288) * 1000000000000000 + 826149193967952) * 1000000000000000 + 39934672060211) * 1000000000000000 + 407016606180169) * 1000000000000000 + 286481671685534) * 1000000000000000 + 678928312722315) * 1000000000000000 + 847350389779497) * 1000000000000000 + 253824789529680) * 1000000000000000 + 59685521029495) * 1000000000000000 + 402254286312321) * 1000000000000000 + 969489563405108) * 1000000000000000 + 406946125744931) * 1000000000000000 + 443862677351020) * 1000000000000000 + 792122400306957) * 1000000000000000 + 625545677771648) * 1000000000000000 + 930691093572275) * 1000000000000000 + 95785285841313) * 1000000000000000 + 92409985555497) * 1000000000000000 + 81712564439054) * 1000000000000000 + 534558974807666) * 1000000000000000 + 656535429405501) * 1000000000000000 + 631978059079315) * 1000000000000000 + 214937520761528) * 1000000000000000 + 125296142285803) * 1000000000000000 + 990903132898612) * 1000000000000000 + 424835102942272) * 1000000000000000 + 58411780923488) * 1000000000000000 + 720639337251491) * 1000000000000000 + 959359009442727) * 1000000000000000 + 290478260527212) * 1000000000000000 + 239441709068943) * 1000000000000000 + 87005864319289) * 1000000000000000 + 934908546094713) * 1000000000000000 + 210945879962963) * 1000000000000000 + 539633769739140) * 1000000000000000 + 944354657610028) * 1000000000000000 + 363083541041545) * 1000000000000000 + 353062523939913) * 1000000000000000 + 675022247650328) * 1000000000000000 + 400221533797691) * 1000000000000000 + 892892255647878) * 1000000000000000 + 22650779603236) * 1000000000000000 + 900993386842767) * 1000000000000000 + 703709170525317) * 1000000000000000 + 168271777705700) * 1000000000000000 + 665894430879459) * 1000000000000000 + 220707301019453) * 1000000000000000 + 103186693190536) * 1000000000000000 + 887691439047360) * 1000000000000000 + 367797107332834) * 1000000000000000 + 362385982385506) * 1000000000000000 + 799976086339442) * 1000000000000000 + 937950134268440) * 1000000000000000 + 869316259516266) * 1000000000000000 + 234270213331723) * 1000000000000000 + 169250425848541) * 1000000000000000 + 76370907140018) * 1000000000000000 + 798069770353620) * 1000000000000000 + 714927935699584) * 1000000000000000 + 933398116892202) * 1000000000000000 + 264020864983710) * 1000000000000000 + 713436639576913) * 1000000000000000 + 786310890978619) * 1000000000000000 + 471364301717010) * 1000000000000000 + 549131429402874) * 1000000000000000 + 415092669059323) * 1000000000000000 + 872914545848994) * 1000000000000000 + 114802543999621) * 1000000000000000 + 357786052121132) * 1000000000000000 + 891510401999200) * 1000000000000000 + 831197277068608) * 1000000000000000 + 691323466883386) * 1000000000000000 + 901607086236174) * 1000000000000000 + 787461290974507) * 1000000000000000 + 549998043753011) * 1000000000000000 + 645138349419316) * 1000000000000000 + 452931227043255) * 1000000000000000 + 294960919251141) * 1000000000000000 + 804646616445452) * 1000000000000000 + 950142302840655) * 1000000000000000 + 359366734663422) * 1000000000000000 + 442266271569292) * 1000000000000000 + 439566807755923) * 1000000000000000 + 382232787894138) * 1000000000000000 + 272881649949072) * 1000000000000000 + 811900874787496) * 1000000000000000 + 344668458370517) * 1000000000000000 + 700313648848347) * 1000000000000000 + 864878350251587) * 1000000000000000 + 474087644645888) * 1000000000000000 + 508813127659101) * 1000000000000000 + 249690115517907) * 1000000000000000 + 82427466842955) * 1000000000000000 + 183275133667787) * 1000000000000000 + 43566394736935) * 1000000000000000 + 879395552298116) * 1000000000000000 + 470074742850883) * 1000000000000000 + 450388760883391) * 1000000000000000 + 165653409313089) * 1000000000000000 + 505407069008744) * 1000000000000000 + 66359598590096) * 1000000000000000 + 978738600817586) * 1000000000000000 + 346786907574212) * 1000000000000000 + 881014911777164) * 1000000000000000 + 493019655864630) * 1000000000000000 + 641719180508344) * 1000000000000000 + 92173476930381) * 1000000000000000 + 420625819701947) * 1000000000000000 + 266922263904072) * 1000000000000000 + 918732851058012) * 1000000000000000 + 514038972099979) * 1000000000000000 + 718010146026926) * 1000000000000000 + 815227697352480) * 1000000000000000 + 253513005136823) * 1000000000000000 + 30417004806944) * 1000000000000000 + 450578091031717) * 1000000000000000 + 793770861578110) * 1000000000000000 + 478723741862785) * 1000000000000000 + 544022170160923) * 1000000000000000 + 983092563687492) * 1000000000000000 + 833159983953178) * 1000000000000000 + 589995808290888) * 1000000000000000 + 432494591877150) * 1000000000000000 + 46252757467393) * 1000000000000000 + 363248631135359) * 1000000000000000 + 302091887327772) * 1000000000000000 + 587380011569482) * 1000000000000000 + 477082752720503) * 1000000000000000 + 408138608718080) * 1000000000000000 + 882409396030680) * 1000000000000000 + 554991988058032) * 1000000000000000 + 506526245269657) * 1000000000000000 + 711316093551156) * 1000000000000000 + 28767657753430) * 1000000000000000 + 406225680932747) * 1000000000000000 + 601388365746830) * 1000000000000000 + 213164281594951) * 1000000000000000 + 995318531922971) * 1000000000000000 + 123839946593542) * 1000000000000000 + 880890265028359) * 1000000000000000 + 164597205765500) * 1000000000000000 + 942719490724292)
  | 3 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((210998 * 1000000000000000 + 108829746108747) * 1000000000000000 + 859626395435428) * 1000000000000000 + 140091666264322) * 1000000000000000 + 579522393120827) * 1000000000000000 + 806365036098893) * 1000000000000000 + 132995300730703) * 1000000000000000 + 668524812321045) * 1000000000000000 + 986550236977649) * 1000000000000000 + 434456849847160) * 1000000000000000 + 220743158049148) * 1000000000000000 + 792559802478759) * 1000000000000000 + 606331481314981) * 1000000000000000 + 113566868825534) * 1000000000000000 + 658453127045219) * 1000000000000000 + 294688126539712) * 1000000000000000 + 178845357576421) * 1000000000000000 + 533579735141688) * 1000000000000000 + 37511422589327) * 1000000000000000 + 982570751670916) * 1000000000000000 + 441005620297011) * 1000000000000000 + 601837028384308) * 1000000000000000 + 58979570892245) * 1000000000000000 + 888127494957155) * 1000000000000000 + 130350955645132) * 1000000000000000 + 127116799476935) * 1000000000000000 + 254001453801158) * 1000000000000000 + 298392453368722) * 1000000000000000 + 374109168979338) * 1000000000000000 + 456192283385363) * 1000000000000000 + 956402461013951) * 1000000000000000 + 997474637300116) * 1000000000000000 + 242440293680134) * 1000000000000000 + 133750873297768) * 1000000000000000 + 34472794954669) * 1000000000000000 + 924658970952962) * 1000000000000000 + 370759944688490) * 1000000000000000 + 456571887636613) * 1000000000000000 + 477015417572745) * 1000000000000000 + 569994774513124) * 1000000000000000 + 975192809168939) * 1000000000000000 + 587851291030422) * 1000000000000000 + 135138604729339) * 1000000000000000 + 426148588784165) * 1000000000000000 + 28072388663414) * 1000000000000000 + 479433013548135) * 1000000000000000 + 130325001012991) * 1000000000000000 + 107504489396611) * 1000000000000000 + 734488207312970) * 1000000000000000 + 852792185486020) * 1000000000000000 + 869950000708378) * 1000000000000000 + 985178892530127) * 1000000000000000 + 105364807408090) * 1000000000000000 + 569457790770270) * 1000000000000000 + 491898237304474) * 1000000000000000 + 692194201669723) * 1000000000000000 + 99462644565613) * 1000000000000000 + 815985592605018) * 1000000000000000 + 868842159837050) * 1000000000000000 + 849547320420871) * 1000000000000000 + 530940100690839) * 1000000000000000 + 291121141043137) * 1000000000000000 + 492327464264095) * 1000000000000000 + 64618285247765) * 1000000000000000 + 968489668536054) * 1000000000000000 + 26124889116088) * 1000000000000000 + 578156243087904) * 1000000000000000 + 660430618761866) * 1000000000000000 + 858458287033932) * 1000000000000000 + 949101054175803) * 1000000000000000 + 418851110438669) * 1000000000000000 + 396991041837999) * 1000000000000000 + 386428991399463) * 1000000000000000 + 783145691612442) * 1000000000000000 + 638486107430898) * 1000000000000000 + 84948301917933) * 1000000000000000 + 889750409237619) * 1000000000000000 + 422033291651154) * 1000000000000000 + 894879922238581) * 1000000000000000 + 18259137892974) * 1000000000000000 + 285485297434654) * 1000000000000000 + 583675043823867) * 1000000000000000 + 771011989417164) * 1000000000000000 + 568034543622439) * 1000000000000000 + 426697977551636) * 1000000000000000 + 888437962617835) * 1000000000000000 + 790193362904067) * 1000000000000000 + 461676065521275) * 1000000000000000 + 272829518690520) * 1000000000000000 + 209116253670352) * 1000000000000000 + 171344196598978) * 1000000000000000 + 334873670079282) * 1000000000000000 + 403330771050197) * 1000000000000000 + 992404456691859) * 1000000000000000 + 587487876008444) * 1000000000000000 + 221049509013145) * 1000000000000000 + 543511419890028) * 1000000000000000 + 330333182405965) * 1000000000000000 + 319779398670911) * 1000000000000000 + 699859579092940) * 1000000000000000 + 689046831425469) * 1000000000000000 + 573307663994279) * 1000000000000000 + 657081046053661) * 1000000000000000 + 256009171141374) * 1000000000000000 + 264416837570703) * 1000000000000000 + 422159978148652) * 1000000000000000 + 293203925245726) * 1000000000000000 + 287478301356661) * 1000000000000000 + 272834745505904) * 1000000000000000 + 833493714589820) * 1000000000000000 + 381954878967456) * 1000000000000000 + 822604844928420) * 1000000000000000 + 181673199476597) * 1000000000000000 + 118070042844120) * 1000000000000000 + 223631428227489) * 1000000000000000 + 564901576235437) * 1000000000000000 + 477979798303712) * 1000000000000000 + 877443231772128) * 1000000000000000 + 727948480912550) * 1000000000000000 + 353697201138257) * 1000000000000000 + 197614624014059) * 1000000000000000 + 536573876299546) * 1000000000000000 + 592417131151524) * 1000000000000000 + 672075846822847) * 1000000000000000 + 27531629094936) * 1000000000000000 + 442964794783165) * 1000000000000000 + 148586518101189) * 1000000000000000 + 752908407644714) * 1000000000000000 + 381708468889495) * 1000000000000000 + 3865701846045) * 1000000000000000 + 675096927243334) * 1000000000000000 + 44564650219757) * 1000000000000000 + 425663447667276) * 1000000000000000 + 469194658128845) * 1000000000000000 + 306423714746820) * 1000000000000000 + 440035494452457) * 1000000000000000 + 317045487507105) * 1000000000000000 + 14657417066937) * 1000000000000000 + 519118316252112) * 1000000000000000 + 504822436027245) * 1000000000000000 + 358213900021626) * 1000000000000000 + 506389432807051) * 1000000000000000 + 558324804695439) * 1000000000000000 + 417177078133862) * 1000000000000000 + 137722412920900) * 1000000000000000 + 849238330316374) * 1000000000000000 + 382403601092734) * 1000000000000000 + 98486317593737) * 1000000000000000 + 744692528417655) * 1000000000000000 + 576919832812958) * 1000000000000000 + 274313895668144) * 1000000000000000 + 648286278967618) * 1000000000000000 + 312220689115305) * 1000000000000000 + 836239985018282) * 1000000000000000 + 408252270273043) * 1000000000000000 + 303985201894518) * 1000000000000000 + 51818516345181) * 1000000000000000 + 201833017867021) * 1000000000000000 + 313943425267252) * 1000000000000000 + 346542398268446) * 1000000000000000 + 877120895222194) * 1000000000000000 + 580450362758894) * 1000000000000000 + 312578327079073) * 1000000000000000 + 938407688707603) * 1000000000000000 + 832908282028368)
  | 4 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((2664989 * 1000000000000000 + 700724160562908) * 1000000000000000 + 495570001677154) * 1000000000000000 + 95712232742934) * 1000000000000000 + 321878682306593) * 1000000000000000 + 391334863047633) * 1000000000000000 + 255172889737890) * 1000000000000000 + 665612351023952) * 1000000000000000 + 82909790195672) * 1000000000000000 + 882959706782795) * 1000000000000000 + 997212857906131) * 1000000000000000 + 202789161393770) * 1000000000000000 + 158976146652526) * 1000000000000000 + 480237945152765) * 1000000000000000 + 552535959543690) * 1000000000000000 + 912155064609299) * 1000000000000000 + 404099619778138) * 1000000000000000 + 166159178403787) * 1000000000000000 + 36588317791837) * 1000000000000000 + 850333572605968) * 1000000000000000 + 785327387360988) * 1000000000000000 + 766757863427119) * 1000000000000000 + 9421582758970) * 1000000000000000 + 514863354393994) * 1000000000000000 + 622206960620235) * 1000000000000000 + 95837518365294) * 1000000000000000 + 723687728794205) * 1000000000000000 + 718158372139096) * 1000000000000000 + 922593908654401) * 1000000000000000 + 523814081006532) * 1000000000000000 + 62724062898357) * 1000000000000000 + 64069072969636) * 1000000000000000 + 349873977024884) * 1000000000000000 + 483655261759784) * 1000000000000000 + 469692627196745) * 1000000000000000 + 588874531007995) * 1000000000000000 + 663088462533083) * 1000000000000000 + 660557963824381) * 1000000000000000 + 859019635038279) * 1000000000000000 + 447613231687882) * 1000000000000000 + 650501139050369) * 1000000000000000 + 587738858011437) * 1000000000000000 + 457201769209865) * 1000000000000000 + 202135091451817) * 1000000000000000 + 154101749819421) * 1000000000000000 + 276748716224863) * 1000000000000000 + 669745510231651) * 1000000000000000 + 945742527539326) * 1000000000000000 + 691181412840267) * 1000000000000000 + 685796086806091) * 1000000000000000 + 185672117723315) * 1000000000000000 + 809030089866150) * 1000000000000000 + 76841493653322) * 1000000000000000 + 764106418210811) * 1000000000000000 + 974451241087174) * 1000000000000000 + 839855138115119) * 1000000000000000 + 79415652542218) * 1000000000000000 + 296804661124303) * 1000000000000000 + 646971856417766) * 1000000000000000 + 194417131680313) * 1000000000000000 + 395962436806136) * 1000000000000000 + 634252340713688) * 1000000000000000 + 411836019002305) * 1000000000000000 + 688630599804605) * 1000000000000000 + 991515878182647) * 1000000000000000 + 389349995151982) * 1000000000000000 + 512185293093873) * 1000000000000000 + 340681734894776) * 1000000000000000 + 351661057968055) * 1000000000000000 + 95355124806188) * 1000000000000000 + 294315450511742) * 1000000000000000 + 914376153743094) * 1000000000000000 + 601855073416061) * 1000000000000000 + 369928798881151) * 1000000000000000 + 656116324795137) * 1000000000000000 + 465968607819488) * 1000000000000000 + 335014266706024)
  | _ => 0
def gbK3 : Nat → Nat
  | 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((8803887376678 * 1000000000000000 + 42514803317535) * 1000000000000000 + 40071709667401) * 1000000000000000 + 464949651426682) * 1000000000000000 + 752631779480852) * 1000000000000000 + 794653662836435) * 1000000000000000 + 325304707699101) * 1000000000000000 + 403875215878916) * 1000000000000000 + 8793782803599) * 1000000000000000 + 784113288677475) * 1000000000000000 + 883205350641987) * 1000000000000000 + 25737337587739) * 1000000000000000 + 607684953973822) * 1000000000000000 + 376984471474345) * 1000000000000000 + 853674402041899) * 1000000000000000 + 794045133911917) * 1000000000000000 + 45498780396196) * 1000000000000000 + 874639594271291) * 1000000000000000 + 940503645240827) * 1000000000000000 + 820431929416622) * 1000000000000000 + 196312601929891) * 1000000000000000 + 589394290824360) * 1000000000000000 + 17285765976231) * 1000000000000000 + 400302999379972) * 1000000000000000 + 14130010722664) * 1000000000000000 + 742218003733570) * 1000000000000000 + 700359075799849) * 1000000000000000 + 711490059011233) * 1000000000000000 + 759347350091811) * 1000000000000000 + 325537624062809) * 1000000000000000 + 208780773199537) * 1000000000000000 + 453197177991661) * 1000000000000000 + 13157344180629) * 1000000000000000 + 354031745612372) * 1000000000000000 + 740152705172607) * 1000000000000000 + 327440460283547) * 1000000000000000 + 519872833890226) * 1000000000000000 + 956118317213891) * 1000000000000000 + 477104678951439) * 1000000000000000 + 311513869418530) * 1000000000000000 + 352483141947898) * 1000000000000000 + 822615639164125) * 1000000000000000 + 61720143668039) * 1000000000000000 + 603504281307068) * 1000000000000000 + 268492676184238) * 1000000000000000 + 905118885921284) * 1000000000000000 + 14556749730999) * 1000000000000000 + 748453730236732) * 1000000000000000 + 674509873638822) * 1000000000000000 + 544061516576073) * 1000000000000000 + 443346484440129) * 1000000000000000 + 820204642647613) * 1000000000000000 + 146493124868000) * 1000000000000000 + 920140665707032) * 1000000000000000 + 387635135483336) * 1000000000000000 + 641497347824394) * 1000000000000000 + 253197464964663) * 1000000000000000 + 986994571246071) * 1000000000000000 + 992792517805117) * 1000000000000000 + 798806585377040)
  | _ => 0
def gbK2 : Nat → Nat
  | 0 => (((((119 * 1000000000000000 + 410607989029559) * 1000000000000000 + 986318465745830) * 1000000000000000 + 748182511390749) * 1000000000000000 + 236083923338281) * 1000000000000000 + 299903176327440)
  | _ => 0
def gbHint : Nat → Nat
  | 0 => 0x0
  | 1 => 0x2
  | 2 => 0x1
  | 3 => 0x3
  | 4 => 0x4
  | 5 => 0x5
  | 6 => 0x6
  | 7 => 0xcca
  | 8 => 0x15ca
  | 9 => 0x170a
  | _ => 0
def gbN (k : Nat) : Nat :=
  match k with
  | 8 => 1
  | 7 => 68
  | 6 => 1812
  | 5 => 2219
  | 4 => 492
  | 3 => 36
  | 2 => 3
  | _ => 0
def gbR (k i : Nat) : Nat :=
  match k with
  | 8 => packedAt gbK8 (i*15) 6
  | 7 => packedAt gbK7 (i*26) 17
  | 6 => packedAt gbK6 (i*37) 28
  | 5 => packedAt gbK5 (i*48) 39
  | 4 => packedAt gbK4 (i*59) 50
  | 3 => packedAt gbK3 (i*70) 61
  | 2 => packedAt gbK2 (i*81) 72
  | _ => 0
def gbH (k i : Nat) : Nat :=
  match k with
  | 8 => gbHint (packedAt gbK8 (i*15+6) 9)
  | 7 => gbHint (packedAt gbK7 (i*26+17) 9)
  | 6 => gbHint (packedAt gbK6 (i*37+28) 9)
  | 5 => gbHint (packedAt gbK5 (i*48+39) 9)
  | 4 => gbHint (packedAt gbK4 (i*59+50) 9)
  | 3 => gbHint (packedAt gbK3 (i*70+61) 9)
  | 2 => gbHint (packedAt gbK2 (i*81+72) 9)
  | _ => 0
def gbI (k h : Nat) : Nat :=
  match k with
  | 8 => packedAt gbK8 (16+((h/1+packedAt gbK8 (15+(h % 1)*1) 1) % 2)*1) 1
  | 7 => packedAt gbK7 (1922+((h/22+packedAt gbK7 (1768+(h % 22)*7) 7) % 82)*8) 8
  | 6 => packedAt gbK6 (74292+((h/604+packedAt gbK6 (67044+(h % 604)*12) 12) % 2392)*12) 12
  | 5 => packedAt gbK5 (115380+((h/739+packedAt gbK5 (106512+(h % 739)*12) 12) % 3543)*13) 13
  | 4 => packedAt gbK4 (30668+((h/164+packedAt gbK4 (29028+(h % 164)*10) 10) % 591)*10) 10
  | 3 => packedAt gbK3 (2592+((h/12+packedAt gbK3 (2520+(h % 12)*6) 6) % 57)*7) 7
  | 2 => packedAt gbK2 (246+((h/1+packedAt gbK2 (243+(h % 1)*3) 3) % 5)*3) 3
  | _ => 0
def gbPos : Nat → Bits
  | 0 => (((1 * 1000000000000000 + 257510604878343) * 1000000000000000 + 263289760767313) * 1000000000000000 + 123061137654591)
  | 1 => (((4 * 1000000000000000 + 292546352714195) * 1000000000000000 + 6205878082534) * 1000000000000000 + 94413035797964)
  | 2 => ((11149012133114 * 1000000000000000 + 185165446886336) * 1000000000000000 + 169201867099663)
  | 3 => (((5 * 1000000000000000 + 697840398889187) * 1000000000000000 + 576729684956717) * 1000000000000000 + 319229283504112)
  | 4 => ((664613 * 1000000000000000 + 997892306820724) * 1000000000000000 + 469224993452032)
  | 5 => (((5 * 1000000000000000 + 708990770159225) * 1000000000000000 + 526340685941346) * 1000000000000000 + 94607543304192)
  | _ => 0
def gbNeg : Nat → Bits
  | 0 => ((181237306280626 * 1000000000000000 + 331862011241897) * 1000000000000000 + 921850482213141)
  | 1 => (((1 * 1000000000000000 + 435962048993551) * 1000000000000000 + 696903541691516) * 1000000000000000 + 46064964883788)
  | 2 => ((28679040903660 * 1000000000000000 + 863567375945562) * 1000000000000000 + 640640849612298)
  | 3 => (((3 * 1000000000000000 + 278214989254310) * 1000000000000000 + 686498734714085) * 1000000000000000 + 213003505994400)
  | 4 => ((133837231945181 * 1000000000000000 + 504100750314509) * 1000000000000000 + 547419182276608)
  | 5 => ((804417397317594 * 1000000000000000 + 612857464434746) * 1000000000000000 + 280160834617344)
  | _ => 0
def gbAtlas : Atlas := ⟨8,rawDecor 63 gbPos gbNeg, ((((((((((13407 * 1000000000000000 + 603339699643145) * 1000000000000000 + 519844248959474) * 1000000000000000 + 938931276640693) * 1000000000000000 + 781787663030464) * 1000000000000000 + 550012740059560) * 1000000000000000 + 609587378439870) * 1000000000000000 + 229245853697343) * 1000000000000000 + 799258443338729) * 1000000000000000 + 876793051673147) * 1000000000000000 + 591649196306080), gbN, gbR, gbH, gbI⟩
end PEqualNP.Outside.L_meta_119506.SmallBody
namespace PEqualNP.Outside.L_meta_119506.SmallBody
open PEqualNP.Outside.L_meta_119506.SmallBody.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_4_0 : Interval s0Atlas 4 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls0_4 : Interval s0Atlas 4 0 1 := bs0_4_0
theorem alls0 : ∀ k ≤ 4, ∀ i < count s0Atlas k, checkRow s0Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls0_4 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs1_2_0 : Interval s1Atlas 2 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls1_2 : Interval s1Atlas 2 0 1 := bs1_2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs1_3_0 : Interval s1Atlas 3 0 5 := block_range (n:=5) (by decide +kernel)
theorem alls1_3 : Interval s1Atlas 3 0 5 := bs1_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs1_4_0 : Interval s1Atlas 4 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls1_4 : Interval s1Atlas 4 0 1 := bs1_4_0
theorem alls1 : ∀ k ≤ 4, ∀ i < count s1Atlas k, checkRow s1Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls1_2 i (by omega) hi
  · exact alls1_3 i (by omega) hi
  · exact alls1_4 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_4_0 : Interval s2Atlas 4 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls2_4 : Interval s2Atlas 4 0 1 := bs2_4_0
theorem alls2 : ∀ k ≤ 4, ∀ i < count s2Atlas k, checkRow s2Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls2_4 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs3_4_0 : Interval s3Atlas 4 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls3_4 : Interval s3Atlas 4 0 1 := bs3_4_0
theorem alls3 : ∀ k ≤ 4, ∀ i < count s3Atlas k, checkRow s3Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls3_4 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs4_4_0 : Interval s4Atlas 4 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls4_4 : Interval s4Atlas 4 0 1 := bs4_4_0
theorem alls4 : ∀ k ≤ 4, ∀ i < count s4Atlas k, checkRow s4Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls4_4 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_4_0 : Interval s5Atlas 4 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls5_4 : Interval s5Atlas 4 0 1 := bs5_4_0
theorem alls5 : ∀ k ≤ 4, ∀ i < count s5Atlas k, checkRow s5Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls5_4 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_2_0 : Interval gbAtlas 2 0 3 := block_range (n:=3) (by decide +kernel)
theorem allgb_2 : Interval gbAtlas 2 0 3 := bgb_2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_0 : Interval gbAtlas 3 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_32 : Interval gbAtlas 3 32 4 := block_range (n:=4) (by decide +kernel)
theorem allgb_3 : Interval gbAtlas 3 0 36 := (concat bgb_3_0 bgb_3_32)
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
theorem bgb_4_480 : Interval gbAtlas 4 480 12 := block_range (n:=12) (by decide +kernel)
theorem allgb_4 : Interval gbAtlas 4 0 492 := (concat (concat (concat (concat bgb_4_0 bgb_4_32) (concat bgb_4_64 bgb_4_96)) (concat (concat bgb_4_128 bgb_4_160) (concat bgb_4_192 bgb_4_224))) (concat (concat (concat bgb_4_256 bgb_4_288) (concat bgb_4_320 bgb_4_352)) (concat (concat bgb_4_384 bgb_4_416) (concat bgb_4_448 bgb_4_480))))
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
theorem bgb_5_2208 : Interval gbAtlas 5 2208 11 := block_range (n:=11) (by decide +kernel)
theorem allgb_5 : Interval gbAtlas 5 0 2219 := (concat (concat (concat (concat (concat (concat bgb_5_0 bgb_5_32) (concat bgb_5_64 bgb_5_96)) (concat (concat bgb_5_128 bgb_5_160) (concat bgb_5_192 bgb_5_224))) (concat (concat (concat bgb_5_256 bgb_5_288) (concat bgb_5_320 bgb_5_352)) (concat (concat bgb_5_384 bgb_5_416) (concat bgb_5_448 (concat bgb_5_480 bgb_5_512))))) (concat (concat (concat (concat bgb_5_544 bgb_5_576) (concat bgb_5_608 bgb_5_640)) (concat (concat bgb_5_672 bgb_5_704) (concat bgb_5_736 (concat bgb_5_768 bgb_5_800)))) (concat (concat (concat bgb_5_832 bgb_5_864) (concat bgb_5_896 bgb_5_928)) (concat (concat bgb_5_960 bgb_5_992) (concat bgb_5_1024 (concat bgb_5_1056 bgb_5_1088)))))) (concat (concat (concat (concat (concat bgb_5_1120 bgb_5_1152) (concat bgb_5_1184 bgb_5_1216)) (concat (concat bgb_5_1248 bgb_5_1280) (concat bgb_5_1312 bgb_5_1344))) (concat (concat (concat bgb_5_1376 bgb_5_1408) (concat bgb_5_1440 bgb_5_1472)) (concat (concat bgb_5_1504 bgb_5_1536) (concat bgb_5_1568 (concat bgb_5_1600 bgb_5_1632))))) (concat (concat (concat (concat bgb_5_1664 bgb_5_1696) (concat bgb_5_1728 bgb_5_1760)) (concat (concat bgb_5_1792 bgb_5_1824) (concat bgb_5_1856 (concat bgb_5_1888 bgb_5_1920)))) (concat (concat (concat bgb_5_1952 bgb_5_1984) (concat bgb_5_2016 bgb_5_2048)) (concat (concat bgb_5_2080 bgb_5_2112) (concat bgb_5_2144 (concat bgb_5_2176 bgb_5_2208)))))))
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
theorem bgb_6_960 : Interval gbAtlas 6 960 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_992 : Interval gbAtlas 6 992 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1024 : Interval gbAtlas 6 1024 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1056 : Interval gbAtlas 6 1056 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1088 : Interval gbAtlas 6 1088 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1120 : Interval gbAtlas 6 1120 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1152 : Interval gbAtlas 6 1152 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1184 : Interval gbAtlas 6 1184 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1216 : Interval gbAtlas 6 1216 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1248 : Interval gbAtlas 6 1248 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1280 : Interval gbAtlas 6 1280 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1312 : Interval gbAtlas 6 1312 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1344 : Interval gbAtlas 6 1344 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1376 : Interval gbAtlas 6 1376 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1408 : Interval gbAtlas 6 1408 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1440 : Interval gbAtlas 6 1440 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1472 : Interval gbAtlas 6 1472 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1504 : Interval gbAtlas 6 1504 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1536 : Interval gbAtlas 6 1536 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1568 : Interval gbAtlas 6 1568 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1600 : Interval gbAtlas 6 1600 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1632 : Interval gbAtlas 6 1632 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1664 : Interval gbAtlas 6 1664 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1696 : Interval gbAtlas 6 1696 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1728 : Interval gbAtlas 6 1728 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1760 : Interval gbAtlas 6 1760 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_1792 : Interval gbAtlas 6 1792 20 := block_range (n:=20) (by decide +kernel)
theorem allgb_6 : Interval gbAtlas 6 0 1812 := (concat (concat (concat (concat (concat bgb_6_0 (concat bgb_6_32 bgb_6_64)) (concat (concat bgb_6_96 bgb_6_128) (concat bgb_6_160 bgb_6_192))) (concat (concat bgb_6_224 (concat bgb_6_256 bgb_6_288)) (concat (concat bgb_6_320 bgb_6_352) (concat bgb_6_384 bgb_6_416)))) (concat (concat (concat bgb_6_448 (concat bgb_6_480 bgb_6_512)) (concat (concat bgb_6_544 bgb_6_576) (concat bgb_6_608 bgb_6_640))) (concat (concat bgb_6_672 (concat bgb_6_704 bgb_6_736)) (concat (concat bgb_6_768 bgb_6_800) (concat bgb_6_832 bgb_6_864))))) (concat (concat (concat (concat bgb_6_896 (concat bgb_6_928 bgb_6_960)) (concat (concat bgb_6_992 bgb_6_1024) (concat bgb_6_1056 bgb_6_1088))) (concat (concat bgb_6_1120 (concat bgb_6_1152 bgb_6_1184)) (concat (concat bgb_6_1216 bgb_6_1248) (concat bgb_6_1280 bgb_6_1312)))) (concat (concat (concat bgb_6_1344 (concat bgb_6_1376 bgb_6_1408)) (concat (concat bgb_6_1440 bgb_6_1472) (concat bgb_6_1504 bgb_6_1536))) (concat (concat (concat bgb_6_1568 bgb_6_1600) (concat bgb_6_1632 bgb_6_1664)) (concat (concat bgb_6_1696 bgb_6_1728) (concat bgb_6_1760 bgb_6_1792))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_7_0 : Interval gbAtlas 7 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_7_32 : Interval gbAtlas 7 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_7_64 : Interval gbAtlas 7 64 4 := block_range (n:=4) (by decide +kernel)
theorem allgb_7 : Interval gbAtlas 7 0 68 := (concat bgb_7_0 (concat bgb_7_32 bgb_7_64))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_8_0 : Interval gbAtlas 8 0 1 := block_range (n:=1) (by decide +kernel)
theorem allgb_8 : Interval gbAtlas 8 0 1 := bgb_8_0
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

theorem bounds0 (cert : Complete s0Atlas) : Lower true (roots s0Atlas) (target s0Atlas) 5 := by
  have ready : Ready s0Atlas (asRow s0Pos) (asRow s0Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 1 zero, 8, 10),(inputs.getD 2 zero, 32, 36),(inputs.getD 3 zero, 2, 10),(inputs.getD 4 zero, 2, 18),(inputs.getD 5 zero, 2, 34)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds1 (cert : Complete s1Atlas) : Lower true (roots s1Atlas) (target s1Atlas) 5 := by
  have ready : Ready s1Atlas (asRow s1Pos) (asRow s1Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 1, 9),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds2 (cert : Complete s2Atlas) : Lower true (roots s2Atlas) (target s2Atlas) 5 := by
  have ready : Ready s2Atlas (asRow s2Pos) (asRow s2Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 8, 9),(inputs.getD 1 zero, 8, 10),(inputs.getD 3 zero, 1, 9),(inputs.getD 4 zero, 2, 18),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds3 (cert : Complete s3Atlas) : Lower true (roots s3Atlas) (target s3Atlas) 5 := by
  have ready : Ready s3Atlas (asRow s3Pos) (asRow s3Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5),(inputs.getD 1 zero, 16, 18),(inputs.getD 2 zero, 1, 5),(inputs.getD 4 zero, 2, 18),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds4 (cert : Complete s4Atlas) : Lower true (roots s4Atlas) (target s4Atlas) 5 := by
  have ready : Ready s4Atlas (asRow s4Pos) (asRow s4Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5),(inputs.getD 1 zero, 8, 10),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 1, 9),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds5 (cert : Complete s5Atlas) : Lower true (roots s5Atlas) (target s5Atlas) 5 := by
  have ready : Ready s5Atlas (asRow s5Pos) (asRow s5Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5),(inputs.getD 1 zero, 8, 10),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 1, 9),(inputs.getD 4 zero, 2, 18)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem boundgb (cert : Complete gbAtlas) (ss : ∀ v : Fin 6, Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD v.val zero)) SB) : Lower true (roots gbAtlas) (target gbAtlas) 9 := by
  have ready : Ready gbAtlas (asRow gbPos) (asRow gbNeg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ _; exact ss ⟨min ((tip gbAtlas k i % 8)-1) 5,by omega⟩
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5),(inputs.getD 1 zero, 8, 10),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 1, 9),(inputs.getD 4 zero, 2, 18),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
def fullRoots : List Sig := [inputs.getD 0 zero,inputs.getD 1 zero,inputs.getD 6 zero,inputs.getD 2 zero,inputs.getD 3 zero,inputs.getD 4 zero,inputs.getD 5 zero]
def fullWord : Sig := ((((((((((13407 * 1000000000000000 + 807929942593867) * 1000000000000000 + 322206964782709) * 1000000000000000 + 853928810754836) * 1000000000000000 + 167126684776463) * 1000000000000000 + 699237869904016) * 1000000000000000 + 677325178478728) * 1000000000000000 + 171104313112517) * 1000000000000000 + 34452258373096) * 1000000000000000 + 992696249267548) * 1000000000000000 + 609637843267232)
theorem fullBound (certs0 : Complete s0Atlas) (certs1 : Complete s1Atlas) (certs2 : Complete s2Atlas) (certs3 : Complete s3Atlas) (certs4 : Complete s4Atlas) (certs5 : Complete s5Atlas) (certgb : Complete gbAtlas) : Lower true fullRoots fullWord 10 := by
  have s0 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 0 zero)) SB :=
    slice_correct (ms:=fixRows 1 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds0 certs0)
  have s1 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 1 zero)) SB :=
    slice_correct (ms:=fixRows 18 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds1 certs1)
  have s2 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 2 zero)) SB :=
    slice_correct (ms:=fixRows 4 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds2 certs2)
  have s3 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 3 zero)) SB :=
    slice_correct (ms:=fixRows 8 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds3 certs3)
  have s4 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 4 zero)) SB :=
    slice_correct (ms:=fixRows 16 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds4 certs4)
  have s5 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 5 zero)) SB :=
    slice_correct (ms:=fixRows 32 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds5 certs5)
  have allCuts : ∀ v : Fin 6, Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD v.val zero)) SB := by
    intro v
    fin_cases v
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · exact s5
  have low := boundgb certgb allCuts
  have lift := lift_ok (u:=true) (ms:=fixRows 64 0) (raw:=fullRoots) (T:=fullWord) (xs:=[(inputs.getD 6 zero,16,80)]) (by decide +kernel) (proper_of _ (by decide +kernel)) (proper_of _ (by decide +kernel)) low
  have hc : ((([(inputs.getD 6 zero,16,80)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card) = 1 := by decide +kernel
  rw [hc] at lift
  exact lift
def posted (x : Fin 7 → Bool) := decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i + 1) 0) false = true)
def sample7 (r : Row) (i : Fin 7) := bit r (fullRoots.getD i.val zero)
theorem table7 : ∀ r, posted (sample7 r) = bit r fullWord := by decide +kernel
theorem raw7 : List.ofFn (fun i : Fin 7 => fullRoots.getD i.val zero) = fullRoots := by decide +kernel
theorem eval7 (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = posted x) : (execute gs fullRoots).getD o zero=fullWord := by
  apply bit_ext
  intro r
  have e : List.ofFn (sample7 r) = fullRoots.map (bit r) := by rw [←raw7,List.map_ofFn]; rfl
  rw [←bRead,exeBits gs r fullRoots (fun g hg => (legal g hg).1),←e]
  exact (h (sample7 r)).trans (table7 r)
theorem binaryLower (low : Lower true fullRoots fullWord 10)
    (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x)=posted x) : 10 ≤ gs.countP (fun g => !isNot g) := by
  have pg : proper fullWord := proper_of _ (by decide +kernel)
  have out := getRep (u:=true) (execute gs fullRoots) o
  rw [eval7 gs o legal h] at out
  unfold PEqualNP.Outside.L_meta_119506.SmallBody.Model.Repr at out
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

def mono : List Gate := [⟨.and,[0,6]⟩,⟨.or,[1,2]⟩,⟨.or,[5,6]⟩,⟨.and,[8,9]⟩,⟨.and,[1,4]⟩,⟨.or,[0,6]⟩,⟨.or,[3,4]⟩,⟨.and,[12,13]⟩,⟨.or,[7,10]⟩,⟨.or,[15,11]⟩,⟨.or,[16,14]⟩]
theorem monoShape : ∀ g ∈ mono, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2 := by simp [mono]
theorem monoEval : ∀ x, Circuit.eval ⟨mono,17⟩ (List.ofFn x)=posted x := by decide +kernel
theorem solve (low : Lower true fullRoots fullWord 10) : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gs o legal _ correct
  by_cases clean : ∀ g ∈ gs, g.op ≠ GateOp.not
  · refine ⟨gs,o,?_,Nat.le_refl _,correct⟩
    intro g hg
    obtain ⟨op,len⟩ := legal g hg
    exact ⟨op.elim Or.inl (fun h => Or.inr (h.resolve_right (clean g hg))),len⟩
  · push Not at clean
    obtain ⟨a,ha,hop⟩ := clean
    have lo := binaryLower low gs o (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using legal) correct
    have less : gs.countP (fun g => !isNot g) < gs.length := by
      by_contra! bad
      have e := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length bad) a ha
      simp [isNot,hop] at e
    exact ⟨mono,17,monoShape,by change 11 ≤ gs.length; omega,monoEval⟩
end PEqualNP.Outside.L_meta_119506.SmallBody

namespace PEqualNP.Outside.L_meta_119506.SmallResult

open PEqualNP.Outside.L_meta_119506.SmallBody in

theorem noSavings : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i + 1) 0) false = true) :=
  solve (fullBound alls0 alls1 alls2 alls3 alls4 alls5 allgb)

end PEqualNP.Outside.L_meta_119506.SmallResult

namespace PEqualNP.Outside.L_meta_119506.TwinLift

open PEqualNP.CircuitLowerBounds

def stepG (ws : List Bool) (g : Gate) : List Bool :=
  ws ++ [g.op.eval (g.inputs.map (fun i => ws.getD i false))]

def rewire (r : Nat → Nat) (g : Gate) : Gate := ⟨g.op, g.inputs.map r⟩

theorem foldSim (r : Nat → Nat) (hf : ∀ i, i < 7 → r i < 9)
    (hi : ∀ i, 7 ≤ i → r i = i + 2) (gs : List Gate) (xs ys : List Bool)
    (hlen : ys.length = xs.length + 2) (hmin : 7 ≤ xs.length)
    (hxs : ∀ i, ys.getD (r i) false = xs.getD i false) :
    ∀ i, ((gs.map (rewire r)).foldl stepG ys).getD (r i) false =
      (gs.foldl stepG xs).getD i false := by
  induction gs generalizing xs ys with
  | nil => exact hxs
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hg : (rewire r g).op.eval ((rewire r g).inputs.map (fun j => ys.getD j false)) =
        g.op.eval (g.inputs.map fun i => xs.getD i false) := by
      simp only [rewire, List.map_map, Function.comp_def, hxs]
    apply ih
    · simp [stepG, hlen, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp [stepG]; omega
    · intro i
      unfold stepG
      rw [hg]
      by_cases hx : i < xs.length
      · have hy : r i < ys.length := by
          by_cases he : i < 7
          · have := hf i he
            omega
          · rw [hi i (by omega)]
            omega
        rw [List.getD_append _ _ _ _ hy, List.getD_append _ _ _ _ hx, hxs]
      · have he := hi i (by omega)
        rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
        congr 1
        omega

def ren (i : Nat) : Nat := if i < 7 then ([8, 2, 3, 4, 6, 5, 7] : List ℕ).getD i 0 else i + 2

def merged (x : Fin 8 → Bool) : Fin 7 → Bool := ![x 0 || x 1, x 2, x 3, x 4, x 6, x 5, x 7]

def firstGate : Gate := ⟨.or, [0, 1]⟩

theorem renSmall (i : Nat) (hi : i < 7) : ren i < 9 := by
  interval_cases i <;> decide

theorem renBig (i : Nat) (hi : 7 ≤ i) : ren i = i + 2 := by simp [ren, Nat.not_lt.mpr hi]

theorem initMap (x : Fin 8 → Bool) (i : Nat) :
    (stepG (List.ofFn x) firstGate).getD (ren i) false = (List.ofFn (merged x)).getD i false := by
  by_cases h : i < 7
  · interval_cases i <;> simp [stepG, firstGate, GateOp.eval, ren, merged, List.ofFn_succ, List.getD]
  · have he : 7 ≤ i := by omega
    rw [renBig _ he, List.getD_eq_default _ _ (by simp [stepG]; omega),
      List.getD_eq_default _ _ (by simp; omega)]

theorem evalLift (gs : List Gate) (out : Nat) (x : Fin 8 → Bool) :
    Circuit.eval ⟨firstGate :: gs.map (rewire ren), ren out⟩ (List.ofFn x) =
      Circuit.eval ⟨gs, out⟩ (List.ofFn (merged x)) := by
  apply foldSim ren renSmall renBig gs (List.ofFn (merged x)) (stepG (List.ofFn x) firstGate)
  · simp [stepG]
  · simp
  · exact initMap x

theorem basisLift (gs : List Gate)
    (hs : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ firstGate :: gs.map (rewire ren), (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  rintro g (hg : g ∈ _)
  rcases List.mem_cons.1 hg with rfl | h
  · exact ⟨Or.inr rfl, by decide⟩
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.1 h
    simpa [rewire] using hs v hv

end PEqualNP.Outside.L_meta_119506.TwinLift

namespace PEqualNP.Outside.L_meta_119506.Elim
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def negOp : GateOp → Bool
  | .not => true
  | _ => false

def negGate (g : Gate) : Bool := negOp g.op

def oneNeg (gs : List Gate) : Prop :=
  ∀ i j : Fin gs.length, (gs.get i).op = .not → (gs.get j).op = .not → i = j

theorem negGate_iff (g : Gate) : negGate g = true ↔ g.op = .not := by
  rcases g with ⟨o,is⟩
  cases o <;> simp [negGate,negOp]

theorem pairwise_count (gs : List Gate) :
    gs.Pairwise (fun a b => negGate a = true → negGate b ≠ true) ↔ gs.countP negGate ≤ 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.pairwise_cons,ih,List.countP_cons]
    by_cases h : negGate g = true
    · simp only [h,true_implies,if_true]
      rw [← List.countP_eq_zero]
      omega
    · simp [h]

theorem oneNeg_count (gs : List Gate) : oneNeg gs ↔ gs.countP negGate ≤ 1 := by
  rw [← pairwise_count,List.pairwise_iff_get]
  constructor
  · intro h i j hij hi hj
    exact (ne_of_lt hij) (h i j ((negGate_iff _).1 hi) ((negGate_iff _).1 hj))
  · intro h i j hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h i j hlt ((negGate_iff _).2 hi) ((negGate_iff _).2 hj)
    · exact h j i hlt ((negGate_iff _).2 hj) ((negGate_iff _).2 hi)

theorem simplify_op (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op = op := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; rfl)
  · simp at hg
  · simp at hg

theorem simplify_neg (o : GateOp) (m : ℕ) (ins : List Stat) :
    (simplify o m ins).1.toList.countP negGate ≤ (if negOp o then 1 else 0) := by
  cases h : (simplify o m ins).1 with
  | none => simp
  | some g =>
    have hop := simplify_op o m ins g (by rw [h]; rfl)
    simp [List.countP_cons,negGate,hop]

theorem elim_neg (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    (elim n gs acc).2.countP negGate ≤ acc.2.countP negGate + gs.countP negGate := by
  induction gs generalizing acc with
  | nil => simp [elim]
  | cons g gs ih =>
    rw [elim_cons,List.countP_cons]
    apply (ih (elimStep n acc g)).trans
    simp only [elimStep,List.countP_append,negGate]
    have hs := simplify_neg g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
    change (acc.2.countP negGate + (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList.countP negGate) + gs.countP negGate ≤
      acc.2.countP negGate + (gs.countP negGate + if negOp g.op then 1 else 0)
    omega

theorem norm_neg (gs : List Gate) : (gs.map normGate).countP negGate = gs.countP negGate := by
  have e : negGate ∘ normGate = negGate := by
    funext g
    rcases g with ⟨op,i⟩
    cases op <;> rfl
  rw [List.countP_map,e]

theorem gate_elim_one_not (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (C : Circuit) (ok : FanInTwo C) (one : oneNeg C.gates)
    (hev : ∀ x : Fin (n+1) → Bool, C.eval (List.ofFn x) = f x) :
    ∃ D : Circuit, FanInTwo D ∧ oneNeg D.gates ∧ D.gates.length + 1 ≤ C.gates.length ∧
      ∀ y : Fin n → Bool, D.eval (List.ofFn y) = f (Fin.snoc y b) := by
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ C.gates.length := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    have hneg : acc.2.countP negGate ≤ C.gates.countP negGate := by
      have h := elim_neg n gs (initStats n b, [])
      simpa only [hacc,hgs,List.countP_nil,Nat.zero_add,norm_neg] using h
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), (oneNeg_count _).2 (hneg.trans ((oneNeg_count _).1 one)), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.Outside.L_meta_119506.Elim

namespace PEqualNP.Outside.L_meta_119506.Permute
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity TwinLift

def reorder (y : Fin 8 → Bool) : Fin 8 → Bool := ![y 0, y 7, y 1, y 2, y 3, y 5, y 4, y 6]
def perm (i : ℕ) : ℕ := if i < 8 then ([0, 7, 1, 2, 3, 5, 4, 6] : List ℕ).getD i 0 else i

theorem permSmall (i : ℕ) (h : i < 8) : perm i < 8 := by interval_cases i <;> decide

theorem permBig (i : ℕ) (h : 8 ≤ i) : perm i = i := by simp [perm, Nat.not_lt.mpr h]

theorem sim (gs : List Gate) (xs ys : List Bool) (hlen : ys.length = xs.length)
    (hmin : 8 ≤ xs.length) (hxs : ∀ i, ys.getD (perm i) false = xs.getD i false) :
    ∀ i, ((gs.map (rewire perm)).foldl stepG ys).getD (perm i) false =
      (gs.foldl stepG xs).getD i false := by
  induction gs generalizing xs ys with
  | nil => exact hxs
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hg : (rewire perm g).op.eval ((rewire perm g).inputs.map (fun j => ys.getD j false)) =
        g.op.eval (g.inputs.map fun i => xs.getD i false) := by
      simp only [rewire, List.map_map, Function.comp_def, hxs]
    apply ih
    · simp [stepG, hlen]
    · simp [stepG]; omega
    · intro i
      unfold stepG
      rw [hg]
      by_cases hx : i < xs.length
      · have hy : perm i < ys.length := by
          by_cases he : i < 8
          · have := permSmall i he
            omega
          · rw [permBig i (by omega)]
            omega
        rw [List.getD_append _ _ _ _ hy, List.getD_append _ _ _ _ hx, hxs]
      · have he := permBig i (by omega)
        rw [he, List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hlen]

def circuit (gs : List Gate) (o : ℕ) : Circuit := ⟨gs.map (rewire perm), perm o⟩

theorem eval (gs : List Gate) (o : ℕ) (y : Fin 8 → Bool) :
    (circuit gs o).eval (List.ofFn y) = Circuit.eval ⟨gs,o⟩ (List.ofFn (reorder y)) := by
  apply sim gs (List.ofFn (reorder y)) (List.ofFn y) (by simp) (by simp)
  intro i
  by_cases h : i < 8
  · interval_cases i <;> simp [perm, reorder, List.ofFn_succ, List.getD]
  · rw [permBig _ (by omega), List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h),
      List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h)]

theorem ok (gs : List Gate) (o : ℕ) (legal : FanInTwo ⟨gs,o⟩) :
    FanInTwo (circuit gs o) := by
  rintro g hg
  obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hg
  simpa [rewire] using legal v hv

theorem one (gs : List Gate) (o : ℕ) (h : Elim.oneNeg gs) :
    Elim.oneNeg (circuit gs o).gates := by
  apply (Elim.oneNeg_count _).2
  change (gs.map (rewire perm)).countP Elim.negGate ≤ 1
  rw [List.countP_map]
  exact (Elim.oneNeg_count _).1 h

end PEqualNP.Outside.L_meta_119506.Permute

namespace PEqualNP.Outside.L_meta_119506.Target

def edge {n : ℕ} (es : List ℕ) (x : Fin n → Bool) := decide (∃ i < es.length / 2,
    (List.ofFn x).getD (es.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (es.getD (2 * i + 1) 0) false = true)
def graph7 : (Fin 7 → Bool) → Bool := edge [0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6]
def graph8 : (Fin 8 → Bool) → Bool := edge [0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7]
def standard (x : Fin 8 → Bool) : Bool := graph8 (Permute.reorder x)

theorem dep : ∃ x : Fin 8 → Bool, standard (Function.update x (Fin.last 7) (!x (Fin.last 7))) ≠ standard x :=
  ⟨fun i => decide (i = 3), by decide +kernel⟩

theorem nonconst : ∃ y y' : Fin 7 → Bool,
    standard (Fin.snoc y false) ≠ standard (Fin.snoc y' false) :=
  ⟨fun _ => false, fun i => decide (i = 0 ∨ i = 3), by decide +kernel⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem restrict_correct : ∀ x : Fin 7 → Bool, standard (Fin.snoc x false) = graph7 x := by
  intro x
  have eq : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6] := by funext i; fin_cases i <;> rfl
  suffices h : ∀ a b c d e u v : Bool, standard (Fin.snoc ![a,b,c,d,e,u,v] false) = graph7 ![a,b,c,d,e,u,v] by
    conv_lhs => rw [eq]
    conv_rhs => rw [eq]
    exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem lift_correct : ∀ x : Fin 8 → Bool, graph7 (TwinLift.merged x) = graph8 x := by
  intro x
  have eq : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] := by funext i; fin_cases i <;> rfl
  suffices h : ∀ a b c d e u v w : Bool,
      graph7 (TwinLift.merged ![a,b,c,d,e,u,v,w]) = graph8 ![a,b,c,d,e,u,v,w] by
    conv_lhs => rw [eq]
    conv_rhs => rw [eq]
    exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
  decide +kernel
end PEqualNP.Outside.L_meta_119506.Target

open PEqualNP.Outside.L_meta_119506 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_119506 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gs o legal one computes
  have valid : FanInTwo ⟨gs,o⟩ := by
    intro g hg
    obtain ⟨op, len⟩ := legal g hg
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using op,len⟩
  obtain ⟨D, okD, oneD, saving, evalD⟩ := Elim.gate_elim_one_not 7 Target.standard false
    Target.dep Target.nonconst (Permute.circuit gs o) (Permute.ok gs o valid) (Permute.one gs o one)
    (fun y => (Permute.eval gs o y).trans (computes (Permute.reorder y)))
  have opsD : ∀ g ∈ D.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨op,len⟩ := okD g hg
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using op,len⟩
  obtain ⟨M, j, basis, short, good⟩ := SmallResult.noSavings D.gates D.output opsD oneD
    (fun x => (evalD x).trans (Target.restrict_correct x))
  refine ⟨TwinLift.firstGate :: M.map (TwinLift.rewire TwinLift.ren), TwinLift.ren j,
    TwinLift.basisLift _ basis, ?_, ?_⟩
  · simp only [Permute.circuit, List.length_map] at saving
    simp only [List.length_cons, List.length_map]
    omega
  · intro x
    exact (TwinLift.evalLift _ _ x).trans ((good (TwinLift.merged x)).trans (Target.lift_correct x))
