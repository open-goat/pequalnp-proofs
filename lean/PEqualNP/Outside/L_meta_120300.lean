import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120300.SmallBody.Model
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

end PEqualNP.Outside.L_meta_120300.SmallBody.Model

namespace PEqualNP.Outside.L_meta_120300.SmallBody
open PEqualNP.Outside.L_meta_120300.SmallBody.Model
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

def SBf (j : Nat) : Nat := [4, 6, 6, 6, 6, 7].getD j 0

def tips (raw : List Sig) (v : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let b := v % 256
    (b/36,raw.getD (b/6 % 6) zero,raw.getD (b % 6) zero)::tips raw (v >>> 8) n

def deadTest (raw : List Sig) (ws : List Sig) (k hint : Nat) : Bool :=
  let j := min ((hint % 8)-1) 5
  let d := neg (raw.getD j zero)
  let cs := tips raw (hint >>> 6) (hint/8 % 8)
  (makePool true d raw cs).any (fun pool => poolCut true d (SBf j) k cs.length pool ws)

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
      Slice true (roots g) (target g) (neg ((roots g).getD (min ((tip g k i % 8)-1) 5) zero)) (SBf (min ((tip g k i % 8)-1) 5))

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

end PEqualNP.Outside.L_meta_120300.SmallBody

namespace PEqualNP.Outside.L_meta_120300.SmallBody
open PEqualNP.Outside.L_meta_120300.SmallBody.Model
def s0K3 : Nat → Nat
  | 0 => 0xf
  | _ => 0
def s0N (k : Nat) : Nat :=
  match k with
  | 3 => 1
  | _ => 0
def s0R (k i : Nat) : Nat :=
  match k with
  | 3 => packedAt s0K3 (i*4) 4
  | _ => 0
def s0I (k h : Nat) : Nat :=
  match k with
  | 3 => packedAt s0K3 (5+((h/1+packedAt s0K3 (4+(h % 1)*1) 1) % 2)*1) 1
  | _ => 0
def s0Pos : Nat → Bits
  | 1 => (((5 * 1000000000000000 + 708990770823839) * 1000000000000000 + 524233143873172) * 1000000000000000 + 678144977531807)
  | 2 => (((5 * 1000000000000000 + 708990770823839) * 1000000000000000 + 524233143875488) * 1000000000000000 + 756534303292659)
  | 3 => 0xebfc1f3fe03f8f1c
  | 4 => 0xf3ffe03fffc00fe0
  | _ => 0
def s0Neg : Nat → Bits
  | 1 => (((5 * 1000000000000000 + 708990770823839) * 1000000000000000 + 524233143863989) * 1000000000000000 + 988137819062661)
  | 2 => 0x2089010908912432
  | 3 => 0x150b506a42a52e18
  | 4 => 0xe221ab493064bc0
  | _ => 0
def s0Atlas : Atlas := ⟨3,rawDecor 30 s0Pos s0Neg, ((((((((((13247 * 1000000000000000 + 575422812141023) * 1000000000000000 + 538713689200620) * 1000000000000000 + 43143615765638) * 1000000000000000 + 421256042976432) * 1000000000000000 + 157434512673774) * 1000000000000000 + 270260061136068) * 1000000000000000 + 175206076388019) * 1000000000000000 + 941415706022079) * 1000000000000000 + 520895187850870) * 1000000000000000 + 664168280739008), s0N, s0R, (fun _ _ => 0), s0I⟩
end PEqualNP.Outside.L_meta_120300.SmallBody
namespace PEqualNP.Outside.L_meta_120300.SmallBody
open PEqualNP.Outside.L_meta_120300.SmallBody.Model
def s1K5 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s1K4 : Nat → Nat
  | 0 => (((((((((14709679169088 * 1000000000000000 + 956296774145636) * 1000000000000000 + 873930789578209) * 1000000000000000 + 987440795132570) * 1000000000000000 + 614243646093010) * 1000000000000000 + 931409761077570) * 1000000000000000 + 901052612783514) * 1000000000000000 + 69541038206165) * 1000000000000000 + 203834885457419) * 1000000000000000 + 629878740839456)
  | _ => 0
def s1K3 : Nat → Nat
  | 0 => (((((((((((((((61 * 1000000000000000 + 679207120680086) * 1000000000000000 + 649025022061346) * 1000000000000000 + 132159607436897) * 1000000000000000 + 57263569554736) * 1000000000000000 + 170200761117664) * 1000000000000000 + 315588191384037) * 1000000000000000 + 422151285372693) * 1000000000000000 + 437621768229408) * 1000000000000000 + 787210565564581) * 1000000000000000 + 185626034641760) * 1000000000000000 + 631584107636288) * 1000000000000000 + 303491670367594) * 1000000000000000 + 99119337551457) * 1000000000000000 + 759485367037959) * 1000000000000000 + 268608532366368)
  | _ => 0
def s1K2 : Nat → Nat
  | 0 => (((4115774 * 1000000000000000 + 361336345879424) * 1000000000000000 + 699656442321349) * 1000000000000000 + 62648117936450)
  | _ => 0
def s1N (k : Nat) : Nat :=
  match k with
  | 5 => 1
  | 4 => 17
  | 3 => 21
  | 2 => 4
  | _ => 0
def s1R (k i : Nat) : Nat :=
  match k with
  | 5 => packedAt s1K5 (i*5) 5
  | 4 => packedAt s1K4 (i*16) 16
  | 3 => packedAt s1K3 (i*27) 27
  | 2 => packedAt s1K2 (i*38) 38
  | _ => 0
def s1I (k h : Nat) : Nat :=
  match k with
  | 5 => packedAt s1K5 (6+((h/1+packedAt s1K5 (5+(h % 1)*1) 1) % 2)*1) 1
  | 4 => packedAt s1K4 (302+((h/5+packedAt s1K4 (272+(h % 5)*6) 6) % 34)*6) 6
  | 3 => packedAt s1K3 (602+((h/7+packedAt s1K3 (567+(h % 7)*5) 5) % 26)*6) 6
  | 2 => packedAt s1K2 (155+((h/1+packedAt s1K2 (152+(h % 1)*3) 3) % 6)*3) 3
  | _ => 0
def s1Pos : Nat → Bits
  | 0 => (((5 * 1000000000000000 + 708990451768880) * 1000000000000000 + 232798838346854) * 1000000000000000 + 791395883086463)
  | 2 => (((5 * 1000000000000000 + 362654080091001) * 1000000000000000 + 930064024576853) * 1000000000000000 + 192414174465427)
  | 3 => (((5 * 1000000000000000 + 697862174966910) * 1000000000000000 + 138015064991603) * 1000000000000000 + 631928097476124)
  | 4 => ((21778071401 * 1000000000000000 + 820326762641281) * 1000000000000000 + 796750574489568)
  | 5 => (((5 * 1000000000000000 + 708968992752356) * 1000000000000000 + 594075002536034) * 1000000000000000 + 89517528903680)
  | _ => 0
def s1Neg : Nat → Bits
  | 0 => ((356812263460154 * 1000000000000000 + 965417673404610) * 1000000000000000 + 301871400161317)
  | 2 => ((826723542266115 * 1000000000000000 + 376966402520058) * 1000000000000000 + 328533151597714)
  | 3 => (((1 * 1000000000000000 + 498915335897718) * 1000000000000000 + 359260724981247) * 1000000000000000 + 972336894840344)
  | 4 => ((229031992636480 * 1000000000000000 + 694252836032528) * 1000000000000000 + 842418575510336)
  | 5 => (((3 * 1000000000000000 + 131006429245052) * 1000000000000000 + 38278403607112) * 1000000000000000 + 616982414876672)
  | _ => 0
def s1Atlas : Atlas := ⟨5,rawDecor 61 s1Pos s1Neg, ((((((((((13144 * 1000000000000000 + 845552087630845) * 1000000000000000 + 827185062396619) * 1000000000000000 + 334371191948674) * 1000000000000000 + 385432887471103) * 1000000000000000 + 914130966937882) * 1000000000000000 + 462920057189290) * 1000000000000000 + 649083845332871) * 1000000000000000 + 113853635374342) * 1000000000000000 + 956594680404752) * 1000000000000000 + 310045083609760), s1N, s1R, (fun _ _ => 0), s1I⟩
end PEqualNP.Outside.L_meta_120300.SmallBody
namespace PEqualNP.Outside.L_meta_120300.SmallBody
open PEqualNP.Outside.L_meta_120300.SmallBody.Model
def s2K5 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s2K4 : Nat → Nat
  | 0 => ((((((((19416812422 * 1000000000000000 + 785538208384870) * 1000000000000000 + 493399618617576) * 1000000000000000 + 696280462870137) * 1000000000000000 + 648534455873189) * 1000000000000000 + 351160783632097) * 1000000000000000 + 328354404882749) * 1000000000000000 + 170865085106210) * 1000000000000000 + 449524830297136)
  | _ => 0
def s2K3 : Nat → Nat
  | 0 => (((((((((((((((49046 * 1000000000000000 + 290266928394200) * 1000000000000000 + 635811373971600) * 1000000000000000 + 814780838400181) * 1000000000000000 + 128634214730542) * 1000000000000000 + 972882018178783) * 1000000000000000 + 543171517240238) * 1000000000000000 + 601513308834258) * 1000000000000000 + 742668876790513) * 1000000000000000 + 386191190438515) * 1000000000000000 + 886698865781175) * 1000000000000000 + 590478710592264) * 1000000000000000 + 206459697544002) * 1000000000000000 + 522479784041403) * 1000000000000000 + 295456624445287) * 1000000000000000 + 514963558351920)
  | _ => 0
def s2K2 : Nat → Nat
  | 0 => (((48506 * 1000000000000000 + 559293774198494) * 1000000000000000 + 915578550464746) * 1000000000000000 + 822706364760387)
  | _ => 0
def s2N (k : Nat) : Nat :=
  match k with
  | 5 => 1
  | 4 => 17
  | 3 => 21
  | 2 => 4
  | _ => 0
def s2R (k i : Nat) : Nat :=
  match k with
  | 5 => packedAt s2K5 (i*5) 5
  | 4 => packedAt s2K4 (i*16) 16
  | 3 => packedAt s2K3 (i*27) 27
  | 2 => packedAt s2K2 (i*38) 38
  | _ => 0
def s2I (k h : Nat) : Nat :=
  match k with
  | 5 => packedAt s2K5 (6+((h/1+packedAt s2K5 (5+(h % 1)*1) 1) % 2)*1) 1
  | 4 => packedAt s2K4 (297+((h/5+packedAt s2K4 (272+(h % 5)*5) 5) % 27)*6) 6
  | 3 => packedAt s2K3 (602+((h/7+packedAt s2K3 (567+(h % 7)*5) 5) % 28)*6) 6
  | 2 => packedAt s2K2 (155+((h/1+packedAt s2K2 (152+(h % 1)*3) 3) % 5)*3) 3
  | _ => 0
def s2Pos : Nat → Bits
  | 0 => (((3 * 1000000000000000 + 32901027985367) * 1000000000000000 + 162133316062225) * 1000000000000000 + 653594171700175)
  | 1 => (((5 * 1000000000000000 + 541060041599985) * 1000000000000000 + 793765340035233) * 1000000000000000 + 791052832525619)
  | 3 => (((5 * 1000000000000000 + 697862174969425) * 1000000000000000 + 156805950855301) * 1000000000000000 + 581595032653372)
  | 4 => ((21778068886 * 1000000000000000 + 801535876777583) * 1000000000000000 + 847083639312320)
  | 5 => (((5 * 1000000000000000 + 708968992752356) * 1000000000000000 + 594075002536034) * 1000000000000000 + 89517528903680)
  | _ => 0
def s2Neg : Nat → Bits
  | 0 => (((2 * 1000000000000000 + 854495725694289) * 1000000000000000 + 218356273657263) * 1000000000000000 + 966633993441349)
  | 1 => ((403009383424666 * 1000000000000000 + 428782976250902) * 1000000000000000 + 434437151671570)
  | 3 => ((739116530755281 * 1000000000000000 + 291928908177736) * 1000000000000000 + 796110473824808)
  | 4 => (((2 * 1000000000000000 + 616785197243786) * 1000000000000000 + 487771508202571) * 1000000000000000 + 972860245184384)
  | 5 => (((1 * 1000000000000000 + 569954265385235) * 1000000000000000 + 657944142053911) * 1000000000000000 + 236599944830976)
  | _ => 0
def s2Atlas : Atlas := ⟨5,rawDecor 59 s2Pos s2Neg, ((((((((((12500 * 1000000000000000 + 41945580724742) * 1000000000000000 + 49881776945944) * 1000000000000000 + 444279260261262) * 1000000000000000 + 485886166881731) * 1000000000000000 + 965049187300366) * 1000000000000000 + 702380197253028) * 1000000000000000 + 491730683474550) * 1000000000000000 + 918820631835087) * 1000000000000000 + 902837036258655) * 1000000000000000 + 902212649840264), s2N, s2R, (fun _ _ => 0), s2I⟩
end PEqualNP.Outside.L_meta_120300.SmallBody
namespace PEqualNP.Outside.L_meta_120300.SmallBody
open PEqualNP.Outside.L_meta_120300.SmallBody.Model
def s3K5 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s3K4 : Nat → Nat
  | 0 => ((((((8749013328 * 1000000000000000 + 757243331807123) * 1000000000000000 + 580981989071695) * 1000000000000000 + 439216257928861) * 1000000000000000 + 187132313376447) * 1000000000000000 + 73816154496997) * 1000000000000000 + 166888188427328)
  | _ => 0
def s3K3 : Nat → Nat
  | 0 => ((((((((((((35644209680 * 1000000000000000 + 529276822599960) * 1000000000000000 + 977041027903166) * 1000000000000000 + 393093705239938) * 1000000000000000 + 794254344229182) * 1000000000000000 + 252250025338778) * 1000000000000000 + 603993740631868) * 1000000000000000 + 635460272701976) * 1000000000000000 + 292558043975841) * 1000000000000000 + 981963544313467) * 1000000000000000 + 530500590205433) * 1000000000000000 + 542308819582037) * 1000000000000000 + 29056702366784)
  | _ => 0
def s3K2 : Nat → Nat
  | 0 => (((23959130 * 1000000000000000 + 689726253121551) * 1000000000000000 + 778204734295072) * 1000000000000000 + 834566610011200)
  | _ => 0
def s3N (k : Nat) : Nat :=
  match k with
  | 5 => 1
  | 4 => 13
  | 3 => 16
  | 2 => 4
  | _ => 0
def s3R (k i : Nat) : Nat :=
  match k with
  | 5 => packedAt s3K5 (i*5) 5
  | 4 => packedAt s3K4 (i*16) 16
  | 3 => packedAt s3K3 (i*27) 27
  | 2 => packedAt s3K2 (i*38) 38
  | _ => 0
def s3I (k h : Nat) : Nat :=
  match k with
  | 5 => packedAt s3K5 (6+((h/1+packedAt s3K5 (5+(h % 1)*1) 1) % 2)*1) 1
  | 4 => packedAt s3K4 (228+((h/4+packedAt s3K4 (208+(h % 4)*5) 5) % 24)*5) 5
  | 3 => packedAt s3K3 (462+((h/5+packedAt s3K3 (432+(h % 5)*6) 6) % 36)*5) 5
  | 2 => packedAt s3K2 (155+((h/1+packedAt s3K2 (152+(h % 1)*3) 3) % 7)*3) 3
  | _ => 0
def s3Pos : Nat → Bits
  | 0 => (((5 * 1000000000000000 + 704112472803507) * 1000000000000000 + 566877938749526) * 1000000000000000 + 344842066325967)
  | 1 => (((3 * 1000000000000000 + 32286456100816) * 1000000000000000 + 456494415837529) * 1000000000000000 + 126243454896435)
  | 2 => ((178319189582104 * 1000000000000000 + 270519588654006) * 1000000000000000 + 760222361882172)
  | 4 => (((5 * 1000000000000000 + 530585149517941) * 1000000000000000 + 178248685601798) * 1000000000000000 + 440204784897984)
  | 5 => (((5 * 1000000000000000 + 708990430541472) * 1000000000000000 + 603913650434048) * 1000000000000000 + 48852711239680)
  | _ => 0
def s3Neg : Nat → Bits
  | 0 => (((2 * 1000000000000000 + 860070582347972) * 1000000000000000 + 611838715145859) * 1000000000000000 + 440164412067909)
  | 1 => (((1 * 1000000000000000 + 172371288494610) * 1000000000000000 + 614437295514851) * 1000000000000000 + 426791928187154)
  | 2 => (((1 * 1000000000000000 + 449570941900663) * 1000000000000000 + 349024154032971) * 1000000000000000 + 409265595154984)
  | 4 => ((450603532372478 * 1000000000000000 + 194599997316025) * 1000000000000000 + 500949390560640)
  | 5 => (((2 * 1000000000000000 + 278054513566515) * 1000000000000000 + 58458847214482) * 1000000000000000 + 759194287005696)
  | _ => 0
def s3Atlas : Atlas := ⟨5,rawDecor 55 s3Pos s3Neg, ((((((((((13144 * 1000000000000000 + 896898607798031) * 1000000000000000 + 984029779564553) * 1000000000000000 + 632489261437810) * 1000000000000000 + 733808535416944) * 1000000000000000 + 404483514562189) * 1000000000000000 + 755548011281085) * 1000000000000000 + 457505270989680) * 1000000000000000 + 212852153283555) * 1000000000000000 + 349430747902212) * 1000000000000000 + 199040216131816), s3N, s3R, (fun _ _ => 0), s3I⟩
end PEqualNP.Outside.L_meta_120300.SmallBody
namespace PEqualNP.Outside.L_meta_120300.SmallBody
open PEqualNP.Outside.L_meta_120300.SmallBody.Model
def s4K5 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s4K4 : Nat → Nat
  | 0 => ((((((10717749 * 1000000000000000 + 983412485596378) * 1000000000000000 + 233381782957321) * 1000000000000000 + 213223320002851) * 1000000000000000 + 393340791584330) * 1000000000000000 + 449848142757234) * 1000000000000000 + 955823251242048)
  | _ => 0
def s4K3 : Nat → Nat
  | 0 => (((((((((((38 * 1000000000000000 + 211079121800372) * 1000000000000000 + 343370313196487) * 1000000000000000 + 919786715056803) * 1000000000000000 + 664265542101485) * 1000000000000000 + 304399657097438) * 1000000000000000 + 427840824961809) * 1000000000000000 + 452987463647604) * 1000000000000000 + 349045257897157) * 1000000000000000 + 905626636424106) * 1000000000000000 + 684696342035573) * 1000000000000000 + 254862555923520)
  | _ => 0
def s4K2 : Nat → Nat
  | 0 => (((144422672 * 1000000000000000 + 395885482652155) * 1000000000000000 + 345982478671336) * 1000000000000000 + 524559971337280)
  | _ => 0
def s4N (k : Nat) : Nat :=
  match k with
  | 5 => 1
  | 4 => 13
  | 3 => 16
  | 2 => 4
  | _ => 0
def s4R (k i : Nat) : Nat :=
  match k with
  | 5 => packedAt s4K5 (i*5) 5
  | 4 => packedAt s4K4 (i*16) 16
  | 3 => packedAt s4K3 (i*27) 27
  | 2 => packedAt s4K2 (i*38) 38
  | _ => 0
def s4I (k h : Nat) : Nat :=
  match k with
  | 5 => packedAt s4K5 (6+((h/1+packedAt s4K5 (5+(h % 1)*1) 1) % 2)*1) 1
  | 4 => packedAt s4K4 (228+((h/4+packedAt s4K4 (208+(h % 4)*5) 5) % 22)*5) 5
  | 3 => packedAt s4K3 (457+((h/5+packedAt s4K3 (432+(h % 5)*5) 5) % 20)*5) 5
  | 2 => packedAt s4K2 (156+((h/1+packedAt s4K2 (152+(h % 1)*4) 4) % 10)*3) 3
  | _ => 0
def s4Pos : Nat → Bits
  | 0 => (((2 * 1000000000000000 + 849617087425662) * 1000000000000000 + 252899468404785) * 1000000000000000 + 258300971480271)
  | 1 => (((3 * 1000000000000000 + 32242900038331) * 1000000000000000 + 172728737814558) * 1000000000000000 + 589948765358899)
  | 2 => ((178362745644589 * 1000000000000000 + 554285266676977) * 1000000000000000 + 296517051419708)
  | 3 => (((5 * 1000000000000000 + 530585149517941) * 1000000000000000 + 178248685601798) * 1000000000000000 + 440204784897984)
  | 5 => (((5 * 1000000000000000 + 708990430541472) * 1000000000000000 + 603913650434048) * 1000000000000000 + 48852711239680)
  | _ => 0
def s4Neg : Nat → Bits
  | 0 => ((5575196933781 * 1000000000000000 + 219846534217567) * 1000000000000000 + 93729085362245)
  | 1 => ((724948806424146 * 1000000000000000 + 167312469922514) * 1000000000000000 + 776605806117138)
  | 2 => (((1 * 1000000000000000 + 897058758110288) * 1000000000000000 + 341596299452043) * 1000000000000000 + 609612920982568)
  | 3 => ((450657977500560 * 1000000000000000 + 675143031046002) * 1000000000000000 + 260155473071744)
  | 5 => (((2 * 1000000000000000 + 278021846492391) * 1000000000000000 + 555693208019856) * 1000000000000000 + 405582189682688)
  | _ => 0
def s4Atlas : Atlas := ⟨5,rawDecor 47 s4Pos s4Neg, ((((((((((12513 * 1000000000000000 + 135707807169913) * 1000000000000000 + 894061778183435) * 1000000000000000 + 574998985928600) * 1000000000000000 + 75587723256740) * 1000000000000000 + 551460655133837) * 1000000000000000 + 715189288240467) * 1000000000000000 + 881378191092056) * 1000000000000000 + 399940721802509) * 1000000000000000 + 638666050534339) * 1000000000000000 + 726424129728232), s4N, s4R, (fun _ _ => 0), s4I⟩
end PEqualNP.Outside.L_meta_120300.SmallBody
namespace PEqualNP.Outside.L_meta_120300.SmallBody
open PEqualNP.Outside.L_meta_120300.SmallBody.Model
def s5K6 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s5K5 : Nat → Nat
  | 0 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((23850562 * 1000000000000000 + 381770036761327) * 1000000000000000 + 474474028892490) * 1000000000000000 + 25919173085145) * 1000000000000000 + 845879396351420) * 1000000000000000 + 538105160715365) * 1000000000000000 + 870942500498908) * 1000000000000000 + 419932350487439) * 1000000000000000 + 419348003024705) * 1000000000000000 + 755649264934230) * 1000000000000000 + 319473023801469) * 1000000000000000 + 795422332812711) * 1000000000000000 + 843660762937851) * 1000000000000000 + 224763111953099) * 1000000000000000 + 275437735870987) * 1000000000000000 + 509642853100003) * 1000000000000000 + 846203242056861) * 1000000000000000 + 829612681444330) * 1000000000000000 + 808871440279666) * 1000000000000000 + 166235709575415) * 1000000000000000 + 653565891878074) * 1000000000000000 + 299081430964518) * 1000000000000000 + 263520897548252) * 1000000000000000 + 724887573741509) * 1000000000000000 + 285977797930934) * 1000000000000000 + 296392598706049) * 1000000000000000 + 429357100736262) * 1000000000000000 + 996106454819833) * 1000000000000000 + 52678845448711) * 1000000000000000 + 971531836015296) * 1000000000000000 + 255474196527986) * 1000000000000000 + 644454829792259) * 1000000000000000 + 64514264929716) * 1000000000000000 + 459144207943543) * 1000000000000000 + 358722320484060) * 1000000000000000 + 961165084417237) * 1000000000000000 + 243013492649509) * 1000000000000000 + 153682692362503) * 1000000000000000 + 275648742016359) * 1000000000000000 + 87132990683413) * 1000000000000000 + 731719265585773) * 1000000000000000 + 456673770288239) * 1000000000000000 + 141627509796443) * 1000000000000000 + 346991148527152) * 1000000000000000 + 119962663996331) * 1000000000000000 + 212220075729547) * 1000000000000000 + 228720418638982) * 1000000000000000 + 58767579913457) * 1000000000000000 + 465638347208714) * 1000000000000000 + 569464918210197) * 1000000000000000 + 926594210942620) * 1000000000000000 + 874483213610898) * 1000000000000000 + 772823986380365) * 1000000000000000 + 331469427536237) * 1000000000000000 + 174894288968273) * 1000000000000000 + 559951286896613) * 1000000000000000 + 211761839842406) * 1000000000000000 + 25022225638304) * 1000000000000000 + 715049735879696)
  | _ => 0
def s5K4 : Nat → Nat
  | 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((103500508132 * 1000000000000000 + 108135673852493) * 1000000000000000 + 21927038274203) * 1000000000000000 + 945295415135769) * 1000000000000000 + 845086423068615) * 1000000000000000 + 252940951186936) * 1000000000000000 + 4167773473972) * 1000000000000000 + 693553532155621) * 1000000000000000 + 288855660793283) * 1000000000000000 + 605400297017027) * 1000000000000000 + 635242589253312) * 1000000000000000 + 528581905525455) * 1000000000000000 + 133434385222197) * 1000000000000000 + 173498027724336) * 1000000000000000 + 255007019057200) * 1000000000000000 + 93014437761722) * 1000000000000000 + 596625167541817) * 1000000000000000 + 4995654717177) * 1000000000000000 + 19695296054599) * 1000000000000000 + 482699169960296) * 1000000000000000 + 260519327404292) * 1000000000000000 + 865292548127644) * 1000000000000000 + 85845943911140) * 1000000000000000 + 75882110531046) * 1000000000000000 + 102380999268138) * 1000000000000000 + 427500549681508) * 1000000000000000 + 157636184248356) * 1000000000000000 + 303673584111019) * 1000000000000000 + 152371273143421) * 1000000000000000 + 380628268179088) * 1000000000000000 + 911400623617054) * 1000000000000000 + 620276414120567) * 1000000000000000 + 745677214449950) * 1000000000000000 + 894851009167713) * 1000000000000000 + 173405382144001) * 1000000000000000 + 915607614671351) * 1000000000000000 + 454332942061595) * 1000000000000000 + 449868940461316) * 1000000000000000 + 410566542433405) * 1000000000000000 + 390118104158718) * 1000000000000000 + 963064579392785) * 1000000000000000 + 878556274673077) * 1000000000000000 + 616790358733451) * 1000000000000000 + 480540324405358) * 1000000000000000 + 887971805524742) * 1000000000000000 + 229160355719136) * 1000000000000000 + 710077847702219) * 1000000000000000 + 6467362302588) * 1000000000000000 + 766987082146153) * 1000000000000000 + 931600062466411) * 1000000000000000 + 222706910872111) * 1000000000000000 + 794448470521245) * 1000000000000000 + 340184761228455) * 1000000000000000 + 537406130540185) * 1000000000000000 + 809227116287529) * 1000000000000000 + 429387992477505) * 1000000000000000 + 61970321546900) * 1000000000000000 + 661166037879487) * 1000000000000000 + 102866661634635) * 1000000000000000 + 184166264837247) * 1000000000000000 + 512116455018820) * 1000000000000000 + 861747581702759) * 1000000000000000 + 976399011166131) * 1000000000000000 + 729799567000301) * 1000000000000000 + 516459234537537) * 1000000000000000 + 518431475667883) * 1000000000000000 + 977720702821926) * 1000000000000000 + 797316173531355) * 1000000000000000 + 912297113490310) * 1000000000000000 + 448764595864392) * 1000000000000000 + 83378764273393) * 1000000000000000 + 14167238782803) * 1000000000000000 + 36350507169475) * 1000000000000000 + 830211649351769) * 1000000000000000 + 571893652495665) * 1000000000000000 + 814703466759159) * 1000000000000000 + 437032333018679) * 1000000000000000 + 927962838842806) * 1000000000000000 + 905841266746393) * 1000000000000000 + 718813947455190) * 1000000000000000 + 369353296532325) * 1000000000000000 + 484460632883405) * 1000000000000000 + 578341947346267) * 1000000000000000 + 874114572277004) * 1000000000000000 + 947189946114174) * 1000000000000000 + 2208619972624)
  | _ => 0
def s5K3 : Nat → Nat
  | 0 => (((((((((((((((24270 * 1000000000000000 + 961891172885975) * 1000000000000000 + 899085738630530) * 1000000000000000 + 452562633097871) * 1000000000000000 + 426245839621378) * 1000000000000000 + 750604545118758) * 1000000000000000 + 654666635229172) * 1000000000000000 + 723009760641562) * 1000000000000000 + 263429004866048) * 1000000000000000 + 172107479437901) * 1000000000000000 + 662152485119616) * 1000000000000000 + 61327103196567) * 1000000000000000 + 131648390745136) * 1000000000000000 + 35258573313556) * 1000000000000000 + 13972844813753) * 1000000000000000 + 264595575047440)
  | _ => 0
def s5K2 : Nat → Nat
  | 0 => ((((526870 * 1000000000000000 + 47208159707687) * 1000000000000000 + 397939299600148) * 1000000000000000 + 361183672428870) * 1000000000000000 + 148872364950800)
  | _ => 0
def s5N (k : Nat) : Nat :=
  match k with
  | 6 => 1
  | 5 => 44
  | 4 => 92
  | 3 => 16
  | 2 => 4
  | _ => 0
def s5R (k i : Nat) : Nat :=
  match k with
  | 6 => packedAt s5K6 (i*5) 5
  | 5 => packedAt s5K5 (i*16) 16
  | 4 => packedAt s5K4 (i*27) 27
  | 3 => packedAt s5K3 (i*38) 38
  | 2 => packedAt s5K2 (i*49) 49
  | _ => 0
def s5I (k h : Nat) : Nat :=
  match k with
  | 6 => packedAt s5K6 (6+((h/1+packedAt s5K6 (5+(h % 1)*1) 1) % 2)*1) 1
  | 5 => packedAt s5K5 (830+((h/14+packedAt s5K5 (704+(h % 14)*9) 9) % 298)*7) 7
  | 4 => packedAt s5K4 (2724+((h/30+packedAt s5K4 (2484+(h % 30)*8) 8) % 194)*8) 8
  | 3 => packedAt s5K3 (633+((h/5+packedAt s5K3 (608+(h % 5)*5) 5) % 26)*5) 5
  | 2 => packedAt s5K2 (199+((h/1+packedAt s5K2 (196+(h % 1)*3) 3) % 7)*3) 3
  | _ => 0
def s5Pos : Nat → Bits
  | 0 => ((339824427272218 * 1000000000000000 + 587611082922399) * 1000000000000000 + 817663219266767)
  | 1 => (((5 * 1000000000000000 + 357677726145307) * 1000000000000000 + 902858045749901) * 1000000000000000 + 345604731816755)
  | 2 => (((5 * 1000000000000000 + 703426472916063) * 1000000000000000 + 2747408626743) * 1000000000000000 + 525546253323324)
  | 3 => (((5 * 1000000000000000 + 708979881808867) * 1000000000000000 + 202032042362176) * 1000000000000000 + 586252539400128)
  | 4 => (((5 * 1000000000000000 + 708990770803070) * 1000000000000000 + 336808675973839) * 1000000000000000 + 649693713297408)
  | _ => 0
def s5Neg : Nat → Bits
  | 0 => ((22649875572903 * 1000000000000000 + 895643761009414) * 1000000000000000 + 841211755171909)
  | 1 => ((368704133956218 * 1000000000000000 + 911152048022834) * 1000000000000000 + 324536348524818)
  | 2 => ((758424242474066 * 1000000000000000 + 906920853414855) * 1000000000000000 + 727623736167464)
  | 3 => (((1 * 1000000000000000 + 518041039395987) * 1000000000000000 + 75980077575433) * 1000000000000000 + 91703540813440)
  | 4 => (((3 * 1000000000000000 + 46888717828787) * 1000000000000000 + 277071565426854) * 1000000000000000 + 730677564170240)
  | _ => 0
def s5Atlas : Atlas := ⟨6,rawDecor 31 s5Pos s5Neg, ((((((((((13354 * 1000000000000000 + 397087988947972) * 1000000000000000 + 143259316844568) * 1000000000000000 + 535916390946593) * 1000000000000000 + 346398056612018) * 1000000000000000 + 15884025371769) * 1000000000000000 + 506070904743560) * 1000000000000000 + 487651950073014) * 1000000000000000 + 318189224071566) * 1000000000000000 + 90495280783576) * 1000000000000000 + 869689664138984), s5N, s5R, (fun _ _ => 0), s5I⟩
end PEqualNP.Outside.L_meta_120300.SmallBody
namespace PEqualNP.Outside.L_meta_120300.SmallBody
open PEqualNP.Outside.L_meta_120300.SmallBody.Model
def gbK8 : Nat → Nat
  | 0 => 0x3f
  | _ => 0
def gbK7 : Nat → Nat
  | 0 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((6411 * 1000000000000000 + 692339496961143) * 1000000000000000 + 294197117654025) * 1000000000000000 + 219164005799346) * 1000000000000000 + 404726397566822) * 1000000000000000 + 643322729240155) * 1000000000000000 + 988418348148896) * 1000000000000000 + 201923104920966) * 1000000000000000 + 178662917767471) * 1000000000000000 + 935039241873997) * 1000000000000000 + 105168740296345) * 1000000000000000 + 540167685921489) * 1000000000000000 + 770192764984838) * 1000000000000000 + 245022766520356) * 1000000000000000 + 934515190709586) * 1000000000000000 + 606680809270321) * 1000000000000000 + 614906664174039) * 1000000000000000 + 729439902473500) * 1000000000000000 + 718615547826723) * 1000000000000000 + 882963557236606) * 1000000000000000 + 377296380301489) * 1000000000000000 + 376263118613520) * 1000000000000000 + 95474383072830) * 1000000000000000 + 626579793982002) * 1000000000000000 + 97582741654673) * 1000000000000000 + 807662799445158) * 1000000000000000 + 438414706201866) * 1000000000000000 + 201727356745448) * 1000000000000000 + 377512690945998) * 1000000000000000 + 67091536621984) * 1000000000000000 + 128985423210341) * 1000000000000000 + 844608522642094) * 1000000000000000 + 517171606915188) * 1000000000000000 + 159070876420946) * 1000000000000000 + 808482395811327) * 1000000000000000 + 877433646941271) * 1000000000000000 + 866228089417740) * 1000000000000000 + 975000513464595) * 1000000000000000 + 273527675417499) * 1000000000000000 + 366815092568394) * 1000000000000000 + 818058702413913) * 1000000000000000 + 245992863684961) * 1000000000000000 + 299906649023288) * 1000000000000000 + 430074296877724) * 1000000000000000 + 267411855041681) * 1000000000000000 + 451262088515058) * 1000000000000000 + 22838617385341) * 1000000000000000 + 455330075114476) * 1000000000000000 + 192617017864581) * 1000000000000000 + 585586397553370) * 1000000000000000 + 65403961635063) * 1000000000000000 + 450797254549277) * 1000000000000000 + 144177553863794) * 1000000000000000 + 787569476181142) * 1000000000000000 + 128130610987832) * 1000000000000000 + 512398865614518) * 1000000000000000 + 105535196429328)
  | _ => 0
def gbK6 : Nat → Nat
  | 0 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((657751 * 1000000000000000 + 208835495406145) * 1000000000000000 + 928326401023477) * 1000000000000000 + 169772818342998) * 1000000000000000 + 746442479068150) * 1000000000000000 + 155193839923673) * 1000000000000000 + 454490130323941) * 1000000000000000 + 349080376575800) * 1000000000000000 + 760284171698582) * 1000000000000000 + 454288990448230) * 1000000000000000 + 552748886803192) * 1000000000000000 + 114996628414079) * 1000000000000000 + 887079297258128) * 1000000000000000 + 31926877519003) * 1000000000000000 + 55056569220562) * 1000000000000000 + 514356515544538) * 1000000000000000 + 184825200658155) * 1000000000000000 + 93328716726788) * 1000000000000000 + 683953543964588) * 1000000000000000 + 527287361278172) * 1000000000000000 + 186911112518960) * 1000000000000000 + 546264206295117) * 1000000000000000 + 378221599535278) * 1000000000000000 + 491949481573901) * 1000000000000000 + 443624939432880) * 1000000000000000 + 666829207935489) * 1000000000000000 + 113107346873220) * 1000000000000000 + 719221830940078) * 1000000000000000 + 399450382487040) * 1000000000000000 + 738283046105722) * 1000000000000000 + 371263599933288) * 1000000000000000 + 622825280402005) * 1000000000000000 + 173014450445415) * 1000000000000000 + 477167799037824) * 1000000000000000 + 923527984137025) * 1000000000000000 + 729336194595655) * 1000000000000000 + 442653583212329) * 1000000000000000 + 16776194776645) * 1000000000000000 + 520070769307204) * 1000000000000000 + 272244653593751) * 1000000000000000 + 386511852953038) * 1000000000000000 + 655807659027256) * 1000000000000000 + 176176435929983) * 1000000000000000 + 994154252176572) * 1000000000000000 + 164456942567747) * 1000000000000000 + 697965930153935) * 1000000000000000 + 706542419608512) * 1000000000000000 + 307781237137193) * 1000000000000000 + 35740298067687) * 1000000000000000 + 878362654911917) * 1000000000000000 + 642313560639016) * 1000000000000000 + 591362795338506) * 1000000000000000 + 153175113343570) * 1000000000000000 + 452166156959982) * 1000000000000000 + 672954067753113) * 1000000000000000 + 346264194699941) * 1000000000000000 + 269572144678270) * 1000000000000000 + 19161621563721) * 1000000000000000 + 263109468928913) * 1000000000000000 + 229262283316598) * 1000000000000000 + 190082142995434) * 1000000000000000 + 435827852974119) * 1000000000000000 + 328443489177437) * 1000000000000000 + 622683768647877) * 1000000000000000 + 704858848316632) * 1000000000000000 + 61637669079913) * 1000000000000000 + 787803596795102) * 1000000000000000 + 430765901318367) * 1000000000000000 + 233276673692230) * 1000000000000000 + 618666315417448) * 1000000000000000 + 994084451838769) * 1000000000000000 + 386430951833218) * 1000000000000000 + 648482589610874) * 1000000000000000 + 429240653515135) * 1000000000000000 + 236828135072143) * 1000000000000000 + 769274821343701) * 1000000000000000 + 828704493191232) * 1000000000000000 + 56424904490098) * 1000000000000000 + 994755649524828) * 1000000000000000 + 870371267608729) * 1000000000000000 + 476461592872185) * 1000000000000000 + 772711487284264) * 1000000000000000 + 613798201121746) * 1000000000000000 + 700301763946293) * 1000000000000000 + 907924027893503) * 1000000000000000 + 442671045579949) * 1000000000000000 + 470064500187988) * 1000000000000000 + 328947589005674) * 1000000000000000 + 573882032212977) * 1000000000000000 + 617825919887842) * 1000000000000000 + 477700408055654) * 1000000000000000 + 558075256829932) * 1000000000000000 + 104983567112293) * 1000000000000000 + 215593119171620) * 1000000000000000 + 12308491976410) * 1000000000000000 + 568107073116322) * 1000000000000000 + 451232519049477) * 1000000000000000 + 777546553681928) * 1000000000000000 + 772175050707012) * 1000000000000000 + 701563096152323) * 1000000000000000 + 719893231519455) * 1000000000000000 + 794882756008832) * 1000000000000000 + 887513576183672) * 1000000000000000 + 6042464158199) * 1000000000000000 + 380789297025128) * 1000000000000000 + 561132728448422) * 1000000000000000 + 175828955958410) * 1000000000000000 + 718222629075271) * 1000000000000000 + 285911141420219) * 1000000000000000 + 548633857810220) * 1000000000000000 + 396026639940096) * 1000000000000000 + 97070755455478) * 1000000000000000 + 191750799398677) * 1000000000000000 + 830759257480380) * 1000000000000000 + 312215147758597) * 1000000000000000 + 39181250351955) * 1000000000000000 + 754142973092936) * 1000000000000000 + 31213607013196) * 1000000000000000 + 314209879837594) * 1000000000000000 + 568010753579571) * 1000000000000000 + 152119639072513) * 1000000000000000 + 75691151571701) * 1000000000000000 + 925985747343945) * 1000000000000000 + 569301495535227) * 1000000000000000 + 49023321645830) * 1000000000000000 + 901042809659399) * 1000000000000000 + 895110924773867) * 1000000000000000 + 194330226888105) * 1000000000000000 + 457522870316706) * 1000000000000000 + 903356700304688) * 1000000000000000 + 716898932427819) * 1000000000000000 + 104952632870504) * 1000000000000000 + 174228053354826) * 1000000000000000 + 155700726457980) * 1000000000000000 + 129469937567995) * 1000000000000000 + 548404251551099) * 1000000000000000 + 902948324480239) * 1000000000000000 + 488827863497649) * 1000000000000000 + 189085814194110) * 1000000000000000 + 386461335594048) * 1000000000000000 + 806215728418944) * 1000000000000000 + 428523028275323) * 1000000000000000 + 321144560004494) * 1000000000000000 + 949940499804366) * 1000000000000000 + 221854491815527) * 1000000000000000 + 788362755354687) * 1000000000000000 + 605551360257488) * 1000000000000000 + 693564269677773) * 1000000000000000 + 442166818727155) * 1000000000000000 + 169255013025077) * 1000000000000000 + 993189932650836) * 1000000000000000 + 522198052013714) * 1000000000000000 + 196323839277462) * 1000000000000000 + 980178715662440) * 1000000000000000 + 402081680659805) * 1000000000000000 + 1625295915349) * 1000000000000000 + 995673885835596) * 1000000000000000 + 688700963733280) * 1000000000000000 + 460086656171036) * 1000000000000000 + 266524199068571) * 1000000000000000 + 978074618932628) * 1000000000000000 + 793029754938857) * 1000000000000000 + 247863591931029) * 1000000000000000 + 276915566669105) * 1000000000000000 + 77790739284240)
  | 1 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((809325 * 1000000000000000 + 640480822241002) * 1000000000000000 + 761568737193785) * 1000000000000000 + 493437539061630) * 1000000000000000 + 787700048494354) * 1000000000000000 + 650530816319553) * 1000000000000000 + 19487544916401) * 1000000000000000 + 555480787173922) * 1000000000000000 + 988261298494516) * 1000000000000000 + 400856543965095) * 1000000000000000 + 645334188692089) * 1000000000000000 + 596577549179010) * 1000000000000000 + 103847664392826) * 1000000000000000 + 294114493235453) * 1000000000000000 + 542408007526048) * 1000000000000000 + 960709852712584) * 1000000000000000 + 505173430114456) * 1000000000000000 + 909274529867086) * 1000000000000000 + 728631849041610) * 1000000000000000 + 486846494959161) * 1000000000000000 + 265577286225857) * 1000000000000000 + 796890327522372) * 1000000000000000 + 5440534433897) * 1000000000000000 + 875818173352099) * 1000000000000000 + 422362770631995) * 1000000000000000 + 964620800634484) * 1000000000000000 + 422876895884087) * 1000000000000000 + 580367682141882) * 1000000000000000 + 382494712113277) * 1000000000000000 + 539703842052632) * 1000000000000000 + 646695771004954) * 1000000000000000 + 748480851490350) * 1000000000000000 + 46440518787552) * 1000000000000000 + 234773127080002) * 1000000000000000 + 592076962616776) * 1000000000000000 + 429323649938859) * 1000000000000000 + 509468397709593) * 1000000000000000 + 263200411168959) * 1000000000000000 + 972462020448356) * 1000000000000000 + 967391933547352) * 1000000000000000 + 188259775808605) * 1000000000000000 + 785070503352336) * 1000000000000000 + 546635093870010) * 1000000000000000 + 130386361508897) * 1000000000000000 + 194633309355802) * 1000000000000000 + 967988975069980) * 1000000000000000 + 478307397719058) * 1000000000000000 + 350055769637804) * 1000000000000000 + 821073905064246) * 1000000000000000 + 603216026507453) * 1000000000000000 + 23242469722564) * 1000000000000000 + 25249307122311) * 1000000000000000 + 325246410023855) * 1000000000000000 + 144803660204603) * 1000000000000000 + 932352432305717) * 1000000000000000 + 652235527179806) * 1000000000000000 + 514904266822840) * 1000000000000000 + 129091144716773) * 1000000000000000 + 142536226863452) * 1000000000000000 + 445341913184239) * 1000000000000000 + 64187380696148) * 1000000000000000 + 345467200118495) * 1000000000000000 + 585499545744391) * 1000000000000000 + 233330700325137) * 1000000000000000 + 19737124699983) * 1000000000000000 + 294569269162665) * 1000000000000000 + 874257653976496) * 1000000000000000 + 871802629796935) * 1000000000000000 + 835849291965734) * 1000000000000000 + 968459084860925) * 1000000000000000 + 433301679652441) * 1000000000000000 + 246992280055543) * 1000000000000000 + 912597878445334) * 1000000000000000 + 273279110578094) * 1000000000000000 + 716935193434164) * 1000000000000000 + 532552568937369) * 1000000000000000 + 46542771889403) * 1000000000000000 + 707889498936618) * 1000000000000000 + 46581187497486) * 1000000000000000 + 708118383701971) * 1000000000000000 + 94622365150550) * 1000000000000000 + 862877389389493) * 1000000000000000 + 623497044502402) * 1000000000000000 + 95708567798294) * 1000000000000000 + 593840369281877) * 1000000000000000 + 544201954464714) * 1000000000000000 + 876078329727494) * 1000000000000000 + 332254844333450) * 1000000000000000 + 608943156420929) * 1000000000000000 + 908263377802588) * 1000000000000000 + 907961937566079) * 1000000000000000 + 266090069117745) * 1000000000000000 + 650911612370120) * 1000000000000000 + 78879721570212) * 1000000000000000 + 215556281916724) * 1000000000000000 + 898001002988223) * 1000000000000000 + 849886709115863) * 1000000000000000 + 755688500712293) * 1000000000000000 + 889859442542401) * 1000000000000000 + 144707288441094) * 1000000000000000 + 173026914509776) * 1000000000000000 + 815697352832506) * 1000000000000000 + 450059518896534) * 1000000000000000 + 128494745836083) * 1000000000000000 + 855790633738925) * 1000000000000000 + 783938983561067) * 1000000000000000 + 66458623655503) * 1000000000000000 + 541380383251876) * 1000000000000000 + 103859896507584) * 1000000000000000 + 791678116131105) * 1000000000000000 + 820730899482293) * 1000000000000000 + 132136080660261) * 1000000000000000 + 341911725747851) * 1000000000000000 + 956069376564316) * 1000000000000000 + 89447267034547) * 1000000000000000 + 690848996793659) * 1000000000000000 + 459220067443893) * 1000000000000000 + 805976352442587) * 1000000000000000 + 473821521344742) * 1000000000000000 + 365052443343347) * 1000000000000000 + 539282683799854) * 1000000000000000 + 830137812959525) * 1000000000000000 + 711816576046515) * 1000000000000000 + 635392040744307) * 1000000000000000 + 517213131973191) * 1000000000000000 + 129144365736447) * 1000000000000000 + 786662953542782) * 1000000000000000 + 866409272113952) * 1000000000000000 + 645921009478098) * 1000000000000000 + 936546039788363) * 1000000000000000 + 513681922488167) * 1000000000000000 + 85765321061456) * 1000000000000000 + 504026185460470) * 1000000000000000 + 897040903422307) * 1000000000000000 + 228639397817823) * 1000000000000000 + 297430805079538) * 1000000000000000 + 190185097006627) * 1000000000000000 + 110084825177596) * 1000000000000000 + 851287402957038) * 1000000000000000 + 810789988727877) * 1000000000000000 + 641657053219595) * 1000000000000000 + 542796951696823) * 1000000000000000 + 662171633668295) * 1000000000000000 + 207240095129190) * 1000000000000000 + 647419664022287) * 1000000000000000 + 661960664967624) * 1000000000000000 + 385252702691695) * 1000000000000000 + 800436691210096) * 1000000000000000 + 593526945762257) * 1000000000000000 + 10603876517083) * 1000000000000000 + 233003277333871) * 1000000000000000 + 915492092884904) * 1000000000000000 + 740132218482606) * 1000000000000000 + 731486019679962) * 1000000000000000 + 998572803683585) * 1000000000000000 + 111083644537953) * 1000000000000000 + 914340331296331) * 1000000000000000 + 725379292178100) * 1000000000000000 + 196237567249206) * 1000000000000000 + 676807803561813) * 1000000000000000 + 976865889323020) * 1000000000000000 + 700674709346916) * 1000000000000000 + 313493276419352) * 1000000000000000 + 273721385702776) * 1000000000000000 + 909069128047338)
  | 2 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((276988 * 1000000000000000 + 828069683277048) * 1000000000000000 + 577304448135550) * 1000000000000000 + 520739638816762) * 1000000000000000 + 447682564419420) * 1000000000000000 + 680031711600305) * 1000000000000000 + 669848408414032) * 1000000000000000 + 877054461422327) * 1000000000000000 + 413130741558840) * 1000000000000000 + 986094506103452) * 1000000000000000 + 162647570691111) * 1000000000000000 + 27683866766967) * 1000000000000000 + 271437448824875) * 1000000000000000 + 604822055235297) * 1000000000000000 + 290579206350520) * 1000000000000000 + 76365091495881) * 1000000000000000 + 393850862624800) * 1000000000000000 + 430081984940586) * 1000000000000000 + 433637229970170) * 1000000000000000 + 275519626682904) * 1000000000000000 + 380392954854639) * 1000000000000000 + 35604488746710) * 1000000000000000 + 313746506214229) * 1000000000000000 + 601575457066388) * 1000000000000000 + 504934034417474) * 1000000000000000 + 766430197305199) * 1000000000000000 + 594227451447498) * 1000000000000000 + 224703133663224) * 1000000000000000 + 897953110141387) * 1000000000000000 + 803834156700694) * 1000000000000000 + 762179828246551) * 1000000000000000 + 170822958709129) * 1000000000000000 + 463121730276654) * 1000000000000000 + 829871248174027) * 1000000000000000 + 425367089455740) * 1000000000000000 + 491648068992185) * 1000000000000000 + 464755303147205) * 1000000000000000 + 202923936023454) * 1000000000000000 + 430908084056971) * 1000000000000000 + 879943062042213) * 1000000000000000 + 588370941912156) * 1000000000000000 + 750458526225518) * 1000000000000000 + 485535815250823) * 1000000000000000 + 106766870856957) * 1000000000000000 + 911553944840985) * 1000000000000000 + 740852495112292) * 1000000000000000 + 626020501294973) * 1000000000000000 + 108975597366284) * 1000000000000000 + 715304083486818) * 1000000000000000 + 521609642802000) * 1000000000000000 + 188734752194085) * 1000000000000000 + 320269247013781) * 1000000000000000 + 409288445820044) * 1000000000000000 + 382501245435007) * 1000000000000000 + 858819994428419) * 1000000000000000 + 635880616868575) * 1000000000000000 + 527597905427243) * 1000000000000000 + 811396500599083) * 1000000000000000 + 81329435303579) * 1000000000000000 + 246394885719611) * 1000000000000000 + 777738185773753) * 1000000000000000 + 367767176289207) * 1000000000000000 + 777722108331946) * 1000000000000000 + 259108544559493) * 1000000000000000 + 663166917295101) * 1000000000000000 + 30813679556526) * 1000000000000000 + 486184735095408) * 1000000000000000 + 221977607750799) * 1000000000000000 + 294361311934469) * 1000000000000000 + 392594696710091) * 1000000000000000 + 476865562277846) * 1000000000000000 + 829642006443838) * 1000000000000000 + 680059124674241) * 1000000000000000 + 409158330579894) * 1000000000000000 + 239405195414053) * 1000000000000000 + 498233700463856) * 1000000000000000 + 160460157075187) * 1000000000000000 + 631927241358027) * 1000000000000000 + 850155659763827) * 1000000000000000 + 888248859034462) * 1000000000000000 + 498722233499699) * 1000000000000000 + 627173759943068) * 1000000000000000 + 82216551388368) * 1000000000000000 + 337746423069371) * 1000000000000000 + 520104461393037) * 1000000000000000 + 860789469980506) * 1000000000000000 + 376545991766596) * 1000000000000000 + 502674401813181) * 1000000000000000 + 289256439254037) * 1000000000000000 + 806475836659683) * 1000000000000000 + 900072432685648) * 1000000000000000 + 617341788604445) * 1000000000000000 + 40388722624746) * 1000000000000000 + 494730901452268) * 1000000000000000 + 429315082914281) * 1000000000000000 + 516518738108217) * 1000000000000000 + 310946669695367) * 1000000000000000 + 332432603452577) * 1000000000000000 + 397486322165335) * 1000000000000000 + 706346495973893) * 1000000000000000 + 8734002011127) * 1000000000000000 + 911804012888105) * 1000000000000000 + 748238920583946) * 1000000000000000 + 544015490136432) * 1000000000000000 + 973981798795206) * 1000000000000000 + 589789177485076) * 1000000000000000 + 869646086936850) * 1000000000000000 + 148050131368625) * 1000000000000000 + 289951946142882) * 1000000000000000 + 949493255501272) * 1000000000000000 + 830314193610616) * 1000000000000000 + 196964166345907) * 1000000000000000 + 481114776820436) * 1000000000000000 + 724700501883195) * 1000000000000000 + 193888278029346) * 1000000000000000 + 178729784163724) * 1000000000000000 + 258692335871571) * 1000000000000000 + 643237386657478) * 1000000000000000 + 465700874721944) * 1000000000000000 + 662623280250437) * 1000000000000000 + 548718118049819) * 1000000000000000 + 375677583897195) * 1000000000000000 + 3960583110198) * 1000000000000000 + 283212123357933) * 1000000000000000 + 75223568167712) * 1000000000000000 + 493278880152512) * 1000000000000000 + 103026107601612) * 1000000000000000 + 599210106477172) * 1000000000000000 + 974765226706448) * 1000000000000000 + 514681288727486) * 1000000000000000 + 515167020046638) * 1000000000000000 + 494609323779911) * 1000000000000000 + 835785235477709) * 1000000000000000 + 332534234288884) * 1000000000000000 + 129623919630227) * 1000000000000000 + 262915516807467) * 1000000000000000 + 420945261663294) * 1000000000000000 + 848220303814610) * 1000000000000000 + 426538050983593) * 1000000000000000 + 890054419700148) * 1000000000000000 + 189849981653062) * 1000000000000000 + 991352024064876) * 1000000000000000 + 353071816887846) * 1000000000000000 + 201758341287532) * 1000000000000000 + 638930609389573) * 1000000000000000 + 517024764511465) * 1000000000000000 + 628127827443284) * 1000000000000000 + 294366136040385) * 1000000000000000 + 841605337287715) * 1000000000000000 + 679082337210370) * 1000000000000000 + 593324312677489) * 1000000000000000 + 873575421507918) * 1000000000000000 + 261414918377257) * 1000000000000000 + 980711120346651) * 1000000000000000 + 496977264480821) * 1000000000000000 + 37356944983718) * 1000000000000000 + 243208573798640) * 1000000000000000 + 166216779027701) * 1000000000000000 + 490397298157304) * 1000000000000000 + 231345233874973) * 1000000000000000 + 549912388168787) * 1000000000000000 + 661531655625068) * 1000000000000000 + 75864028574644) * 1000000000000000 + 568064651500609) * 1000000000000000 + 478016677220480)
  | 3 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1031470 * 1000000000000000 + 505977386747444) * 1000000000000000 + 509122084762030) * 1000000000000000 + 331334844084117) * 1000000000000000 + 897199443051235) * 1000000000000000 + 509529872148125) * 1000000000000000 + 196163319504789) * 1000000000000000 + 264019607735579) * 1000000000000000 + 497962988420219) * 1000000000000000 + 336356625030069) * 1000000000000000 + 58331082855955) * 1000000000000000 + 515109006169852) * 1000000000000000 + 904559938177832) * 1000000000000000 + 438102843963548) * 1000000000000000 + 638236882962869) * 1000000000000000 + 991980915012068) * 1000000000000000 + 752665648855797) * 1000000000000000 + 671638258677732) * 1000000000000000 + 390727463078334) * 1000000000000000 + 61226249979782) * 1000000000000000 + 872745545915414) * 1000000000000000 + 571506948342925) * 1000000000000000 + 896817530532774) * 1000000000000000 + 284981466261701) * 1000000000000000 + 818857170983010) * 1000000000000000 + 968247246155818) * 1000000000000000 + 32409059924460) * 1000000000000000 + 393009967716712) * 1000000000000000 + 370234609649057) * 1000000000000000 + 370778305617465) * 1000000000000000 + 960703768449732) * 1000000000000000 + 388154848840236) * 1000000000000000 + 20216449395585) * 1000000000000000 + 600585726586798) * 1000000000000000 + 45728350164574) * 1000000000000000 + 471556402718001) * 1000000000000000 + 34828833750235) * 1000000000000000 + 870011038590971) * 1000000000000000 + 606269281201685) * 1000000000000000 + 380931653486227) * 1000000000000000 + 205184999861105) * 1000000000000000 + 227680289692373) * 1000000000000000 + 302507866295487) * 1000000000000000 + 418138198403192) * 1000000000000000 + 703047511417950) * 1000000000000000 + 145500625838454) * 1000000000000000 + 516258609753578) * 1000000000000000 + 966686306428607) * 1000000000000000 + 544188198190684) * 1000000000000000 + 151386187291831) * 1000000000000000 + 96235963800815) * 1000000000000000 + 367166682492519) * 1000000000000000 + 410826837276522) * 1000000000000000 + 847400463280074) * 1000000000000000 + 818852987857642) * 1000000000000000 + 705211428520583) * 1000000000000000 + 54695608099268) * 1000000000000000 + 989345026313686) * 1000000000000000 + 291707386526821) * 1000000000000000 + 250094753363242) * 1000000000000000 + 88347766190834) * 1000000000000000 + 27291281511424) * 1000000000000000 + 610740550636691) * 1000000000000000 + 220680328917041) * 1000000000000000 + 701983091443169) * 1000000000000000 + 148819627385355) * 1000000000000000 + 640977244135846) * 1000000000000000 + 734776011093238) * 1000000000000000 + 217411016705088) * 1000000000000000 + 850243411364918) * 1000000000000000 + 158426889836296) * 1000000000000000 + 638595326401353) * 1000000000000000 + 12983324676032) * 1000000000000000 + 55180700981147) * 1000000000000000 + 352826817175524) * 1000000000000000 + 84650311970447) * 1000000000000000 + 349446440592840) * 1000000000000000 + 584202595907016) * 1000000000000000 + 165612256240894) * 1000000000000000 + 510979488461076) * 1000000000000000 + 712127607885087) * 1000000000000000 + 711923612896159) * 1000000000000000 + 66130070939753) * 1000000000000000 + 561065858910882) * 1000000000000000 + 249181837690405) * 1000000000000000 + 941325961545298) * 1000000000000000 + 300284915448530) * 1000000000000000 + 745446906798399) * 1000000000000000 + 145321990182419) * 1000000000000000 + 604215725058342) * 1000000000000000 + 768237489442802) * 1000000000000000 + 699233197438666) * 1000000000000000 + 628510413041879) * 1000000000000000 + 672922202196045) * 1000000000000000 + 777735391730133) * 1000000000000000 + 400678470636742) * 1000000000000000 + 11011929803549) * 1000000000000000 + 718804589366900) * 1000000000000000 + 128282153046128) * 1000000000000000 + 206707162683877) * 1000000000000000 + 577913199961938) * 1000000000000000 + 374771213339887) * 1000000000000000 + 801731406206129) * 1000000000000000 + 166546440693605) * 1000000000000000 + 433084408493202) * 1000000000000000 + 34002264677782) * 1000000000000000 + 823322726893280) * 1000000000000000 + 166700402125818) * 1000000000000000 + 892015743925292) * 1000000000000000 + 585632480602278) * 1000000000000000 + 139748002498584) * 1000000000000000 + 300656887613545) * 1000000000000000 + 580838040991324) * 1000000000000000 + 27172563444400) * 1000000000000000 + 464189389857282) * 1000000000000000 + 363787199927754) * 1000000000000000 + 484434031742202) * 1000000000000000 + 615420718248551) * 1000000000000000 + 208668752532250) * 1000000000000000 + 166086526721357) * 1000000000000000 + 637259786167108) * 1000000000000000 + 274341824441993) * 1000000000000000 + 16301906283722) * 1000000000000000 + 196526784774525) * 1000000000000000 + 753291919436763) * 1000000000000000 + 53347844710983) * 1000000000000000 + 55188408701196) * 1000000000000000 + 879730891839572) * 1000000000000000 + 942459413369865) * 1000000000000000 + 522241351802334) * 1000000000000000 + 666999491962300) * 1000000000000000 + 320044649456594) * 1000000000000000 + 288830579845487) * 1000000000000000 + 497790145126452) * 1000000000000000 + 315510393186856) * 1000000000000000 + 513245656317771) * 1000000000000000 + 820340364816459) * 1000000000000000 + 917302221906869) * 1000000000000000 + 395191545109245) * 1000000000000000 + 628857137018147) * 1000000000000000 + 752593621492714) * 1000000000000000 + 641476974209030) * 1000000000000000 + 592523898840282) * 1000000000000000 + 736825502809728) * 1000000000000000 + 731267405235577) * 1000000000000000 + 732603304401569) * 1000000000000000 + 207393816286615) * 1000000000000000 + 532811768827463) * 1000000000000000 + 566566126297919) * 1000000000000000 + 771359189958740) * 1000000000000000 + 759000046297349) * 1000000000000000 + 231520645100681) * 1000000000000000 + 871141338142952) * 1000000000000000 + 8917873140416) * 1000000000000000 + 650972626585645) * 1000000000000000 + 906758896633010) * 1000000000000000 + 489026205610087) * 1000000000000000 + 489924549137743) * 1000000000000000 + 420365124491729) * 1000000000000000 + 939731909425300) * 1000000000000000 + 325609901954366) * 1000000000000000 + 183510154261390) * 1000000000000000 + 626636000228898) * 1000000000000000 + 633408309004703) * 1000000000000000 + 426673032230283)
  | 4 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((5188 * 1000000000000000 + 875258778603007) * 1000000000000000 + 409817879903615) * 1000000000000000 + 261417589344480) * 1000000000000000 + 576715281923844) * 1000000000000000 + 337511297207824) * 1000000000000000 + 121469259783516) * 1000000000000000 + 177074029867035) * 1000000000000000 + 923917190723677) * 1000000000000000 + 698021376304555) * 1000000000000000 + 86062351356156) * 1000000000000000 + 489061623558230) * 1000000000000000 + 795884389176637) * 1000000000000000 + 290839586466443) * 1000000000000000 + 612387343215957) * 1000000000000000 + 246385720586375) * 1000000000000000 + 369749271234538) * 1000000000000000 + 17471676136235) * 1000000000000000 + 745160687169219) * 1000000000000000 + 470157714166083) * 1000000000000000 + 484900580868097) * 1000000000000000 + 554303775838362) * 1000000000000000 + 219192898554639) * 1000000000000000 + 810102247751010) * 1000000000000000 + 778398342515725) * 1000000000000000 + 794479787163407) * 1000000000000000 + 430121639591073) * 1000000000000000 + 213227503954410) * 1000000000000000 + 849815026407507) * 1000000000000000 + 199908290914600) * 1000000000000000 + 404325657341206) * 1000000000000000 + 596059312555286) * 1000000000000000 + 966374167462668) * 1000000000000000 + 899997932902732) * 1000000000000000 + 319800545845123) * 1000000000000000 + 403491515471853) * 1000000000000000 + 786504587710297) * 1000000000000000 + 715870690969883) * 1000000000000000 + 531558466415916) * 1000000000000000 + 590068001256000) * 1000000000000000 + 872130608415728) * 1000000000000000 + 687299372497953) * 1000000000000000 + 739212277423482) * 1000000000000000 + 471618871605519) * 1000000000000000 + 159476869574050) * 1000000000000000 + 451659915758107) * 1000000000000000 + 866663915241551) * 1000000000000000 + 437237276358510) * 1000000000000000 + 683410048924552) * 1000000000000000 + 868072645620385) * 1000000000000000 + 617805797374081) * 1000000000000000 + 435356588926248) * 1000000000000000 + 672472271828544) * 1000000000000000 + 637971640147382) * 1000000000000000 + 774886566122214) * 1000000000000000 + 367102472535226) * 1000000000000000 + 747621974340090) * 1000000000000000 + 319492170684268) * 1000000000000000 + 500953664966524) * 1000000000000000 + 339990260644630) * 1000000000000000 + 692837485060574) * 1000000000000000 + 78549418529039) * 1000000000000000 + 296637670146664) * 1000000000000000 + 697860457576794) * 1000000000000000 + 826708647476165) * 1000000000000000 + 749868728558183) * 1000000000000000 + 327903036770265) * 1000000000000000 + 661787192960320) * 1000000000000000 + 743255915077502) * 1000000000000000 + 964358314707146) * 1000000000000000 + 171717482346917) * 1000000000000000 + 10500349207112) * 1000000000000000 + 908692838105593) * 1000000000000000 + 559245168272663) * 1000000000000000 + 666476480799155) * 1000000000000000 + 58360517707812) * 1000000000000000 + 223252236569114) * 1000000000000000 + 204613909929619) * 1000000000000000 + 420498509983326) * 1000000000000000 + 350579206431449) * 1000000000000000 + 640605528890435) * 1000000000000000 + 840576459726081) * 1000000000000000 + 525001115975232) * 1000000000000000 + 205453651412353) * 1000000000000000 + 419857539110840) * 1000000000000000 + 637851402689460) * 1000000000000000 + 345615178759117) * 1000000000000000 + 757067477775069) * 1000000000000000 + 674696224073930) * 1000000000000000 + 186022178149645) * 1000000000000000 + 313159813016809) * 1000000000000000 + 295952454765059) * 1000000000000000 + 4767592318571) * 1000000000000000 + 94772757437022) * 1000000000000000 + 7249758752680) * 1000000000000000 + 913730095980671) * 1000000000000000 + 327620702000967) * 1000000000000000 + 111123160632458) * 1000000000000000 + 489561903823064) * 1000000000000000 + 956019081746020) * 1000000000000000 + 76037602861542) * 1000000000000000 + 555452961796478) * 1000000000000000 + 670957681719629) * 1000000000000000 + 987322409742452) * 1000000000000000 + 776480305914671) * 1000000000000000 + 695223143732903) * 1000000000000000 + 814272836322130) * 1000000000000000 + 356013361686359) * 1000000000000000 + 770113980936788) * 1000000000000000 + 320349752734053) * 1000000000000000 + 717815908209955) * 1000000000000000 + 89636059981693) * 1000000000000000 + 704039375648847) * 1000000000000000 + 157328329185277) * 1000000000000000 + 20496619758706) * 1000000000000000 + 36577783629297) * 1000000000000000 + 971522354212343) * 1000000000000000 + 791074062574398) * 1000000000000000 + 329958057899089) * 1000000000000000 + 868306756691142) * 1000000000000000 + 102782887579303) * 1000000000000000 + 467482699563225) * 1000000000000000 + 419848251990371) * 1000000000000000 + 514984101783525) * 1000000000000000 + 188875259107855) * 1000000000000000 + 195820239145386) * 1000000000000000 + 103306268455920) * 1000000000000000 + 229275097866822) * 1000000000000000 + 34406641469067) * 1000000000000000 + 946628025655568) * 1000000000000000 + 723759526366687) * 1000000000000000 + 138620221007808) * 1000000000000000 + 797786384271400) * 1000000000000000 + 934653833157723) * 1000000000000000 + 386141401860328) * 1000000000000000 + 563157501509984) * 1000000000000000 + 91578349986992) * 1000000000000000 + 84607420318835) * 1000000000000000 + 17246704858350) * 1000000000000000 + 515840912182799) * 1000000000000000 + 965169308174502) * 1000000000000000 + 507771012859178) * 1000000000000000 + 550118340132701) * 1000000000000000 + 317000331225142) * 1000000000000000 + 698064514259863) * 1000000000000000 + 937926066605818) * 1000000000000000 + 219852399377794) * 1000000000000000 + 115351587626111) * 1000000000000000 + 793316258957718) * 1000000000000000 + 364819773943904) * 1000000000000000 + 892071397510770) * 1000000000000000 + 713123042834188) * 1000000000000000 + 631178489062248) * 1000000000000000 + 965007130004823) * 1000000000000000 + 760163183952950) * 1000000000000000 + 343499484496769) * 1000000000000000 + 643117811505895) * 1000000000000000 + 453354300572494) * 1000000000000000 + 651046724284649) * 1000000000000000 + 935352907751021) * 1000000000000000 + 653743236275530) * 1000000000000000 + 611033261544234) * 1000000000000000 + 391189247274656) * 1000000000000000 + 483483145256457) * 1000000000000000 + 513369468698718)
  | 5 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((281208 * 1000000000000000 + 545443616710604) * 1000000000000000 + 300046231235380) * 1000000000000000 + 640077368425164) * 1000000000000000 + 158400297238045) * 1000000000000000 + 249546462716715) * 1000000000000000 + 710140331138505) * 1000000000000000 + 239848741085825) * 1000000000000000 + 465494612810882) * 1000000000000000 + 824478476544199) * 1000000000000000 + 757254521322767) * 1000000000000000 + 865363411769456) * 1000000000000000 + 827896950470624) * 1000000000000000 + 949038322846699) * 1000000000000000 + 184871404756593) * 1000000000000000 + 157439494763360) * 1000000000000000 + 327006779738636) * 1000000000000000 + 170307383300232) * 1000000000000000 + 219433128675406) * 1000000000000000 + 865142506075425) * 1000000000000000 + 106942530086288) * 1000000000000000 + 717414835582774) * 1000000000000000 + 371779931018991) * 1000000000000000 + 746237474357095) * 1000000000000000 + 548667460040225) * 1000000000000000 + 363116913546815) * 1000000000000000 + 401646063084848) * 1000000000000000 + 736427534810771) * 1000000000000000 + 647552885047911) * 1000000000000000 + 501659393652569) * 1000000000000000 + 746292675140739) * 1000000000000000 + 311081257035263) * 1000000000000000 + 364233398529776) * 1000000000000000 + 988774109612907) * 1000000000000000 + 412595801501262) * 1000000000000000 + 723428489819253) * 1000000000000000 + 100877673116326) * 1000000000000000 + 739169538179913) * 1000000000000000 + 205568765452788) * 1000000000000000 + 141270129418208) * 1000000000000000 + 424177052063867) * 1000000000000000 + 933273051340207) * 1000000000000000 + 389417294472153) * 1000000000000000 + 706276084317024) * 1000000000000000 + 512518524387085) * 1000000000000000 + 283031835412222) * 1000000000000000 + 759574507306068) * 1000000000000000 + 485350050923532) * 1000000000000000 + 611696051494810) * 1000000000000000 + 827613528058777) * 1000000000000000 + 982445555940424) * 1000000000000000 + 863880030162621) * 1000000000000000 + 404969282946273) * 1000000000000000 + 596945076249295) * 1000000000000000 + 681152509841439) * 1000000000000000 + 470786419145701) * 1000000000000000 + 913916513680030) * 1000000000000000 + 418729319072847) * 1000000000000000 + 480960852025034) * 1000000000000000 + 678309141029658) * 1000000000000000 + 12537019098194) * 1000000000000000 + 468701627866403) * 1000000000000000 + 738491871377280) * 1000000000000000 + 972546965993272) * 1000000000000000 + 296602000356047) * 1000000000000000 + 120293497085242) * 1000000000000000 + 967444995669357) * 1000000000000000 + 787995731515728) * 1000000000000000 + 213024797795990) * 1000000000000000 + 416722060262214) * 1000000000000000 + 74747540312210) * 1000000000000000 + 334282097706509) * 1000000000000000 + 97965303829725) * 1000000000000000 + 415286817024373) * 1000000000000000 + 84534736801121) * 1000000000000000 + 793932062938390) * 1000000000000000 + 97232682810273) * 1000000000000000 + 774965249216897) * 1000000000000000 + 244800950504524) * 1000000000000000 + 382468997165216) * 1000000000000000 + 724634742958861) * 1000000000000000 + 312950785011575) * 1000000000000000 + 947630723287344) * 1000000000000000 + 594963626264429) * 1000000000000000 + 424999800229827) * 1000000000000000 + 348802033744386) * 1000000000000000 + 543093335681996) * 1000000000000000 + 789729494134710) * 1000000000000000 + 104631202439712) * 1000000000000000 + 221442165793285) * 1000000000000000 + 493749966798945) * 1000000000000000 + 695414667218084) * 1000000000000000 + 220135348297625) * 1000000000000000 + 527999938463605) * 1000000000000000 + 36051576072810) * 1000000000000000 + 325019575079596) * 1000000000000000 + 206369014277990) * 1000000000000000 + 202114747006236) * 1000000000000000 + 494877103351858) * 1000000000000000 + 934326175517472) * 1000000000000000 + 162287861764211) * 1000000000000000 + 70001587613259) * 1000000000000000 + 712941386654614) * 1000000000000000 + 569705590237076) * 1000000000000000 + 823106649418841) * 1000000000000000 + 355694324919747) * 1000000000000000 + 349408042402073) * 1000000000000000 + 481699152353064) * 1000000000000000 + 776218241391631) * 1000000000000000 + 746523973925745) * 1000000000000000 + 502867365063652) * 1000000000000000 + 119904270036330) * 1000000000000000 + 240945848177565) * 1000000000000000 + 791712646511904) * 1000000000000000 + 245838252556678) * 1000000000000000 + 252831162877791) * 1000000000000000 + 400545501340454) * 1000000000000000 + 613588564853655) * 1000000000000000 + 42273524073771) * 1000000000000000 + 846155727684670) * 1000000000000000 + 626636661485723) * 1000000000000000 + 322063654426314) * 1000000000000000 + 86903858654051) * 1000000000000000 + 712579400994408) * 1000000000000000 + 422487507541155) * 1000000000000000 + 669069476478293) * 1000000000000000 + 351382871171941) * 1000000000000000 + 64720033088088) * 1000000000000000 + 193337383561593) * 1000000000000000 + 927500630387221) * 1000000000000000 + 919232975688871) * 1000000000000000 + 36658686981015) * 1000000000000000 + 573331553218100) * 1000000000000000 + 563562339152029) * 1000000000000000 + 72128185877917) * 1000000000000000 + 830095087891482) * 1000000000000000 + 490924342980489) * 1000000000000000 + 24536426766822) * 1000000000000000 + 908387039088721) * 1000000000000000 + 406096301262008) * 1000000000000000 + 433324688994672) * 1000000000000000 + 829736852897864) * 1000000000000000 + 526247413127075) * 1000000000000000 + 794596376452726) * 1000000000000000 + 880318475945176) * 1000000000000000 + 25903451147864) * 1000000000000000 + 27261526293089) * 1000000000000000 + 590423955084988) * 1000000000000000 + 59203990395225) * 1000000000000000 + 20402257269865) * 1000000000000000 + 29557911750026) * 1000000000000000 + 741119708678255) * 1000000000000000 + 698637896672600) * 1000000000000000 + 789694566944056) * 1000000000000000 + 637618628408846) * 1000000000000000 + 370040704447997) * 1000000000000000 + 191589899585325) * 1000000000000000 + 541538316168227) * 1000000000000000 + 764618053907647) * 1000000000000000 + 169538114489312) * 1000000000000000 + 396053023485648) * 1000000000000000 + 999517307405680) * 1000000000000000 + 627450800792876) * 1000000000000000 + 342635940785072) * 1000000000000000 + 641980690629290)
  | 6 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((153360 * 1000000000000000 + 720384212253123) * 1000000000000000 + 361232988462283) * 1000000000000000 + 276357861892127) * 1000000000000000 + 129939224966047) * 1000000000000000 + 560969336611287) * 1000000000000000 + 998305341197288) * 1000000000000000 + 3494864578276) * 1000000000000000 + 264310862683752) * 1000000000000000 + 961257420124145) * 1000000000000000 + 578360167062655) * 1000000000000000 + 490254256772192) * 1000000000000000 + 833657252981422) * 1000000000000000 + 26654205428804) * 1000000000000000 + 906707158390276) * 1000000000000000 + 299185482951985) * 1000000000000000 + 458208649123073) * 1000000000000000 + 591945174413764) * 1000000000000000 + 570043995775263) * 1000000000000000 + 247814337515106) * 1000000000000000 + 475858990751309) * 1000000000000000 + 314192832686548) * 1000000000000000 + 726110133944994) * 1000000000000000 + 697233589053433) * 1000000000000000 + 453754001964480) * 1000000000000000 + 600663751572028) * 1000000000000000 + 604989088680272) * 1000000000000000 + 348731545869275) * 1000000000000000 + 397872515385077) * 1000000000000000 + 82625380661956) * 1000000000000000 + 450599837442268) * 1000000000000000 + 239575046716047) * 1000000000000000 + 922006299867290) * 1000000000000000 + 323517171868560) * 1000000000000000 + 591786509680656) * 1000000000000000 + 901370891309632) * 1000000000000000 + 809544317646485) * 1000000000000000 + 323240082183070) * 1000000000000000 + 610426968970378) * 1000000000000000 + 915435296420193) * 1000000000000000 + 95816238940688) * 1000000000000000 + 909524046603207) * 1000000000000000 + 420935069549474) * 1000000000000000 + 946758681068163) * 1000000000000000 + 590229704966697) * 1000000000000000 + 995845530138202) * 1000000000000000 + 835167987690790) * 1000000000000000 + 46009832100804) * 1000000000000000 + 753335381918079) * 1000000000000000 + 804617666869825) * 1000000000000000 + 765722928795979) * 1000000000000000 + 259907786179773) * 1000000000000000 + 874192893380777) * 1000000000000000 + 709491371623499) * 1000000000000000 + 852863490850384) * 1000000000000000 + 676427125051625) * 1000000000000000 + 603303585622742) * 1000000000000000 + 106810469055298) * 1000000000000000 + 108831887962254) * 1000000000000000 + 924347799417606) * 1000000000000000 + 118659102797911) * 1000000000000000 + 367178618836893) * 1000000000000000 + 825533081784948) * 1000000000000000 + 856781161247233) * 1000000000000000 + 282753444670897) * 1000000000000000 + 490313386917690) * 1000000000000000 + 366964660430685) * 1000000000000000 + 344402980658302) * 1000000000000000 + 494780624414706) * 1000000000000000 + 511343779475425) * 1000000000000000 + 381894388776618) * 1000000000000000 + 846775020986767) * 1000000000000000 + 252637418979049) * 1000000000000000 + 312565397095587) * 1000000000000000 + 224926096491691) * 1000000000000000 + 242441903068397) * 1000000000000000 + 704294238530902) * 1000000000000000 + 200474914181670) * 1000000000000000 + 503478990865736) * 1000000000000000 + 865761587691104) * 1000000000000000 + 857887791406591) * 1000000000000000 + 364051262910199) * 1000000000000000 + 857339992227603) * 1000000000000000 + 91188745871778) * 1000000000000000 + 809988581068427) * 1000000000000000 + 96856657170289) * 1000000000000000 + 14511837379361) * 1000000000000000 + 45883700296731) * 1000000000000000 + 878412134477919) * 1000000000000000 + 512602791472055) * 1000000000000000 + 18688530894373) * 1000000000000000 + 249502642863440) * 1000000000000000 + 10596709770580) * 1000000000000000 + 132085928476285) * 1000000000000000 + 219815938150701) * 1000000000000000 + 271600158448872) * 1000000000000000 + 750244411392113) * 1000000000000000 + 174860749650022) * 1000000000000000 + 152179809053871) * 1000000000000000 + 720129840790964) * 1000000000000000 + 391611285185555) * 1000000000000000 + 898400302442385) * 1000000000000000 + 613951257561149) * 1000000000000000 + 669342744315389) * 1000000000000000 + 637282065628314) * 1000000000000000 + 836666096113975) * 1000000000000000 + 462823900740711) * 1000000000000000 + 50713399548719) * 1000000000000000 + 862538223275199) * 1000000000000000 + 958218367630678) * 1000000000000000 + 373231825483233) * 1000000000000000 + 679154015410361) * 1000000000000000 + 393839411244682) * 1000000000000000 + 142578907504972) * 1000000000000000 + 212310988102446) * 1000000000000000 + 172307369911176) * 1000000000000000 + 205729403551723) * 1000000000000000 + 186511063841066) * 1000000000000000 + 585344490971937) * 1000000000000000 + 918066988089071) * 1000000000000000 + 47381077806458) * 1000000000000000 + 193535828143348) * 1000000000000000 + 925902785722543) * 1000000000000000 + 517982770275596) * 1000000000000000 + 944192452087197) * 1000000000000000 + 65806364845269) * 1000000000000000 + 521197341438001) * 1000000000000000 + 373622373226773) * 1000000000000000 + 455705964729440) * 1000000000000000 + 253741522653494) * 1000000000000000 + 865722185234641) * 1000000000000000 + 116014883601036) * 1000000000000000 + 449343621876197) * 1000000000000000 + 377326803402405) * 1000000000000000 + 825717994965132) * 1000000000000000 + 326117778995079) * 1000000000000000 + 509942331245770) * 1000000000000000 + 742734144210436) * 1000000000000000 + 955396085254926) * 1000000000000000 + 289518086708501) * 1000000000000000 + 135918558239860) * 1000000000000000 + 357290869389754) * 1000000000000000 + 227347870930773) * 1000000000000000 + 807578656470826) * 1000000000000000 + 446661993186633) * 1000000000000000 + 633890309319089) * 1000000000000000 + 819735540120912) * 1000000000000000 + 208823649119554) * 1000000000000000 + 567585269699030) * 1000000000000000 + 68143960297654) * 1000000000000000 + 502076846074794) * 1000000000000000 + 511644759911403) * 1000000000000000 + 97922272309911) * 1000000000000000 + 353352415892047) * 1000000000000000 + 677058882554024) * 1000000000000000 + 584365106479329) * 1000000000000000 + 90650330265919) * 1000000000000000 + 854007769199159) * 1000000000000000 + 675658426173497) * 1000000000000000 + 672821327959194) * 1000000000000000 + 712801286151118) * 1000000000000000 + 645203585627002) * 1000000000000000 + 940830492391721) * 1000000000000000 + 991155198524692) * 1000000000000000 + 832007978229254)
  | 7 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((421976771379 * 1000000000000000 + 349410259529914) * 1000000000000000 + 878970384950380) * 1000000000000000 + 563105223023354) * 1000000000000000 + 464829459969208) * 1000000000000000 + 454764627794861) * 1000000000000000 + 269016763918001) * 1000000000000000 + 455101576756318) * 1000000000000000 + 703223118797658) * 1000000000000000 + 633871618515370) * 1000000000000000 + 803086425355455) * 1000000000000000 + 767650615558476) * 1000000000000000 + 647333011676677) * 1000000000000000 + 348124761540227) * 1000000000000000 + 940706559860763) * 1000000000000000 + 637024420158003) * 1000000000000000 + 300243099732237) * 1000000000000000 + 686216492467131) * 1000000000000000 + 781858328549155) * 1000000000000000 + 557033548104076) * 1000000000000000 + 167160746620073) * 1000000000000000 + 271524816043460) * 1000000000000000 + 226456392610089) * 1000000000000000 + 402708126556787) * 1000000000000000 + 695696397010063) * 1000000000000000 + 349300331047006) * 1000000000000000 + 14134999174416) * 1000000000000000 + 252799600276292) * 1000000000000000 + 31975142312607) * 1000000000000000 + 667471728049715) * 1000000000000000 + 555855430287632) * 1000000000000000 + 558996854446503) * 1000000000000000 + 607969526682303) * 1000000000000000 + 534797273109488) * 1000000000000000 + 637620056938256) * 1000000000000000 + 628557921862551) * 1000000000000000 + 941786095923260) * 1000000000000000 + 258027434991401) * 1000000000000000 + 461980171324244) * 1000000000000000 + 860145507436269) * 1000000000000000 + 598375250262359) * 1000000000000000 + 989682721664256) * 1000000000000000 + 128835146807939) * 1000000000000000 + 714501564945880) * 1000000000000000 + 886459882380068) * 1000000000000000 + 16122169483319) * 1000000000000000 + 814871645803901) * 1000000000000000 + 780264434871679) * 1000000000000000 + 899483233135351) * 1000000000000000 + 256800049899491) * 1000000000000000 + 165028735210285) * 1000000000000000 + 538475874168382) * 1000000000000000 + 707035024562876) * 1000000000000000 + 710964853641750) * 1000000000000000 + 622414245864618) * 1000000000000000 + 357512140617255) * 1000000000000000 + 628716995383051) * 1000000000000000 + 681615919710623) * 1000000000000000 + 535334121204332) * 1000000000000000 + 580562496784098) * 1000000000000000 + 760669488443234) * 1000000000000000 + 252876995896779) * 1000000000000000 + 753534223713081) * 1000000000000000 + 411416445646320) * 1000000000000000 + 95490855006907) * 1000000000000000 + 771678020544767) * 1000000000000000 + 535330619263754) * 1000000000000000 + 629582375445910) * 1000000000000000 + 937838948665975) * 1000000000000000 + 545566215001456) * 1000000000000000 + 309392842866402) * 1000000000000000 + 35994139432148) * 1000000000000000 + 271586279226337) * 1000000000000000 + 604360358533038) * 1000000000000000 + 676294215324224) * 1000000000000000 + 908757864169480) * 1000000000000000 + 894817933321332) * 1000000000000000 + 916865047100358) * 1000000000000000 + 753747782705865) * 1000000000000000 + 933677367247054) * 1000000000000000 + 861980425025660) * 1000000000000000 + 900400331421592) * 1000000000000000 + 563104249325056) * 1000000000000000 + 209898009549158) * 1000000000000000 + 612775879152484) * 1000000000000000 + 637635112463722) * 1000000000000000 + 704905278486802) * 1000000000000000 + 936885119780583) * 1000000000000000 + 723132889992284) * 1000000000000000 + 876008378924384) * 1000000000000000 + 900838634480551) * 1000000000000000 + 529749507194246) * 1000000000000000 + 835181082279549) * 1000000000000000 + 109118577878926) * 1000000000000000 + 263739359613039) * 1000000000000000 + 296632697770983) * 1000000000000000 + 512268870242760) * 1000000000000000 + 596119463264592) * 1000000000000000 + 676412802232329) * 1000000000000000 + 91808791386622) * 1000000000000000 + 113264066486174) * 1000000000000000 + 589404505952480) * 1000000000000000 + 755380460435693) * 1000000000000000 + 257203617016775) * 1000000000000000 + 589541441634471) * 1000000000000000 + 591981214534536) * 1000000000000000 + 505800291814475) * 1000000000000000 + 893668525297763)
  | _ => 0
def gbK5 : Nat → Nat
  | 0 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((912951 * 1000000000000000 + 6010982068193) * 1000000000000000 + 637481593652049) * 1000000000000000 + 183795748121057) * 1000000000000000 + 645397241169689) * 1000000000000000 + 803836223519573) * 1000000000000000 + 513665122187866) * 1000000000000000 + 204904842530363) * 1000000000000000 + 78164218850444) * 1000000000000000 + 619541495347710) * 1000000000000000 + 403630306429634) * 1000000000000000 + 940514110523955) * 1000000000000000 + 975482949588126) * 1000000000000000 + 594436614911920) * 1000000000000000 + 877220940860121) * 1000000000000000 + 499890598261126) * 1000000000000000 + 176146376392964) * 1000000000000000 + 338157604883924) * 1000000000000000 + 246861061046136) * 1000000000000000 + 583479318344049) * 1000000000000000 + 395080887349917) * 1000000000000000 + 802540064099095) * 1000000000000000 + 925606810474364) * 1000000000000000 + 551977735124860) * 1000000000000000 + 424145579887773) * 1000000000000000 + 282562607366610) * 1000000000000000 + 323988232586511) * 1000000000000000 + 849459908472104) * 1000000000000000 + 525250217264722) * 1000000000000000 + 170229413958996) * 1000000000000000 + 481161113867004) * 1000000000000000 + 762359209956901) * 1000000000000000 + 877139815139873) * 1000000000000000 + 836879075915082) * 1000000000000000 + 305702792984550) * 1000000000000000 + 404824343190647) * 1000000000000000 + 444097489739091) * 1000000000000000 + 453138183734615) * 1000000000000000 + 990593580975361) * 1000000000000000 + 406943694830560) * 1000000000000000 + 959756105947650) * 1000000000000000 + 146197622093136) * 1000000000000000 + 79839962443757) * 1000000000000000 + 966815185318369) * 1000000000000000 + 851923651301482) * 1000000000000000 + 924350156310854) * 1000000000000000 + 205930062788297) * 1000000000000000 + 871942649834503) * 1000000000000000 + 489226797267013) * 1000000000000000 + 14792082134503) * 1000000000000000 + 49474983335944) * 1000000000000000 + 785667367054739) * 1000000000000000 + 69952923551955) * 1000000000000000 + 211534600565622) * 1000000000000000 + 50900711381736) * 1000000000000000 + 550997991880252) * 1000000000000000 + 47619212676575) * 1000000000000000 + 441902493814484) * 1000000000000000 + 157791885903666) * 1000000000000000 + 848628079999999) * 1000000000000000 + 772996732120334) * 1000000000000000 + 304927439119865) * 1000000000000000 + 10285875585782) * 1000000000000000 + 405495997431112) * 1000000000000000 + 62615515522035) * 1000000000000000 + 317068195333051) * 1000000000000000 + 851834163466318) * 1000000000000000 + 235373068489113) * 1000000000000000 + 719530962224085) * 1000000000000000 + 229789778737034) * 1000000000000000 + 668337770466056) * 1000000000000000 + 948905881255980) * 1000000000000000 + 758351545414527) * 1000000000000000 + 433588992401899) * 1000000000000000 + 234223592544171) * 1000000000000000 + 248460161157071) * 1000000000000000 + 852459091420287) * 1000000000000000 + 908923662194407) * 1000000000000000 + 146589380621883) * 1000000000000000 + 486731575860066) * 1000000000000000 + 821503416338856) * 1000000000000000 + 92262810818134) * 1000000000000000 + 203315228142562) * 1000000000000000 + 825997728331041) * 1000000000000000 + 608606572151470) * 1000000000000000 + 399578250340074) * 1000000000000000 + 866580809574263) * 1000000000000000 + 805785667264168) * 1000000000000000 + 602204575205718) * 1000000000000000 + 474582971890880) * 1000000000000000 + 931175480511699) * 1000000000000000 + 279618644877978) * 1000000000000000 + 196744192067321) * 1000000000000000 + 745768000804545) * 1000000000000000 + 817717018317932) * 1000000000000000 + 286577579818067) * 1000000000000000 + 127276434240219) * 1000000000000000 + 237982183591332) * 1000000000000000 + 893168601827389) * 1000000000000000 + 234080293757102) * 1000000000000000 + 458575974549040) * 1000000000000000 + 523438953079466) * 1000000000000000 + 785754236020909) * 1000000000000000 + 429464337613664) * 1000000000000000 + 694111043458185) * 1000000000000000 + 159987169464232) * 1000000000000000 + 337724308133743) * 1000000000000000 + 730826276066293) * 1000000000000000 + 333282692852102) * 1000000000000000 + 876426531928558) * 1000000000000000 + 973178486204180) * 1000000000000000 + 335411427720450) * 1000000000000000 + 88242697996794) * 1000000000000000 + 839425691869723) * 1000000000000000 + 980600758505353) * 1000000000000000 + 278563238471542) * 1000000000000000 + 479068461167753) * 1000000000000000 + 575234754708059) * 1000000000000000 + 693923173901351) * 1000000000000000 + 686825173912658) * 1000000000000000 + 176797856098862) * 1000000000000000 + 761041272102796) * 1000000000000000 + 245601203290513) * 1000000000000000 + 830821570222036) * 1000000000000000 + 447048498696689) * 1000000000000000 + 622246323715467) * 1000000000000000 + 215049632135973) * 1000000000000000 + 446045515154606) * 1000000000000000 + 71629829020003) * 1000000000000000 + 59761119644092) * 1000000000000000 + 510061210451993) * 1000000000000000 + 861175485932555) * 1000000000000000 + 529049027893386) * 1000000000000000 + 542440678074823) * 1000000000000000 + 723194962536372) * 1000000000000000 + 736670745901985) * 1000000000000000 + 993362754194129) * 1000000000000000 + 596246567059163) * 1000000000000000 + 914902599457981) * 1000000000000000 + 918133518818608) * 1000000000000000 + 211529489671405) * 1000000000000000 + 797045284777939) * 1000000000000000 + 15674686664236) * 1000000000000000 + 570576492489441) * 1000000000000000 + 986819288331535) * 1000000000000000 + 26044378887411) * 1000000000000000 + 284041031234662) * 1000000000000000 + 96607115441820) * 1000000000000000 + 879797820574291) * 1000000000000000 + 521281642103138) * 1000000000000000 + 18111851401415) * 1000000000000000 + 602181731078710) * 1000000000000000 + 916865495931462) * 1000000000000000 + 358437121907565) * 1000000000000000 + 286833864105561) * 1000000000000000 + 628708565655552) * 1000000000000000 + 612820688419872) * 1000000000000000 + 755235075205150) * 1000000000000000 + 629343971317697) * 1000000000000000 + 626227302411390) * 1000000000000000 + 535035505730155) * 1000000000000000 + 24733745814258) * 1000000000000000 + 555427592110639) * 1000000000000000 + 999639382935889) * 1000000000000000 + 134478547239184)
  | 1 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((639643 * 1000000000000000 + 81448949429727) * 1000000000000000 + 326972084134258) * 1000000000000000 + 531432112127887) * 1000000000000000 + 692093407332778) * 1000000000000000 + 51547178383030) * 1000000000000000 + 392203024729999) * 1000000000000000 + 304311368745160) * 1000000000000000 + 22524907698054) * 1000000000000000 + 90544980416719) * 1000000000000000 + 450806243113392) * 1000000000000000 + 614232931804119) * 1000000000000000 + 997744384858397) * 1000000000000000 + 274852816345257) * 1000000000000000 + 389656481452401) * 1000000000000000 + 637331096899222) * 1000000000000000 + 733346925517194) * 1000000000000000 + 119425892667114) * 1000000000000000 + 489532296044880) * 1000000000000000 + 64151938062088) * 1000000000000000 + 694204552948966) * 1000000000000000 + 641869109369146) * 1000000000000000 + 197017761933462) * 1000000000000000 + 790071457821735) * 1000000000000000 + 719433401871453) * 1000000000000000 + 30240125375227) * 1000000000000000 + 661267547888592) * 1000000000000000 + 985170193697046) * 1000000000000000 + 783379461720578) * 1000000000000000 + 867782379452313) * 1000000000000000 + 981213551730798) * 1000000000000000 + 355246695820139) * 1000000000000000 + 534222730359960) * 1000000000000000 + 936146557767833) * 1000000000000000 + 804002297576087) * 1000000000000000 + 256339574473516) * 1000000000000000 + 265796095430680) * 1000000000000000 + 973774398735385) * 1000000000000000 + 545092641489389) * 1000000000000000 + 471014154165959) * 1000000000000000 + 719166216301701) * 1000000000000000 + 136348934410295) * 1000000000000000 + 265349192897691) * 1000000000000000 + 919141607735957) * 1000000000000000 + 714633303691995) * 1000000000000000 + 338967685301955) * 1000000000000000 + 677277868119487) * 1000000000000000 + 217045192397608) * 1000000000000000 + 234881351476616) * 1000000000000000 + 244227974299813) * 1000000000000000 + 21216302914645) * 1000000000000000 + 694980290030687) * 1000000000000000 + 81538334468572) * 1000000000000000 + 825334718292621) * 1000000000000000 + 31272853338586) * 1000000000000000 + 346801879137037) * 1000000000000000 + 493414921013071) * 1000000000000000 + 104693310673024) * 1000000000000000 + 297869608984714) * 1000000000000000 + 995019827363251) * 1000000000000000 + 882907643992432) * 1000000000000000 + 853036230064822) * 1000000000000000 + 881419034109897) * 1000000000000000 + 658116459346165) * 1000000000000000 + 46436011832724) * 1000000000000000 + 448563759571984) * 1000000000000000 + 252445432008100) * 1000000000000000 + 650121377423868) * 1000000000000000 + 343873513492884) * 1000000000000000 + 797490164899315) * 1000000000000000 + 392033561344540) * 1000000000000000 + 612868460421353) * 1000000000000000 + 356605987424072) * 1000000000000000 + 144455050606108) * 1000000000000000 + 541121389068582) * 1000000000000000 + 869728504138351) * 1000000000000000 + 723495238372679) * 1000000000000000 + 433213330316648) * 1000000000000000 + 458252949297829) * 1000000000000000 + 571725305989930) * 1000000000000000 + 321597568034841) * 1000000000000000 + 885607843535200) * 1000000000000000 + 212723364612624) * 1000000000000000 + 341706129176576) * 1000000000000000 + 401794818151511) * 1000000000000000 + 706854551645378) * 1000000000000000 + 183317058943263) * 1000000000000000 + 428320980037661) * 1000000000000000 + 733635701802166) * 1000000000000000 + 964941385851716) * 1000000000000000 + 607615706067896) * 1000000000000000 + 514801407417594) * 1000000000000000 + 697133912309111) * 1000000000000000 + 730690090809194) * 1000000000000000 + 13835696118702) * 1000000000000000 + 564803516371006) * 1000000000000000 + 713221453210779) * 1000000000000000 + 990478463188235) * 1000000000000000 + 349543000825254) * 1000000000000000 + 898049292677168) * 1000000000000000 + 527037313003743) * 1000000000000000 + 150537311860082) * 1000000000000000 + 598723390285661) * 1000000000000000 + 264602224597887) * 1000000000000000 + 739276468193443) * 1000000000000000 + 917401338530922) * 1000000000000000 + 668962395074568) * 1000000000000000 + 994375878130606) * 1000000000000000 + 896255958409257) * 1000000000000000 + 231603468843056) * 1000000000000000 + 835922206025893) * 1000000000000000 + 974760078248936) * 1000000000000000 + 82501945351712) * 1000000000000000 + 351451590509169) * 1000000000000000 + 248289025467117) * 1000000000000000 + 541993955981307) * 1000000000000000 + 887860707558421) * 1000000000000000 + 103619497443586) * 1000000000000000 + 532332505417815) * 1000000000000000 + 279634062755370) * 1000000000000000 + 372674635536270) * 1000000000000000 + 741842320828633) * 1000000000000000 + 790823689178332) * 1000000000000000 + 402615337908033) * 1000000000000000 + 824578373359395) * 1000000000000000 + 199420492582587) * 1000000000000000 + 72853717724164) * 1000000000000000 + 383317043899674) * 1000000000000000 + 548365482500320) * 1000000000000000 + 2025323510322) * 1000000000000000 + 500130883833777) * 1000000000000000 + 123802260488363) * 1000000000000000 + 167799211596534) * 1000000000000000 + 18830267353660) * 1000000000000000 + 325208637233007) * 1000000000000000 + 477082894772302) * 1000000000000000 + 608522366316494) * 1000000000000000 + 951161909258534) * 1000000000000000 + 360893201533550) * 1000000000000000 + 451708515539954) * 1000000000000000 + 418249032701208) * 1000000000000000 + 585664131047677) * 1000000000000000 + 22693744143405) * 1000000000000000 + 820605150417054) * 1000000000000000 + 954780575732858) * 1000000000000000 + 231859172869004) * 1000000000000000 + 740460953148167) * 1000000000000000 + 299250888559071) * 1000000000000000 + 545411655135569) * 1000000000000000 + 339755045943876) * 1000000000000000 + 569055401242768) * 1000000000000000 + 876649709487765) * 1000000000000000 + 970165823662950) * 1000000000000000 + 545997440013790) * 1000000000000000 + 198317341495083) * 1000000000000000 + 406149293583182) * 1000000000000000 + 691300093958914) * 1000000000000000 + 543896268881023) * 1000000000000000 + 527264406296135) * 1000000000000000 + 572242363434096) * 1000000000000000 + 813400548438593) * 1000000000000000 + 231439955683526) * 1000000000000000 + 683531525705490) * 1000000000000000 + 563125484196565) * 1000000000000000 + 659622216564835)
  | 2 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((74126 * 1000000000000000 + 380685837647584) * 1000000000000000 + 905008252112178) * 1000000000000000 + 667729696101052) * 1000000000000000 + 480223405234768) * 1000000000000000 + 172711679973401) * 1000000000000000 + 656654584290253) * 1000000000000000 + 871164985091154) * 1000000000000000 + 156433910590225) * 1000000000000000 + 187955628776418) * 1000000000000000 + 682950046918109) * 1000000000000000 + 49367363882161) * 1000000000000000 + 110695048335383) * 1000000000000000 + 317203278156312) * 1000000000000000 + 62717988284310) * 1000000000000000 + 758958781613736) * 1000000000000000 + 58763408096755) * 1000000000000000 + 828776302145188) * 1000000000000000 + 155945649090802) * 1000000000000000 + 383073575008159) * 1000000000000000 + 13316315696056) * 1000000000000000 + 934188317681054) * 1000000000000000 + 565524945849107) * 1000000000000000 + 158165255490136) * 1000000000000000 + 698144826271085) * 1000000000000000 + 454252747678243) * 1000000000000000 + 813809780142444) * 1000000000000000 + 133527533236464) * 1000000000000000 + 846011337102757) * 1000000000000000 + 73763542234311) * 1000000000000000 + 396950060717266) * 1000000000000000 + 761114193827373) * 1000000000000000 + 384364505738374) * 1000000000000000 + 986961607822409) * 1000000000000000 + 527862229813439) * 1000000000000000 + 938736639242911) * 1000000000000000 + 433194555821363) * 1000000000000000 + 169548122211092) * 1000000000000000 + 972005640227472) * 1000000000000000 + 31620431808568) * 1000000000000000 + 344603325637601) * 1000000000000000 + 657379483758410) * 1000000000000000 + 407837297181245) * 1000000000000000 + 580731111178915) * 1000000000000000 + 336946624765156) * 1000000000000000 + 526836069441601) * 1000000000000000 + 452798966566686) * 1000000000000000 + 438173386496502) * 1000000000000000 + 604540364037339) * 1000000000000000 + 771181958791571) * 1000000000000000 + 793190273377483) * 1000000000000000 + 707206833473601) * 1000000000000000 + 992302073704508) * 1000000000000000 + 818104945582994) * 1000000000000000 + 345584030244158) * 1000000000000000 + 963492330277136) * 1000000000000000 + 207645461118480) * 1000000000000000 + 644649475798584) * 1000000000000000 + 680317358343887) * 1000000000000000 + 203695859104159) * 1000000000000000 + 136064793282054) * 1000000000000000 + 979537524349694) * 1000000000000000 + 66177124005236) * 1000000000000000 + 440740578632539) * 1000000000000000 + 461483493675271) * 1000000000000000 + 389964987677069) * 1000000000000000 + 757695426292330) * 1000000000000000 + 166971307399621) * 1000000000000000 + 293607295978809) * 1000000000000000 + 75269927606067) * 1000000000000000 + 619022067794543) * 1000000000000000 + 78969448940731) * 1000000000000000 + 938652314714826) * 1000000000000000 + 311570479457753) * 1000000000000000 + 598305158758617) * 1000000000000000 + 149798963458951) * 1000000000000000 + 214247717433436) * 1000000000000000 + 400352742336320) * 1000000000000000 + 516965136476607) * 1000000000000000 + 799054666027962) * 1000000000000000 + 662606948209773) * 1000000000000000 + 887784618612594) * 1000000000000000 + 933592526535967) * 1000000000000000 + 195450141183920) * 1000000000000000 + 200256436202385) * 1000000000000000 + 901010738941720) * 1000000000000000 + 323068176895754) * 1000000000000000 + 534717636275131) * 1000000000000000 + 502818136308003) * 1000000000000000 + 412280020786665) * 1000000000000000 + 842431487628034) * 1000000000000000 + 67882431658435) * 1000000000000000 + 285025183179656) * 1000000000000000 + 18382438731233) * 1000000000000000 + 235566196198051) * 1000000000000000 + 90659026706808) * 1000000000000000 + 256527355578443) * 1000000000000000 + 567475670726447) * 1000000000000000 + 720980662186344) * 1000000000000000 + 25871372680990) * 1000000000000000 + 534716172236776) * 1000000000000000 + 352427722911712) * 1000000000000000 + 797847250904614) * 1000000000000000 + 408539249169621) * 1000000000000000 + 574781442613816) * 1000000000000000 + 391481541952499) * 1000000000000000 + 992196184020716) * 1000000000000000 + 227607950813124) * 1000000000000000 + 587707805726186) * 1000000000000000 + 993697235667764) * 1000000000000000 + 751431600643397) * 1000000000000000 + 123474197088589) * 1000000000000000 + 975416350000543) * 1000000000000000 + 195737032306605) * 1000000000000000 + 61944181754159) * 1000000000000000 + 452662946794417) * 1000000000000000 + 319167197803573) * 1000000000000000 + 615481172156272) * 1000000000000000 + 412961802821926) * 1000000000000000 + 620028249335418) * 1000000000000000 + 900254589423688) * 1000000000000000 + 283103992226733) * 1000000000000000 + 426544452832256) * 1000000000000000 + 611615602672750) * 1000000000000000 + 771740759317799) * 1000000000000000 + 23581247954156) * 1000000000000000 + 167731258193741) * 1000000000000000 + 776746834670544) * 1000000000000000 + 116628814973670) * 1000000000000000 + 329251118727161) * 1000000000000000 + 594709389736933) * 1000000000000000 + 916120707768193) * 1000000000000000 + 19626198243038) * 1000000000000000 + 647924588192419) * 1000000000000000 + 20869081883268) * 1000000000000000 + 444318151659040) * 1000000000000000 + 490179387734711) * 1000000000000000 + 518940153635454) * 1000000000000000 + 323155787371095) * 1000000000000000 + 682849542712060) * 1000000000000000 + 119741323234761) * 1000000000000000 + 359168348848043) * 1000000000000000 + 314914219042116) * 1000000000000000 + 420825042951150) * 1000000000000000 + 222939517412533) * 1000000000000000 + 472147444006678) * 1000000000000000 + 718213011259814) * 1000000000000000 + 668306924733096) * 1000000000000000 + 686613684200356) * 1000000000000000 + 629500261414157) * 1000000000000000 + 634304830098478) * 1000000000000000 + 973935750250702) * 1000000000000000 + 167966795954069) * 1000000000000000 + 987978983605592) * 1000000000000000 + 186618742253151) * 1000000000000000 + 555552967838196) * 1000000000000000 + 145706071940023) * 1000000000000000 + 275758341495192) * 1000000000000000 + 618481724964650) * 1000000000000000 + 477209750811985) * 1000000000000000 + 243468456306426) * 1000000000000000 + 454485851806700) * 1000000000000000 + 652813172222686) * 1000000000000000 + 325571931824794) * 1000000000000000 + 720718721378061)
  | 3 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((503382 * 1000000000000000 + 861564576660441) * 1000000000000000 + 299734782051720) * 1000000000000000 + 745467837668420) * 1000000000000000 + 98510486108605) * 1000000000000000 + 996109433003555) * 1000000000000000 + 278354298858514) * 1000000000000000 + 588368053253571) * 1000000000000000 + 738421882468180) * 1000000000000000 + 848774975811181) * 1000000000000000 + 410310360182207) * 1000000000000000 + 136161627452586) * 1000000000000000 + 450545691699632) * 1000000000000000 + 420570205461681) * 1000000000000000 + 290691488332514) * 1000000000000000 + 2925773984913) * 1000000000000000 + 137034194693051) * 1000000000000000 + 283466944103633) * 1000000000000000 + 865424266506753) * 1000000000000000 + 177997653654504) * 1000000000000000 + 692632297954698) * 1000000000000000 + 60744119585992) * 1000000000000000 + 483311301813970) * 1000000000000000 + 277524035498769) * 1000000000000000 + 781983313117887) * 1000000000000000 + 52578790529826) * 1000000000000000 + 117258544205998) * 1000000000000000 + 662922515258305) * 1000000000000000 + 828332406475708) * 1000000000000000 + 655559219683981) * 1000000000000000 + 676625130086242) * 1000000000000000 + 754963172655843) * 1000000000000000 + 525481660061316) * 1000000000000000 + 260125147501609) * 1000000000000000 + 406936381655175) * 1000000000000000 + 23098054603118) * 1000000000000000 + 201042939648504) * 1000000000000000 + 392260036415368) * 1000000000000000 + 297769448727703) * 1000000000000000 + 722493302847703) * 1000000000000000 + 573490217117306) * 1000000000000000 + 497199691890446) * 1000000000000000 + 711304261106172) * 1000000000000000 + 662889764485612) * 1000000000000000 + 879598820635787) * 1000000000000000 + 41448501606448) * 1000000000000000 + 170857937799138) * 1000000000000000 + 354791346006034) * 1000000000000000 + 708862589277259) * 1000000000000000 + 630547485845787) * 1000000000000000 + 123507958484060) * 1000000000000000 + 58005926182348) * 1000000000000000 + 551499395380678) * 1000000000000000 + 715061526040598) * 1000000000000000 + 104200503170531) * 1000000000000000 + 123957340285239) * 1000000000000000 + 880004218310196) * 1000000000000000 + 241444878968798) * 1000000000000000 + 243267253821311) * 1000000000000000 + 768532459084053) * 1000000000000000 + 417296487590787) * 1000000000000000 + 87404648383047) * 1000000000000000 + 220162064881646) * 1000000000000000 + 374322051569486) * 1000000000000000 + 396462983765769) * 1000000000000000 + 386013848032174) * 1000000000000000 + 415054992460457) * 1000000000000000 + 880449041174073) * 1000000000000000 + 618766259032810) * 1000000000000000 + 736157523130133) * 1000000000000000 + 296731960396262) * 1000000000000000 + 777322780369369) * 1000000000000000 + 283910500400288) * 1000000000000000 + 985394166972268) * 1000000000000000 + 979371462623079) * 1000000000000000 + 256295469451397) * 1000000000000000 + 70689116811045) * 1000000000000000 + 204549103712367) * 1000000000000000 + 804375258852780) * 1000000000000000 + 902412701284236) * 1000000000000000 + 738388772918206) * 1000000000000000 + 66683081821911) * 1000000000000000 + 771314603573529) * 1000000000000000 + 309695727870927) * 1000000000000000 + 601733529875922) * 1000000000000000 + 280908140720650) * 1000000000000000 + 957783691141861) * 1000000000000000 + 291438919233737) * 1000000000000000 + 105774516200080) * 1000000000000000 + 817831499079647) * 1000000000000000 + 833116919901346) * 1000000000000000 + 656507350632902) * 1000000000000000 + 147300202287639) * 1000000000000000 + 160520300335940) * 1000000000000000 + 368069358447074) * 1000000000000000 + 168008297627539) * 1000000000000000 + 808166409388807) * 1000000000000000 + 586293904707320) * 1000000000000000 + 701522051116907) * 1000000000000000 + 683822481675260) * 1000000000000000 + 206495162183398) * 1000000000000000 + 690348352752653) * 1000000000000000 + 488264764164013) * 1000000000000000 + 508626479403433) * 1000000000000000 + 674455210110927) * 1000000000000000 + 485415579702782) * 1000000000000000 + 559337803921784) * 1000000000000000 + 290342673155795) * 1000000000000000 + 14424148497930) * 1000000000000000 + 776826238634238) * 1000000000000000 + 712338081487608) * 1000000000000000 + 926454560919163) * 1000000000000000 + 828369625671804) * 1000000000000000 + 203138010339415) * 1000000000000000 + 121118610030378) * 1000000000000000 + 596534041000641) * 1000000000000000 + 297779806068136) * 1000000000000000 + 275136539708455) * 1000000000000000 + 774225853308651) * 1000000000000000 + 888410933222094) * 1000000000000000 + 685281325204648) * 1000000000000000 + 973839038733464) * 1000000000000000 + 754514539543794) * 1000000000000000 + 17379532121263) * 1000000000000000 + 460906905786855) * 1000000000000000 + 72752067635798) * 1000000000000000 + 309527374843129) * 1000000000000000 + 176425644252037) * 1000000000000000 + 492425849946271) * 1000000000000000 + 672950129539178) * 1000000000000000 + 449636457034377) * 1000000000000000 + 341669749988303) * 1000000000000000 + 878275517828454) * 1000000000000000 + 900850441893875) * 1000000000000000 + 110165295899982) * 1000000000000000 + 656340633809074) * 1000000000000000 + 202067346040898) * 1000000000000000 + 661657844911141) * 1000000000000000 + 855144038818792) * 1000000000000000 + 215142818822125) * 1000000000000000 + 337659673750844) * 1000000000000000 + 107049737443622) * 1000000000000000 + 519301137852364) * 1000000000000000 + 502258543482583) * 1000000000000000 + 152360322648717) * 1000000000000000 + 665472190645435) * 1000000000000000 + 990044578405714) * 1000000000000000 + 267346855545701) * 1000000000000000 + 195861432085057) * 1000000000000000 + 138938806056911) * 1000000000000000 + 989797867466281) * 1000000000000000 + 478344246229476) * 1000000000000000 + 897752256402681) * 1000000000000000 + 883265915098600) * 1000000000000000 + 606021353062092) * 1000000000000000 + 339904489078450) * 1000000000000000 + 749771600131699) * 1000000000000000 + 432669562162314) * 1000000000000000 + 479675836639272) * 1000000000000000 + 68279071551052) * 1000000000000000 + 998945121098225) * 1000000000000000 + 456303187309966) * 1000000000000000 + 762266996649978) * 1000000000000000 + 872907695402551) * 1000000000000000 + 867114784082496)
  | 4 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((857489 * 1000000000000000 + 571989432232587) * 1000000000000000 + 526461266840886) * 1000000000000000 + 869799059315976) * 1000000000000000 + 306488334288948) * 1000000000000000 + 127638603629312) * 1000000000000000 + 305952718831287) * 1000000000000000 + 857454111838812) * 1000000000000000 + 332588737323590) * 1000000000000000 + 467348074870793) * 1000000000000000 + 747986471348959) * 1000000000000000 + 506951008076015) * 1000000000000000 + 58672675463887) * 1000000000000000 + 932325190375278) * 1000000000000000 + 438306209312299) * 1000000000000000 + 406047783495999) * 1000000000000000 + 743897940482717) * 1000000000000000 + 788400632462326) * 1000000000000000 + 1990836165792) * 1000000000000000 + 758863879502815) * 1000000000000000 + 883754144591537) * 1000000000000000 + 932487564227792) * 1000000000000000 + 567880907680592) * 1000000000000000 + 271356922847444) * 1000000000000000 + 411722072198270) * 1000000000000000 + 599511706144247) * 1000000000000000 + 344696353580414) * 1000000000000000 + 456967418558697) * 1000000000000000 + 575759525080768) * 1000000000000000 + 113816015682811) * 1000000000000000 + 56056914422391) * 1000000000000000 + 38086626514926) * 1000000000000000 + 563204348877657) * 1000000000000000 + 730604589107472) * 1000000000000000 + 911336892902288) * 1000000000000000 + 645326044402826) * 1000000000000000 + 628830103383042) * 1000000000000000 + 886931357162128) * 1000000000000000 + 923498762132052) * 1000000000000000 + 234103851114948) * 1000000000000000 + 643898097580687) * 1000000000000000 + 361830271391204) * 1000000000000000 + 301572568368248) * 1000000000000000 + 153671059577202) * 1000000000000000 + 760295611442751) * 1000000000000000 + 168392795039512) * 1000000000000000 + 616456894561914) * 1000000000000000 + 269855573869635) * 1000000000000000 + 223883963882419) * 1000000000000000 + 427117713701062) * 1000000000000000 + 710429071326459) * 1000000000000000 + 28930096019754) * 1000000000000000 + 661422679968707) * 1000000000000000 + 766796424047054) * 1000000000000000 + 884119318736755) * 1000000000000000 + 848491458368936) * 1000000000000000 + 716421046354650) * 1000000000000000 + 175700185309557) * 1000000000000000 + 413435310340584) * 1000000000000000 + 804508688309107) * 1000000000000000 + 79074637337754) * 1000000000000000 + 720283774352161) * 1000000000000000 + 414869109837865) * 1000000000000000 + 879204388971279) * 1000000000000000 + 495460810202773) * 1000000000000000 + 181656461460605) * 1000000000000000 + 896139011830257) * 1000000000000000 + 765385155402650) * 1000000000000000 + 399005562781628) * 1000000000000000 + 832459345232559) * 1000000000000000 + 173480148070255) * 1000000000000000 + 261268932208026) * 1000000000000000 + 798219212279934) * 1000000000000000 + 875573745292337) * 1000000000000000 + 720806024750076) * 1000000000000000 + 432140297035948) * 1000000000000000 + 706187604198899) * 1000000000000000 + 487257188587124) * 1000000000000000 + 829481762881394) * 1000000000000000 + 257196897485614) * 1000000000000000 + 200873188661635) * 1000000000000000 + 997380116090867) * 1000000000000000 + 212770887416488) * 1000000000000000 + 153202527494766) * 1000000000000000 + 685941872924342) * 1000000000000000 + 33072500680822) * 1000000000000000 + 960324636091390) * 1000000000000000 + 101850928960492) * 1000000000000000 + 86968210495577) * 1000000000000000 + 171239052549181) * 1000000000000000 + 514590037919205) * 1000000000000000 + 617625144395055) * 1000000000000000 + 528910063150555) * 1000000000000000 + 604889055095099) * 1000000000000000 + 736588061222855) * 1000000000000000 + 484109216095974) * 1000000000000000 + 589628447979674) * 1000000000000000 + 761515737762668) * 1000000000000000 + 986473702975837) * 1000000000000000 + 24413866638024) * 1000000000000000 + 71933578791025) * 1000000000000000 + 142848993649284) * 1000000000000000 + 582482469469079) * 1000000000000000 + 574393185688448) * 1000000000000000 + 411114978664010) * 1000000000000000 + 691707734765434) * 1000000000000000 + 979579147840961) * 1000000000000000 + 299606653597268) * 1000000000000000 + 540131106045736) * 1000000000000000 + 596044684099979) * 1000000000000000 + 358876851010880) * 1000000000000000 + 133872175915565) * 1000000000000000 + 678512135772372) * 1000000000000000 + 510310215068563) * 1000000000000000 + 62267892804163) * 1000000000000000 + 490520496844431) * 1000000000000000 + 128923139906459) * 1000000000000000 + 553641546793384) * 1000000000000000 + 778407901998643) * 1000000000000000 + 167543561396883) * 1000000000000000 + 642936293053460) * 1000000000000000 + 595027718244658) * 1000000000000000 + 370045978749658) * 1000000000000000 + 219382638714388) * 1000000000000000 + 263145856563637) * 1000000000000000 + 982487227291153) * 1000000000000000 + 981361770189849) * 1000000000000000 + 896755155435544) * 1000000000000000 + 20534649456398) * 1000000000000000 + 605721141058614) * 1000000000000000 + 622980055727185) * 1000000000000000 + 221978772465994) * 1000000000000000 + 937840425427946) * 1000000000000000 + 738636535441459) * 1000000000000000 + 779725360318083) * 1000000000000000 + 615803586117536) * 1000000000000000 + 435853061719110) * 1000000000000000 + 935116594413053) * 1000000000000000 + 210356322923167) * 1000000000000000 + 538737144373547) * 1000000000000000 + 786450382700060) * 1000000000000000 + 861706045024053) * 1000000000000000 + 80869546554751) * 1000000000000000 + 318357672104745) * 1000000000000000 + 941217332839670) * 1000000000000000 + 223867300290148) * 1000000000000000 + 696650886658277) * 1000000000000000 + 67164991352402) * 1000000000000000 + 919311987815074) * 1000000000000000 + 347127551582524) * 1000000000000000 + 232334017752974) * 1000000000000000 + 834041789927290) * 1000000000000000 + 768512766089395) * 1000000000000000 + 967165906409227) * 1000000000000000 + 720764476191494) * 1000000000000000 + 839149644418180) * 1000000000000000 + 956440124381837) * 1000000000000000 + 604782133786755) * 1000000000000000 + 401121944528322) * 1000000000000000 + 249816210777833) * 1000000000000000 + 796096700662110) * 1000000000000000 + 790668323029577) * 1000000000000000 + 884195347922851) * 1000000000000000 + 623760501371498) * 1000000000000000 + 760427817468154)
  | 5 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((155279 * 1000000000000000 + 982527252377783) * 1000000000000000 + 676890944790781) * 1000000000000000 + 223097513596045) * 1000000000000000 + 470152315947090) * 1000000000000000 + 823332231593519) * 1000000000000000 + 68791073762220) * 1000000000000000 + 811389131108532) * 1000000000000000 + 998685873357636) * 1000000000000000 + 714475550464908) * 1000000000000000 + 851429544099188) * 1000000000000000 + 659994796268764) * 1000000000000000 + 772812955742351) * 1000000000000000 + 460698482890238) * 1000000000000000 + 59985005402904) * 1000000000000000 + 919229881589969) * 1000000000000000 + 991547131178853) * 1000000000000000 + 17266697205875) * 1000000000000000 + 475233109394451) * 1000000000000000 + 973204895815276) * 1000000000000000 + 378513910963212) * 1000000000000000 + 316930809019323) * 1000000000000000 + 448517931277765) * 1000000000000000 + 812260029731106) * 1000000000000000 + 533433542083220) * 1000000000000000 + 388378585895076) * 1000000000000000 + 804636914441114) * 1000000000000000 + 464384613019256) * 1000000000000000 + 718739465818211) * 1000000000000000 + 485747995381831) * 1000000000000000 + 146036643818297) * 1000000000000000 + 930125815958742) * 1000000000000000 + 628262033350026) * 1000000000000000 + 501899660586577) * 1000000000000000 + 926601186768507) * 1000000000000000 + 209205790648408) * 1000000000000000 + 313057843616039) * 1000000000000000 + 512377465534831) * 1000000000000000 + 242599965371273) * 1000000000000000 + 198926084047471) * 1000000000000000 + 382318315833539) * 1000000000000000 + 6794650825356) * 1000000000000000 + 767078706110270) * 1000000000000000 + 176531461523240) * 1000000000000000 + 664418045864505) * 1000000000000000 + 727301254717221) * 1000000000000000 + 727667274021455) * 1000000000000000 + 764255734237033) * 1000000000000000 + 460204913452951) * 1000000000000000 + 849714816625671) * 1000000000000000 + 573709015763966) * 1000000000000000 + 310808588046037) * 1000000000000000 + 635490570820390) * 1000000000000000 + 745386093028332) * 1000000000000000 + 891050489975942) * 1000000000000000 + 770040853754778) * 1000000000000000 + 215352890128803) * 1000000000000000 + 542928528821459) * 1000000000000000 + 138954575945743) * 1000000000000000 + 11213533376945) * 1000000000000000 + 672265126121681) * 1000000000000000 + 327764508200643) * 1000000000000000 + 930828114437919) * 1000000000000000 + 638987360167067) * 1000000000000000 + 535385602608861) * 1000000000000000 + 412963629909567) * 1000000000000000 + 915164118738675) * 1000000000000000 + 649566734367407) * 1000000000000000 + 592377099661722) * 1000000000000000 + 268564104434012) * 1000000000000000 + 203298554143999) * 1000000000000000 + 615759219824315) * 1000000000000000 + 749017580159391) * 1000000000000000 + 936174909699395) * 1000000000000000 + 467986794988124) * 1000000000000000 + 141245755426316) * 1000000000000000 + 375612293077567) * 1000000000000000 + 546159423613725) * 1000000000000000 + 304432862683683) * 1000000000000000 + 549063208847965) * 1000000000000000 + 339432089323026) * 1000000000000000 + 740401188737169) * 1000000000000000 + 124534870195714) * 1000000000000000 + 886251686857517) * 1000000000000000 + 569088023496626) * 1000000000000000 + 43122105663415) * 1000000000000000 + 463324828576505) * 1000000000000000 + 572597098589513) * 1000000000000000 + 703894587531608) * 1000000000000000 + 123973165487307) * 1000000000000000 + 987920985561439) * 1000000000000000 + 960809900701165) * 1000000000000000 + 757065439585029) * 1000000000000000 + 881281454071475) * 1000000000000000 + 25038449297323) * 1000000000000000 + 224520642649400) * 1000000000000000 + 779971540515401) * 1000000000000000 + 546726453468266) * 1000000000000000 + 297157025625351) * 1000000000000000 + 949110616350917) * 1000000000000000 + 905686533560541) * 1000000000000000 + 511483342794175) * 1000000000000000 + 418435239789207) * 1000000000000000 + 450686031082220) * 1000000000000000 + 411955490090264) * 1000000000000000 + 480086854578849) * 1000000000000000 + 849239895861650) * 1000000000000000 + 507186572195181) * 1000000000000000 + 223178846573593) * 1000000000000000 + 974242468840840) * 1000000000000000 + 710600921423211) * 1000000000000000 + 19587350112901) * 1000000000000000 + 215825754391939) * 1000000000000000 + 391743324647752) * 1000000000000000 + 314486091507127) * 1000000000000000 + 262744277678861) * 1000000000000000 + 348142775657081) * 1000000000000000 + 928560466501925) * 1000000000000000 + 837730663770286) * 1000000000000000 + 508882189366605) * 1000000000000000 + 162247825203584) * 1000000000000000 + 368750063962054) * 1000000000000000 + 232467189434780) * 1000000000000000 + 905108823930083) * 1000000000000000 + 744323718428748) * 1000000000000000 + 926925273617041) * 1000000000000000 + 449238188367840) * 1000000000000000 + 924092740937037) * 1000000000000000 + 590234707319508) * 1000000000000000 + 642079929038996) * 1000000000000000 + 105584916055104) * 1000000000000000 + 53074270165110) * 1000000000000000 + 134234562455474) * 1000000000000000 + 715999874007637) * 1000000000000000 + 363847303023275) * 1000000000000000 + 101233649817559) * 1000000000000000 + 736379838885045) * 1000000000000000 + 909606369883683) * 1000000000000000 + 68567127137671) * 1000000000000000 + 216123870852284) * 1000000000000000 + 556225442436621) * 1000000000000000 + 785394864252758) * 1000000000000000 + 327062372850338) * 1000000000000000 + 403335829657211) * 1000000000000000 + 419527605870582) * 1000000000000000 + 814982460427564) * 1000000000000000 + 183484857957429) * 1000000000000000 + 793837722629414) * 1000000000000000 + 146012111563875) * 1000000000000000 + 353980352690872) * 1000000000000000 + 395631532418515) * 1000000000000000 + 96269724833259) * 1000000000000000 + 557127193457391) * 1000000000000000 + 498258522888396) * 1000000000000000 + 65943580144830) * 1000000000000000 + 390344040978395) * 1000000000000000 + 5007488224457) * 1000000000000000 + 126636254538825) * 1000000000000000 + 538632344332511) * 1000000000000000 + 807203073466430) * 1000000000000000 + 262709997662560) * 1000000000000000 + 868609495041008) * 1000000000000000 + 23339657992297) * 1000000000000000 + 69516543809096) * 1000000000000000 + 29535862908508)
  | 6 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1040240 * 1000000000000000 + 404932753680990) * 1000000000000000 + 62358343934757) * 1000000000000000 + 616313576904668) * 1000000000000000 + 673382039356813) * 1000000000000000 + 436998658161523) * 1000000000000000 + 575876824185573) * 1000000000000000 + 254928421812670) * 1000000000000000 + 29266672017492) * 1000000000000000 + 490284880960581) * 1000000000000000 + 384163328305687) * 1000000000000000 + 194186227550599) * 1000000000000000 + 85757206219825) * 1000000000000000 + 730319514491192) * 1000000000000000 + 336058940876419) * 1000000000000000 + 121582378052383) * 1000000000000000 + 146066826779786) * 1000000000000000 + 595215297125514) * 1000000000000000 + 410991444600745) * 1000000000000000 + 500571833789372) * 1000000000000000 + 453202818782869) * 1000000000000000 + 519403037482676) * 1000000000000000 + 195899540102077) * 1000000000000000 + 340668976642597) * 1000000000000000 + 151526293661575) * 1000000000000000 + 324028322498056) * 1000000000000000 + 587962260097409) * 1000000000000000 + 416418230329836) * 1000000000000000 + 5666301204943) * 1000000000000000 + 689008054100379) * 1000000000000000 + 708787246326459) * 1000000000000000 + 166227407537988) * 1000000000000000 + 274771981633858) * 1000000000000000 + 566623397231066) * 1000000000000000 + 510772693544133) * 1000000000000000 + 853261396883272) * 1000000000000000 + 581506107541998) * 1000000000000000 + 879298314674829) * 1000000000000000 + 408357746999394) * 1000000000000000 + 345570845447075) * 1000000000000000 + 784645853560966) * 1000000000000000 + 459407198421586) * 1000000000000000 + 477531902630233) * 1000000000000000 + 539665805696561) * 1000000000000000 + 508495452784028) * 1000000000000000 + 596937302572073) * 1000000000000000 + 570280777600750) * 1000000000000000 + 388373432693920) * 1000000000000000 + 47197410303525) * 1000000000000000 + 367936648742208) * 1000000000000000 + 596286689250979) * 1000000000000000 + 632793086011124) * 1000000000000000 + 517630987986177) * 1000000000000000 + 191196468921079) * 1000000000000000 + 155914769010998) * 1000000000000000 + 311365625420964) * 1000000000000000 + 286628542728696) * 1000000000000000 + 616623749715511) * 1000000000000000 + 323144793125967) * 1000000000000000 + 54377399297155) * 1000000000000000 + 113421210165826) * 1000000000000000 + 392555903153110) * 1000000000000000 + 338864821151403) * 1000000000000000 + 633421252333250) * 1000000000000000 + 689871733183305) * 1000000000000000 + 25846690530440) * 1000000000000000 + 889670637434560) * 1000000000000000 + 688829057373453) * 1000000000000000 + 658119622704099) * 1000000000000000 + 888063708052954) * 1000000000000000 + 280811899966361) * 1000000000000000 + 741058173832492) * 1000000000000000 + 61448662035707) * 1000000000000000 + 276204390351514) * 1000000000000000 + 830266398679238) * 1000000000000000 + 138607078019543) * 1000000000000000 + 76800706477981) * 1000000000000000 + 632450355239929) * 1000000000000000 + 445935686926708) * 1000000000000000 + 843228421839282) * 1000000000000000 + 438234718567329) * 1000000000000000 + 431237238740300) * 1000000000000000 + 841991036971646) * 1000000000000000 + 718956543919375) * 1000000000000000 + 817683704521940) * 1000000000000000 + 814185067353819) * 1000000000000000 + 683212040880189) * 1000000000000000 + 776312405317495) * 1000000000000000 + 769635789550077) * 1000000000000000 + 148617165228504) * 1000000000000000 + 320911455125043) * 1000000000000000 + 793244851754991) * 1000000000000000 + 168874511206066) * 1000000000000000 + 512395774452732) * 1000000000000000 + 458808948390729) * 1000000000000000 + 990154313744543) * 1000000000000000 + 589146996441476) * 1000000000000000 + 240657479640495) * 1000000000000000 + 306432487209261) * 1000000000000000 + 354492324294760) * 1000000000000000 + 238168439052665) * 1000000000000000 + 264828537297059) * 1000000000000000 + 737313284165709) * 1000000000000000 + 964245629212581) * 1000000000000000 + 710720700393881) * 1000000000000000 + 379535954350788) * 1000000000000000 + 977595955043911) * 1000000000000000 + 88861977805827) * 1000000000000000 + 773554240036650) * 1000000000000000 + 867437544399822) * 1000000000000000 + 564969749650776) * 1000000000000000 + 174695512163518) * 1000000000000000 + 302712722605206) * 1000000000000000 + 636131237254587) * 1000000000000000 + 509725780640225) * 1000000000000000 + 344779872375598) * 1000000000000000 + 96877296110509) * 1000000000000000 + 721614504361268) * 1000000000000000 + 568444152999628) * 1000000000000000 + 75858806246998) * 1000000000000000 + 67557456635273) * 1000000000000000 + 271009224527453) * 1000000000000000 + 582729092108674) * 1000000000000000 + 371423934286564) * 1000000000000000 + 468271766263643) * 1000000000000000 + 76661335388265) * 1000000000000000 + 339842121176005) * 1000000000000000 + 258289805219450) * 1000000000000000 + 399399967366895) * 1000000000000000 + 284365557791466) * 1000000000000000 + 265351409116719) * 1000000000000000 + 997960321141574) * 1000000000000000 + 536815847153898) * 1000000000000000 + 484116086854188) * 1000000000000000 + 246412074950240) * 1000000000000000 + 508054101231670) * 1000000000000000 + 578373337846616) * 1000000000000000 + 642826045804355) * 1000000000000000 + 861076265956856) * 1000000000000000 + 325649986706208) * 1000000000000000 + 511934796929259) * 1000000000000000 + 54126619591342) * 1000000000000000 + 723580793501178) * 1000000000000000 + 642510169834142) * 1000000000000000 + 191623180212823) * 1000000000000000 + 904685976546342) * 1000000000000000 + 658726809732694) * 1000000000000000 + 566965951941086) * 1000000000000000 + 801020504365119) * 1000000000000000 + 927662683765348) * 1000000000000000 + 31583866810798) * 1000000000000000 + 767276229836627) * 1000000000000000 + 575012568735251) * 1000000000000000 + 968747886515727) * 1000000000000000 + 994452368847449) * 1000000000000000 + 495870479685904) * 1000000000000000 + 26970766871424) * 1000000000000000 + 750331195062134) * 1000000000000000 + 99854703528773) * 1000000000000000 + 740347935892934) * 1000000000000000 + 87519175626009) * 1000000000000000 + 796706799518173) * 1000000000000000 + 189831996078829) * 1000000000000000 + 519064737017807) * 1000000000000000 + 320939402939201)
  | 7 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((568042 * 1000000000000000 + 823598126917562) * 1000000000000000 + 869879344527188) * 1000000000000000 + 411712981429317) * 1000000000000000 + 692243000303292) * 1000000000000000 + 239139815034430) * 1000000000000000 + 404173020543238) * 1000000000000000 + 672515578503474) * 1000000000000000 + 504133374878856) * 1000000000000000 + 691382746218173) * 1000000000000000 + 491112759530359) * 1000000000000000 + 807129967578406) * 1000000000000000 + 282269442909123) * 1000000000000000 + 208536473127686) * 1000000000000000 + 790171499352765) * 1000000000000000 + 62547795101184) * 1000000000000000 + 810871810510328) * 1000000000000000 + 696184806991607) * 1000000000000000 + 330566469470767) * 1000000000000000 + 522693216002841) * 1000000000000000 + 239134473521240) * 1000000000000000 + 503727489336187) * 1000000000000000 + 115638103559637) * 1000000000000000 + 286304063015926) * 1000000000000000 + 454176348607883) * 1000000000000000 + 950459302392361) * 1000000000000000 + 877283716111731) * 1000000000000000 + 501504745280351) * 1000000000000000 + 132471956996097) * 1000000000000000 + 375397932720302) * 1000000000000000 + 438689935989042) * 1000000000000000 + 226412288712922) * 1000000000000000 + 892149124944999) * 1000000000000000 + 319685514309674) * 1000000000000000 + 77144396334491) * 1000000000000000 + 997521994809646) * 1000000000000000 + 951266021537935) * 1000000000000000 + 467524040486221) * 1000000000000000 + 18640300371657) * 1000000000000000 + 325697256967992) * 1000000000000000 + 888483553401208) * 1000000000000000 + 857023328949924) * 1000000000000000 + 373435964435522) * 1000000000000000 + 208483132266550) * 1000000000000000 + 754453351626958) * 1000000000000000 + 647884379321245) * 1000000000000000 + 311648797026121) * 1000000000000000 + 541691878091867) * 1000000000000000 + 897869199135067) * 1000000000000000 + 108952053885096) * 1000000000000000 + 924861834022372) * 1000000000000000 + 516061966677492) * 1000000000000000 + 359431688729917) * 1000000000000000 + 314163081455845) * 1000000000000000 + 263413516606954) * 1000000000000000 + 412632019491691) * 1000000000000000 + 262951264352199) * 1000000000000000 + 422671406810978) * 1000000000000000 + 36252052680010) * 1000000000000000 + 968476855800904) * 1000000000000000 + 419034220067569) * 1000000000000000 + 211609844961581) * 1000000000000000 + 396439891872950) * 1000000000000000 + 44503752145555) * 1000000000000000 + 586030376971907) * 1000000000000000 + 144196709030240) * 1000000000000000 + 295694044472859) * 1000000000000000 + 359842048414328) * 1000000000000000 + 301797238256797) * 1000000000000000 + 683933204774040) * 1000000000000000 + 545047359634155) * 1000000000000000 + 393278698093993) * 1000000000000000 + 378707087104128) * 1000000000000000 + 818108141916367) * 1000000000000000 + 443858226406275) * 1000000000000000 + 308292220577605) * 1000000000000000 + 163905388978486) * 1000000000000000 + 368982679343000) * 1000000000000000 + 530783146927407) * 1000000000000000 + 501914300041622) * 1000000000000000 + 216920567786544) * 1000000000000000 + 253350940156341) * 1000000000000000 + 635071795084976) * 1000000000000000 + 210735022744341) * 1000000000000000 + 32697856756258) * 1000000000000000 + 674616596862051) * 1000000000000000 + 923378865206733) * 1000000000000000 + 921613437658979) * 1000000000000000 + 287361573841245) * 1000000000000000 + 758749381543928) * 1000000000000000 + 627251240256800) * 1000000000000000 + 534147003321276) * 1000000000000000 + 237580766484803) * 1000000000000000 + 959835205685961) * 1000000000000000 + 92042534356608) * 1000000000000000 + 861796396924409) * 1000000000000000 + 620245257607594) * 1000000000000000 + 254218097414391) * 1000000000000000 + 127749226910550) * 1000000000000000 + 631765063501193) * 1000000000000000 + 835951094521718) * 1000000000000000 + 918740059090709) * 1000000000000000 + 568665797592650) * 1000000000000000 + 578629934586765) * 1000000000000000 + 41730524999195) * 1000000000000000 + 506882864219326) * 1000000000000000 + 382798816360257) * 1000000000000000 + 196342342088294) * 1000000000000000 + 34875847021607) * 1000000000000000 + 874388787551921) * 1000000000000000 + 991263026214205) * 1000000000000000 + 352600169790592) * 1000000000000000 + 199144609106918) * 1000000000000000 + 762947873801259) * 1000000000000000 + 169293612749151) * 1000000000000000 + 344698538904889) * 1000000000000000 + 998882732676043) * 1000000000000000 + 25741100025176) * 1000000000000000 + 498484068379934) * 1000000000000000 + 230302053545084) * 1000000000000000 + 606774369991486) * 1000000000000000 + 313165806058635) * 1000000000000000 + 452429348978556) * 1000000000000000 + 962304696784469) * 1000000000000000 + 78975375496691) * 1000000000000000 + 706447770583530) * 1000000000000000 + 678393625838143) * 1000000000000000 + 614794740996818) * 1000000000000000 + 568138466326286) * 1000000000000000 + 69202126573385) * 1000000000000000 + 414310798526738) * 1000000000000000 + 256233167764342) * 1000000000000000 + 166177160985309) * 1000000000000000 + 708194121284719) * 1000000000000000 + 860696362298273) * 1000000000000000 + 147940775657080) * 1000000000000000 + 823687673681294) * 1000000000000000 + 80854145665483) * 1000000000000000 + 981603673235503) * 1000000000000000 + 373370757022659) * 1000000000000000 + 488120035187836) * 1000000000000000 + 179573465282410) * 1000000000000000 + 405061425070929) * 1000000000000000 + 749362090682868) * 1000000000000000 + 636574704869271) * 1000000000000000 + 359665342948583) * 1000000000000000 + 824319894734184) * 1000000000000000 + 343499042790886) * 1000000000000000 + 984696453978706) * 1000000000000000 + 163666152882618) * 1000000000000000 + 941336897862893) * 1000000000000000 + 427022609944608) * 1000000000000000 + 272729093414036) * 1000000000000000 + 798918179962909) * 1000000000000000 + 675226402689260) * 1000000000000000 + 450951024044136) * 1000000000000000 + 863640549479681) * 1000000000000000 + 710133814495081) * 1000000000000000 + 6138191082085) * 1000000000000000 + 125036816628913) * 1000000000000000 + 297780272855964) * 1000000000000000 + 144052494219992) * 1000000000000000 + 219302672539975) * 1000000000000000 + 983394820272824) * 1000000000000000 + 998372085731572)
  | 8 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1428 * 1000000000000000 + 687644524896252) * 1000000000000000 + 814039828656449) * 1000000000000000 + 327927639506215) * 1000000000000000 + 278972125983509) * 1000000000000000 + 804362781331496) * 1000000000000000 + 349340075063711) * 1000000000000000 + 503394559601882) * 1000000000000000 + 198104059546719) * 1000000000000000 + 515293095704026) * 1000000000000000 + 834360995155296) * 1000000000000000 + 204315589725332) * 1000000000000000 + 721168254914740) * 1000000000000000 + 670830696981262) * 1000000000000000 + 133429688652310) * 1000000000000000 + 624305883660379) * 1000000000000000 + 925971065832791) * 1000000000000000 + 968707599347656) * 1000000000000000 + 658177274696336) * 1000000000000000 + 420439424767001) * 1000000000000000 + 926109482836434) * 1000000000000000 + 307447272747032) * 1000000000000000 + 127897570464859) * 1000000000000000 + 954464839572715) * 1000000000000000 + 616734587107004) * 1000000000000000 + 754031271551184) * 1000000000000000 + 747302145458993) * 1000000000000000 + 967152546035329) * 1000000000000000 + 571172094369939) * 1000000000000000 + 402935354795862) * 1000000000000000 + 585225849478725) * 1000000000000000 + 518128696356378) * 1000000000000000 + 4723586350075) * 1000000000000000 + 648640586356456) * 1000000000000000 + 755742719542379) * 1000000000000000 + 450637179290883) * 1000000000000000 + 395180825212118) * 1000000000000000 + 747859630966650) * 1000000000000000 + 189503680481984) * 1000000000000000 + 318170794700022) * 1000000000000000 + 61255508948308) * 1000000000000000 + 283273865019648) * 1000000000000000 + 60898809136764) * 1000000000000000 + 677968263041561) * 1000000000000000 + 703302573512147) * 1000000000000000 + 189089664207617) * 1000000000000000 + 389279727629571) * 1000000000000000 + 574212331444888) * 1000000000000000 + 287937405088122) * 1000000000000000 + 799547772945916) * 1000000000000000 + 87223563445906) * 1000000000000000 + 715942813786986) * 1000000000000000 + 665495221323236) * 1000000000000000 + 900925246752575) * 1000000000000000 + 876799069324839) * 1000000000000000 + 343210000397144) * 1000000000000000 + 678177594832685) * 1000000000000000 + 462809192763670) * 1000000000000000 + 85484983936852) * 1000000000000000 + 272009596792552) * 1000000000000000 + 477954807644975) * 1000000000000000 + 170257436192378) * 1000000000000000 + 895086499282407) * 1000000000000000 + 169585993043218) * 1000000000000000 + 10814324281758) * 1000000000000000 + 221010954468615) * 1000000000000000 + 302762472130186) * 1000000000000000 + 535970265061561) * 1000000000000000 + 339118896264283) * 1000000000000000 + 382600840470079) * 1000000000000000 + 664342878107089) * 1000000000000000 + 308159113095214) * 1000000000000000 + 673507762234615) * 1000000000000000 + 486767614414094) * 1000000000000000 + 369763221614541) * 1000000000000000 + 136196820817734) * 1000000000000000 + 552987660994942) * 1000000000000000 + 236683106674832) * 1000000000000000 + 572663740855650) * 1000000000000000 + 589587309358756) * 1000000000000000 + 837564678893840) * 1000000000000000 + 876128946239022) * 1000000000000000 + 55536526736002) * 1000000000000000 + 262108789581819) * 1000000000000000 + 146837642061336) * 1000000000000000 + 185898740226174) * 1000000000000000 + 127289113596972) * 1000000000000000 + 947605877114694) * 1000000000000000 + 972920684179085) * 1000000000000000 + 139091160362339) * 1000000000000000 + 499112562180209) * 1000000000000000 + 867012825757560) * 1000000000000000 + 300232983800042) * 1000000000000000 + 122081057150847) * 1000000000000000 + 39753035809775) * 1000000000000000 + 958630872048683) * 1000000000000000 + 693258424398928) * 1000000000000000 + 353448042906027) * 1000000000000000 + 202339072978758) * 1000000000000000 + 83501041896838) * 1000000000000000 + 518837779072433) * 1000000000000000 + 931516307859479) * 1000000000000000 + 488922683459831) * 1000000000000000 + 401737546717883) * 1000000000000000 + 776278945796688) * 1000000000000000 + 325313296838776) * 1000000000000000 + 246840402114412) * 1000000000000000 + 244202670353992) * 1000000000000000 + 491922831939603) * 1000000000000000 + 706374574823075) * 1000000000000000 + 201051407678637) * 1000000000000000 + 970466597262969) * 1000000000000000 + 772319998852992) * 1000000000000000 + 960381374146049) * 1000000000000000 + 106887055589331) * 1000000000000000 + 566103339055320) * 1000000000000000 + 825875906112963) * 1000000000000000 + 248321056872681) * 1000000000000000 + 847778501762895) * 1000000000000000 + 488773962246664) * 1000000000000000 + 76229905296729) * 1000000000000000 + 758689616045931) * 1000000000000000 + 104811222012611) * 1000000000000000 + 144034520135913) * 1000000000000000 + 178991025520390) * 1000000000000000 + 704640636886107) * 1000000000000000 + 521075484384276) * 1000000000000000 + 5082691264368) * 1000000000000000 + 646897400650706) * 1000000000000000 + 391629790044419) * 1000000000000000 + 729932124057281) * 1000000000000000 + 897201535875637) * 1000000000000000 + 283870435143009) * 1000000000000000 + 271609873186463) * 1000000000000000 + 435042883322983) * 1000000000000000 + 51717205241633) * 1000000000000000 + 415915115189171) * 1000000000000000 + 952038873937102) * 1000000000000000 + 82346119175184) * 1000000000000000 + 881962139416489) * 1000000000000000 + 398534695252803) * 1000000000000000 + 348127888631670) * 1000000000000000 + 778543871309429) * 1000000000000000 + 645921355657152) * 1000000000000000 + 204721804809201) * 1000000000000000 + 454980160017619) * 1000000000000000 + 794079051553506) * 1000000000000000 + 934064927170222) * 1000000000000000 + 982293882252532) * 1000000000000000 + 254302401532609) * 1000000000000000 + 916607352802968) * 1000000000000000 + 843012264055775) * 1000000000000000 + 344815193726694) * 1000000000000000 + 933257444700529) * 1000000000000000 + 411385069596299) * 1000000000000000 + 925804829722724) * 1000000000000000 + 512527542121332) * 1000000000000000 + 343226644730848) * 1000000000000000 + 525224130381375) * 1000000000000000 + 987471971534985) * 1000000000000000 + 942879014075328) * 1000000000000000 + 91645996877488) * 1000000000000000 + 926945004877255) * 1000000000000000 + 936980781528538) * 1000000000000000 + 973368963495717)
  | 9 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((8522 * 1000000000000000 + 510790694105856) * 1000000000000000 + 721262016983685) * 1000000000000000 + 529657779085095) * 1000000000000000 + 836876275661905) * 1000000000000000 + 871006824645408) * 1000000000000000 + 821173677913778) * 1000000000000000 + 209557050035358) * 1000000000000000 + 960926033450503) * 1000000000000000 + 717763831168937) * 1000000000000000 + 141024952047369) * 1000000000000000 + 44051251564356) * 1000000000000000 + 357958094573140) * 1000000000000000 + 830532286347297) * 1000000000000000 + 313625686641270) * 1000000000000000 + 955018940329712) * 1000000000000000 + 213379569668016) * 1000000000000000 + 839611835950708) * 1000000000000000 + 67785221176466) * 1000000000000000 + 515339139987019) * 1000000000000000 + 935827882259353) * 1000000000000000 + 919454214042774) * 1000000000000000 + 588642425710138) * 1000000000000000 + 881629643722080) * 1000000000000000 + 365818826295447) * 1000000000000000 + 299786149234433) * 1000000000000000 + 135923978320987) * 1000000000000000 + 381065685788552) * 1000000000000000 + 309130092294089) * 1000000000000000 + 86368242567567) * 1000000000000000 + 4116645131827) * 1000000000000000 + 662007211677286) * 1000000000000000 + 452943334857990) * 1000000000000000 + 299890326261220) * 1000000000000000 + 641211233820329) * 1000000000000000 + 128316040374982) * 1000000000000000 + 772414488143799) * 1000000000000000 + 527245286358936) * 1000000000000000 + 185311801926249) * 1000000000000000 + 976344941565830) * 1000000000000000 + 478782114099611) * 1000000000000000 + 690047804822672) * 1000000000000000 + 427113180878469) * 1000000000000000 + 110251297744738) * 1000000000000000 + 828497950014670) * 1000000000000000 + 469427505855785) * 1000000000000000 + 861268736487025) * 1000000000000000 + 835418980703299) * 1000000000000000 + 71256230474679) * 1000000000000000 + 650786049391068) * 1000000000000000 + 425682140947429) * 1000000000000000 + 376781292502246) * 1000000000000000 + 980844142658074) * 1000000000000000 + 864911626891840) * 1000000000000000 + 294299183723035) * 1000000000000000 + 577384369823166) * 1000000000000000 + 895440925757020) * 1000000000000000 + 464054322431609) * 1000000000000000 + 729231060277553) * 1000000000000000 + 200661532421794) * 1000000000000000 + 122721699792506) * 1000000000000000 + 405922515737056) * 1000000000000000 + 894335368601442) * 1000000000000000 + 653345545168342) * 1000000000000000 + 312268264050050) * 1000000000000000 + 243167219736650) * 1000000000000000 + 563661805297114) * 1000000000000000 + 874426538959831) * 1000000000000000 + 776568656377479) * 1000000000000000 + 807359167263284) * 1000000000000000 + 513707734594200) * 1000000000000000 + 95977742643231) * 1000000000000000 + 452888120885791) * 1000000000000000 + 762227341259294) * 1000000000000000 + 699676124861125) * 1000000000000000 + 108299553740009) * 1000000000000000 + 876899246209364) * 1000000000000000 + 239786019033623) * 1000000000000000 + 34810737960636) * 1000000000000000 + 610104137527808) * 1000000000000000 + 846802436630433) * 1000000000000000 + 831423037321951) * 1000000000000000 + 93167108594525) * 1000000000000000 + 784481648491520) * 1000000000000000 + 372078503267132) * 1000000000000000 + 241770010218622) * 1000000000000000 + 429000863104782) * 1000000000000000 + 370957647685722) * 1000000000000000 + 383040404433534) * 1000000000000000 + 604400594997505) * 1000000000000000 + 996108944008853) * 1000000000000000 + 982146878880802) * 1000000000000000 + 719005305413640) * 1000000000000000 + 600752211410374) * 1000000000000000 + 114071183159486) * 1000000000000000 + 614368940822717) * 1000000000000000 + 828961662734440) * 1000000000000000 + 674412747950071) * 1000000000000000 + 234800105961420) * 1000000000000000 + 349813851605892) * 1000000000000000 + 382450754929227) * 1000000000000000 + 214291490152093) * 1000000000000000 + 325902529444780) * 1000000000000000 + 784288341042117) * 1000000000000000 + 439545106111308) * 1000000000000000 + 286239280038872) * 1000000000000000 + 989805007475998) * 1000000000000000 + 988957663950420) * 1000000000000000 + 743268505264752) * 1000000000000000 + 911739481114147) * 1000000000000000 + 963468987004988) * 1000000000000000 + 102144073049792) * 1000000000000000 + 105590971300895) * 1000000000000000 + 560998743737444) * 1000000000000000 + 498937575630874) * 1000000000000000 + 249355042332880) * 1000000000000000 + 341901796363093) * 1000000000000000 + 50036940578549) * 1000000000000000 + 63277402219836) * 1000000000000000 + 919644400547131) * 1000000000000000 + 671433954247906) * 1000000000000000 + 510212822750670) * 1000000000000000 + 26412243627882) * 1000000000000000 + 615106661604645) * 1000000000000000 + 451007447670458) * 1000000000000000 + 228103460502688) * 1000000000000000 + 251882033498499) * 1000000000000000 + 391166520812920) * 1000000000000000 + 414563089203738) * 1000000000000000 + 527812382446092) * 1000000000000000 + 824426562862162) * 1000000000000000 + 654698434557751) * 1000000000000000 + 171596476960368) * 1000000000000000 + 201016434638240) * 1000000000000000 + 804547146788513) * 1000000000000000 + 280886197162298) * 1000000000000000 + 385245269958708) * 1000000000000000 + 350124567324202) * 1000000000000000 + 410854708808779) * 1000000000000000 + 835369499156838) * 1000000000000000 + 266124312967082) * 1000000000000000 + 720445412123450) * 1000000000000000 + 447228471233422) * 1000000000000000 + 438333838794812) * 1000000000000000 + 793837204268053) * 1000000000000000 + 463782689192876) * 1000000000000000 + 914977388646753) * 1000000000000000 + 425616065069680) * 1000000000000000 + 699551005920083) * 1000000000000000 + 636432589122889) * 1000000000000000 + 983011969978592) * 1000000000000000 + 107310650818204) * 1000000000000000 + 96636835069229) * 1000000000000000 + 648765810483029) * 1000000000000000 + 126503154483855) * 1000000000000000 + 247295338546769) * 1000000000000000 + 808658472511231) * 1000000000000000 + 142320149561537) * 1000000000000000 + 424825786356857) * 1000000000000000 + 817675320384026) * 1000000000000000 + 878325573162204) * 1000000000000000 + 495826417683406) * 1000000000000000 + 115489630309287) * 1000000000000000 + 117880467454286) * 1000000000000000 + 424457125921108)
  | 10 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((25264 * 1000000000000000 + 828743628280690) * 1000000000000000 + 121577664548321) * 1000000000000000 + 15442488940031) * 1000000000000000 + 66793954413940) * 1000000000000000 + 51818245958956) * 1000000000000000 + 698043191387502) * 1000000000000000 + 256227648112770) * 1000000000000000 + 614904698223408) * 1000000000000000 + 78505352322115) * 1000000000000000 + 422576310640222) * 1000000000000000 + 538374176120313) * 1000000000000000 + 165785378824967) * 1000000000000000 + 817159198177827) * 1000000000000000 + 645908725735990) * 1000000000000000 + 925970169428739) * 1000000000000000 + 680611407360482) * 1000000000000000 + 927564852657817) * 1000000000000000 + 121573517220888) * 1000000000000000 + 525634700600121) * 1000000000000000 + 217308320081792) * 1000000000000000 + 740165781508461) * 1000000000000000 + 683958289124226) * 1000000000000000 + 585013289803890) * 1000000000000000 + 809126922958054) * 1000000000000000 + 728833360335400) * 1000000000000000 + 457277078599924) * 1000000000000000 + 575916932034371) * 1000000000000000 + 490850052536931) * 1000000000000000 + 97104798390205) * 1000000000000000 + 620039608927967) * 1000000000000000 + 662322850232591) * 1000000000000000 + 869469091065011) * 1000000000000000 + 788710087333212) * 1000000000000000 + 912480990109733) * 1000000000000000 + 464425413931472) * 1000000000000000 + 637171004625380) * 1000000000000000 + 873444427622874) * 1000000000000000 + 589213646581249) * 1000000000000000 + 210906643263704) * 1000000000000000 + 341776543145567) * 1000000000000000 + 55496125639065) * 1000000000000000 + 283767361620656) * 1000000000000000 + 540518552902330) * 1000000000000000 + 83672776574479) * 1000000000000000 + 773840887439217) * 1000000000000000 + 881328026376322) * 1000000000000000 + 712535734912582) * 1000000000000000 + 411619377304392) * 1000000000000000 + 455399859211745) * 1000000000000000 + 789950171202599) * 1000000000000000 + 634677483391851) * 1000000000000000 + 443685358835618) * 1000000000000000 + 251493367891417) * 1000000000000000 + 107558754204707) * 1000000000000000 + 945452222316841) * 1000000000000000 + 503091505777951) * 1000000000000000 + 980218520001798) * 1000000000000000 + 826933948919622) * 1000000000000000 + 751807097437043) * 1000000000000000 + 874410346948536) * 1000000000000000 + 665380369879207) * 1000000000000000 + 639593546620610) * 1000000000000000 + 652266901938076) * 1000000000000000 + 991796323301154) * 1000000000000000 + 327175708250874) * 1000000000000000 + 101857001464954) * 1000000000000000 + 235528534792412) * 1000000000000000 + 241522217254883) * 1000000000000000 + 731997420351881) * 1000000000000000 + 861050872488694) * 1000000000000000 + 388466396362769) * 1000000000000000 + 310602335870593) * 1000000000000000 + 610408186183886) * 1000000000000000 + 475996527394076) * 1000000000000000 + 797429860692230) * 1000000000000000 + 135599630082692) * 1000000000000000 + 627029853709607) * 1000000000000000 + 172275061141496) * 1000000000000000 + 37892215448509) * 1000000000000000 + 876319269400885) * 1000000000000000 + 556579993110702) * 1000000000000000 + 401502532435268) * 1000000000000000 + 231972334452339) * 1000000000000000 + 204050957094944) * 1000000000000000 + 378825602834243) * 1000000000000000 + 438568625543564) * 1000000000000000 + 744617528177252) * 1000000000000000 + 612057523490219) * 1000000000000000 + 278113593744237) * 1000000000000000 + 669059203652239) * 1000000000000000 + 612427609415752) * 1000000000000000 + 28808631049648) * 1000000000000000 + 25172480957553) * 1000000000000000 + 373336784854446) * 1000000000000000 + 362962516780661) * 1000000000000000 + 25896831644963) * 1000000000000000 + 881037685269681) * 1000000000000000 + 630522263970897) * 1000000000000000 + 641060319111924) * 1000000000000000 + 327821059396124) * 1000000000000000 + 419826402833030) * 1000000000000000 + 289126215513334) * 1000000000000000 + 748852076913439) * 1000000000000000 + 475583942315693) * 1000000000000000 + 662082783534609) * 1000000000000000 + 67725161469947) * 1000000000000000 + 402472692681496) * 1000000000000000 + 458427667679865) * 1000000000000000 + 788470884542002) * 1000000000000000 + 615933800009185) * 1000000000000000 + 162172135390943) * 1000000000000000 + 907899232219095) * 1000000000000000 + 866827663718251) * 1000000000000000 + 438930234155035) * 1000000000000000 + 322703129756170) * 1000000000000000 + 760729547887046) * 1000000000000000 + 745354775206123) * 1000000000000000 + 897498740460682) * 1000000000000000 + 243464746284627) * 1000000000000000 + 133749083771499) * 1000000000000000 + 21218632163686) * 1000000000000000 + 96191613795554) * 1000000000000000 + 102744253130346) * 1000000000000000 + 536361770193896) * 1000000000000000 + 771721649292004) * 1000000000000000 + 656934664004781) * 1000000000000000 + 617152834491960) * 1000000000000000 + 512346033765582) * 1000000000000000 + 244158466712255) * 1000000000000000 + 450585322082724) * 1000000000000000 + 549890574292973) * 1000000000000000 + 602655029729999) * 1000000000000000 + 131520392046993) * 1000000000000000 + 962416821129426) * 1000000000000000 + 305643451551176) * 1000000000000000 + 378402748383509) * 1000000000000000 + 433294229516994) * 1000000000000000 + 758959488402552) * 1000000000000000 + 303119225423900) * 1000000000000000 + 473887477516626) * 1000000000000000 + 112631420223818) * 1000000000000000 + 949835170868600) * 1000000000000000 + 596707523612206) * 1000000000000000 + 442293476732081) * 1000000000000000 + 329750407222801) * 1000000000000000 + 325239078677419) * 1000000000000000 + 165590125760521) * 1000000000000000 + 981284532614559) * 1000000000000000 + 692071542365865) * 1000000000000000 + 878941989294740) * 1000000000000000 + 17575946715398) * 1000000000000000 + 647345093488410) * 1000000000000000 + 601956423853274) * 1000000000000000 + 812723026168160) * 1000000000000000 + 626198105315636) * 1000000000000000 + 102691973093141) * 1000000000000000 + 739770813943858) * 1000000000000000 + 230947949298317) * 1000000000000000 + 255187857630160) * 1000000000000000 + 914692581918674) * 1000000000000000 + 412109461655815) * 1000000000000000 + 796446697756111) * 1000000000000000 + 320106489461338) * 1000000000000000 + 4532955709440)
  | 11 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((137 * 1000000000000000 + 331603545165680) * 1000000000000000 + 496195128631763) * 1000000000000000 + 584172195893059) * 1000000000000000 + 135211807164922) * 1000000000000000 + 942724368379210) * 1000000000000000 + 610996729692509) * 1000000000000000 + 611849872440084) * 1000000000000000 + 847198685520974) * 1000000000000000 + 667518293247911) * 1000000000000000 + 49161571545860) * 1000000000000000 + 598748279517721) * 1000000000000000 + 206818330475805) * 1000000000000000 + 956289915996507) * 1000000000000000 + 887146243842759) * 1000000000000000 + 66047873980153) * 1000000000000000 + 834613702256981) * 1000000000000000 + 461333802967339) * 1000000000000000 + 963901056348720) * 1000000000000000 + 638526687667241) * 1000000000000000 + 464163345428425) * 1000000000000000 + 866712230697091) * 1000000000000000 + 92164697064644) * 1000000000000000 + 296007108910193) * 1000000000000000 + 755255328475708) * 1000000000000000 + 231213764143608) * 1000000000000000 + 884377760355280) * 1000000000000000 + 359011985642071) * 1000000000000000 + 259877130672500) * 1000000000000000 + 92536728094831) * 1000000000000000 + 854359109500661) * 1000000000000000 + 27011430891050) * 1000000000000000 + 754491416437142) * 1000000000000000 + 650659631930931) * 1000000000000000 + 730913298173316) * 1000000000000000 + 658210075193201) * 1000000000000000 + 207714084222542) * 1000000000000000 + 425649290876411) * 1000000000000000 + 282661549799731) * 1000000000000000 + 187992620727926) * 1000000000000000 + 932153128100625) * 1000000000000000 + 187946489652911) * 1000000000000000 + 943824568041416) * 1000000000000000 + 802286730740648) * 1000000000000000 + 844532457449711) * 1000000000000000 + 413295413438987) * 1000000000000000 + 298696138500713) * 1000000000000000 + 114869163655841) * 1000000000000000 + 198509706140477) * 1000000000000000 + 93686542869532) * 1000000000000000 + 482107059627097) * 1000000000000000 + 934979948319898) * 1000000000000000 + 19109079491406) * 1000000000000000 + 534093593248727) * 1000000000000000 + 496578943800740) * 1000000000000000 + 912293569614618) * 1000000000000000 + 738194345122819) * 1000000000000000 + 737073729775411) * 1000000000000000 + 6080266686717) * 1000000000000000 + 227622343087766) * 1000000000000000 + 463890531989511) * 1000000000000000 + 83791177959225) * 1000000000000000 + 963543698685037) * 1000000000000000 + 776075686230964) * 1000000000000000 + 961833929366125) * 1000000000000000 + 702560515633236) * 1000000000000000 + 341615896492543) * 1000000000000000 + 757373923893144) * 1000000000000000 + 227471369035513) * 1000000000000000 + 626828729799358) * 1000000000000000 + 853026998412720) * 1000000000000000 + 356434809749281) * 1000000000000000 + 506867574425941) * 1000000000000000 + 457596142000340) * 1000000000000000 + 610029611835502) * 1000000000000000 + 609010316431601) * 1000000000000000 + 969421097660973) * 1000000000000000 + 574690426155793) * 1000000000000000 + 414067714512280) * 1000000000000000 + 688658202419721) * 1000000000000000 + 990581750552327) * 1000000000000000 + 38763702653967) * 1000000000000000 + 724435583187678) * 1000000000000000 + 950499072954133) * 1000000000000000 + 758308315960828) * 1000000000000000 + 919613009809480) * 1000000000000000 + 396113739133722) * 1000000000000000 + 481401423332381) * 1000000000000000 + 230433885481115) * 1000000000000000 + 399408353093198) * 1000000000000000 + 142947378641807) * 1000000000000000 + 169775618915746) * 1000000000000000 + 213793192031227) * 1000000000000000 + 445995560484000) * 1000000000000000 + 457345812463601) * 1000000000000000 + 578367938477725) * 1000000000000000 + 922324997892639) * 1000000000000000 + 372074038522481) * 1000000000000000 + 589100458019020) * 1000000000000000 + 435754973302474) * 1000000000000000 + 243068802242163) * 1000000000000000 + 220149033962301) * 1000000000000000 + 295833647019339) * 1000000000000000 + 315232045960896) * 1000000000000000 + 932760447173287) * 1000000000000000 + 20626359981894) * 1000000000000000 + 456482512233257) * 1000000000000000 + 192460562630768) * 1000000000000000 + 80044516854629) * 1000000000000000 + 85468558194906) * 1000000000000000 + 443390391887831) * 1000000000000000 + 60604750229241) * 1000000000000000 + 450094024672455) * 1000000000000000 + 437971399906233) * 1000000000000000 + 729529453621691) * 1000000000000000 + 966005284653496) * 1000000000000000 + 399001082858326) * 1000000000000000 + 614125786301866) * 1000000000000000 + 736827947815034) * 1000000000000000 + 617859400845161) * 1000000000000000 + 153588982747971) * 1000000000000000 + 575098901714575) * 1000000000000000 + 944769241658868) * 1000000000000000 + 811139544247661) * 1000000000000000 + 645779043585673) * 1000000000000000 + 883586129692246) * 1000000000000000 + 326386931390679) * 1000000000000000 + 306960582282349) * 1000000000000000 + 30983565896969) * 1000000000000000 + 693569356572999) * 1000000000000000 + 204975441105142) * 1000000000000000 + 422928638346789) * 1000000000000000 + 203283248792817) * 1000000000000000 + 87611526886036) * 1000000000000000 + 564150102758758) * 1000000000000000 + 744118368558257) * 1000000000000000 + 401360341404518) * 1000000000000000 + 174978370197117) * 1000000000000000 + 947016904476865) * 1000000000000000 + 967116690777012) * 1000000000000000 + 245711930123413) * 1000000000000000 + 228098495517328) * 1000000000000000 + 967190563390678) * 1000000000000000 + 181398049378985) * 1000000000000000 + 119589380981336) * 1000000000000000 + 936537374143728) * 1000000000000000 + 505547102581328) * 1000000000000000 + 658241987412883) * 1000000000000000 + 193608639559323) * 1000000000000000 + 569249265660607) * 1000000000000000 + 430508288644874) * 1000000000000000 + 676876210507454) * 1000000000000000 + 750519687485677) * 1000000000000000 + 188008404419408) * 1000000000000000 + 20556655340908) * 1000000000000000 + 716395181847526) * 1000000000000000 + 877317253666035) * 1000000000000000 + 430819466986278) * 1000000000000000 + 393173528865921) * 1000000000000000 + 749671034036515) * 1000000000000000 + 672550424694895) * 1000000000000000 + 583231514085171) * 1000000000000000 + 222540749215971) * 1000000000000000 + 944921219651075) * 1000000000000000 + 801059227074742)
  | 12 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((350 * 1000000000000000 + 20374911508398) * 1000000000000000 + 78517445477633) * 1000000000000000 + 901283271265072) * 1000000000000000 + 727573682894412) * 1000000000000000 + 977907159107187) * 1000000000000000 + 110002564413806) * 1000000000000000 + 212396515138371) * 1000000000000000 + 505149839622993) * 1000000000000000 + 580617379971006) * 1000000000000000 + 71470586035122) * 1000000000000000 + 271360551012701) * 1000000000000000 + 215035754150196) * 1000000000000000 + 739509670269689) * 1000000000000000 + 400859700613919) * 1000000000000000 + 948116368249099) * 1000000000000000 + 550821312994426) * 1000000000000000 + 848109212403174) * 1000000000000000 + 659595114252964) * 1000000000000000 + 955816778544384) * 1000000000000000 + 937508341897202) * 1000000000000000 + 528464814275642) * 1000000000000000 + 986476731525648) * 1000000000000000 + 72167299997868) * 1000000000000000 + 222288167222909) * 1000000000000000 + 660375760565895) * 1000000000000000 + 673455729693476) * 1000000000000000 + 622491479452930) * 1000000000000000 + 376440963689126) * 1000000000000000 + 450983704622721) * 1000000000000000 + 717234388844594) * 1000000000000000 + 355233234208814) * 1000000000000000 + 586334456272645) * 1000000000000000 + 399204137657560) * 1000000000000000 + 658429991977993) * 1000000000000000 + 686236665210638) * 1000000000000000 + 858467158417273) * 1000000000000000 + 177239960495830) * 1000000000000000 + 150472278082002) * 1000000000000000 + 669957528362336) * 1000000000000000 + 871589290740755) * 1000000000000000 + 195600758505203) * 1000000000000000 + 277087424671229) * 1000000000000000 + 869323116872508) * 1000000000000000 + 454571880207747) * 1000000000000000 + 511232218248206) * 1000000000000000 + 661017539008168) * 1000000000000000 + 350817563751733) * 1000000000000000 + 84133554180777) * 1000000000000000 + 792059897685122) * 1000000000000000 + 281107899498044) * 1000000000000000 + 161184855826537) * 1000000000000000 + 905671868653277) * 1000000000000000 + 787504566117017) * 1000000000000000 + 866588890088812) * 1000000000000000 + 659347384446786) * 1000000000000000 + 979146131720576) * 1000000000000000 + 744954408285852) * 1000000000000000 + 650199790222527) * 1000000000000000 + 390782119786314) * 1000000000000000 + 904906542117960) * 1000000000000000 + 490242952431771) * 1000000000000000 + 871649474239100) * 1000000000000000 + 882928546758258) * 1000000000000000 + 713224143091670) * 1000000000000000 + 764522622517030) * 1000000000000000 + 783447159860752) * 1000000000000000 + 440596987780107) * 1000000000000000 + 883677206076637) * 1000000000000000 + 167067503063390) * 1000000000000000 + 267218700880841) * 1000000000000000 + 160363378838201) * 1000000000000000 + 238271594637813) * 1000000000000000 + 108324075779959) * 1000000000000000 + 767501810319329) * 1000000000000000 + 417666150399449) * 1000000000000000 + 674760217294734) * 1000000000000000 + 397577601944406) * 1000000000000000 + 948674322482949) * 1000000000000000 + 487064392610773) * 1000000000000000 + 763562268960869) * 1000000000000000 + 160648241377727) * 1000000000000000 + 295203809536142) * 1000000000000000 + 711326191998513) * 1000000000000000 + 201387315211877) * 1000000000000000 + 5344367357918) * 1000000000000000 + 733540078894777) * 1000000000000000 + 865105495695654) * 1000000000000000 + 179670056320328) * 1000000000000000 + 651793998927823) * 1000000000000000 + 618314909176209) * 1000000000000000 + 926687913093845) * 1000000000000000 + 546131583310577) * 1000000000000000 + 480734411884090) * 1000000000000000 + 589839835880687) * 1000000000000000 + 303243313266035) * 1000000000000000 + 380910258868931) * 1000000000000000 + 399687586542271) * 1000000000000000 + 115068932864575) * 1000000000000000 + 265806540604255) * 1000000000000000 + 358715253574475) * 1000000000000000 + 707295701017330) * 1000000000000000 + 807284608365277) * 1000000000000000 + 922321993851922) * 1000000000000000 + 992393629709860) * 1000000000000000 + 277858902154981) * 1000000000000000 + 966950056333127) * 1000000000000000 + 240652240808924) * 1000000000000000 + 771815006874595) * 1000000000000000 + 984417938064023) * 1000000000000000 + 612922507871336) * 1000000000000000 + 959742179282976) * 1000000000000000 + 829023858743549) * 1000000000000000 + 361148193608724) * 1000000000000000 + 490660445027447) * 1000000000000000 + 191605907837317) * 1000000000000000 + 429613294454565) * 1000000000000000 + 129171857974198) * 1000000000000000 + 762504670247144) * 1000000000000000 + 516241039714567) * 1000000000000000 + 172386048357537) * 1000000000000000 + 608984678716156) * 1000000000000000 + 402351226936923) * 1000000000000000 + 295299425744717) * 1000000000000000 + 993661524481428) * 1000000000000000 + 228893448775331) * 1000000000000000 + 603328255801526) * 1000000000000000 + 5506166958924) * 1000000000000000 + 520359424117277) * 1000000000000000 + 962329760196099) * 1000000000000000 + 886843196433198) * 1000000000000000 + 197143364314036) * 1000000000000000 + 474391124950288) * 1000000000000000 + 504558517697113) * 1000000000000000 + 971997542153850) * 1000000000000000 + 532819030457445) * 1000000000000000 + 112003879507802) * 1000000000000000 + 587102705245216) * 1000000000000000 + 54364098928508) * 1000000000000000 + 163565520957541) * 1000000000000000 + 331852322881816) * 1000000000000000 + 548714269217096) * 1000000000000000 + 774763270514205) * 1000000000000000 + 847148381065975) * 1000000000000000 + 179108782214299) * 1000000000000000 + 355814409972913) * 1000000000000000 + 853556320974232) * 1000000000000000 + 247406239829445) * 1000000000000000 + 304872387724160) * 1000000000000000 + 583436526117021) * 1000000000000000 + 830486261852700) * 1000000000000000 + 135017975440479) * 1000000000000000 + 540307942892915) * 1000000000000000 + 475436558626702) * 1000000000000000 + 876102537292906) * 1000000000000000 + 385705740264374) * 1000000000000000 + 226862364491904) * 1000000000000000 + 231710059390744) * 1000000000000000 + 621338927850795) * 1000000000000000 + 808066907895221) * 1000000000000000 + 676800389841091) * 1000000000000000 + 797358559621517) * 1000000000000000 + 194753570105039) * 1000000000000000 + 609841345731056) * 1000000000000000 + 251446236848618)
  | 13 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((690 * 1000000000000000 + 282690065555162) * 1000000000000000 + 491567689250578) * 1000000000000000 + 703457086830474) * 1000000000000000 + 115064150697821) * 1000000000000000 + 861362313011036) * 1000000000000000 + 942093027802768) * 1000000000000000 + 628398985568735) * 1000000000000000 + 499024477300874) * 1000000000000000 + 527567438412584) * 1000000000000000 + 136749016718042) * 1000000000000000 + 901185205960865) * 1000000000000000 + 397953925659678) * 1000000000000000 + 416972409758636) * 1000000000000000 + 276049231337211) * 1000000000000000 + 631472209472198) * 1000000000000000 + 452105466653152) * 1000000000000000 + 435817978904469) * 1000000000000000 + 466590875844218) * 1000000000000000 + 932930068687582) * 1000000000000000 + 66352996717242) * 1000000000000000 + 532951836254973) * 1000000000000000 + 54794654915646) * 1000000000000000 + 365109237431752) * 1000000000000000 + 595973797351272) * 1000000000000000 + 518017567445878) * 1000000000000000 + 786983189577576) * 1000000000000000 + 325794681492933) * 1000000000000000 + 249076818602090) * 1000000000000000 + 867960634722718) * 1000000000000000 + 64399515068570) * 1000000000000000 + 619050809731843) * 1000000000000000 + 571391516073961) * 1000000000000000 + 322003834570073) * 1000000000000000 + 971514225809657) * 1000000000000000 + 312150830701301) * 1000000000000000 + 337024843645375) * 1000000000000000 + 637644513833727) * 1000000000000000 + 74552986403786) * 1000000000000000 + 717044175661175) * 1000000000000000 + 278344699920247) * 1000000000000000 + 931938627932537) * 1000000000000000 + 170071483111039) * 1000000000000000 + 69247010446670) * 1000000000000000 + 387063450587602) * 1000000000000000 + 468340895359213) * 1000000000000000 + 80971010188120) * 1000000000000000 + 454451024596559) * 1000000000000000 + 150902628418198) * 1000000000000000 + 638094014201369) * 1000000000000000 + 664664090374798) * 1000000000000000 + 34674308737201) * 1000000000000000 + 944987809561735) * 1000000000000000 + 233875324162159) * 1000000000000000 + 745612490834568) * 1000000000000000 + 687520846556833) * 1000000000000000 + 389570176786928) * 1000000000000000 + 455877331624175) * 1000000000000000 + 271840574395723) * 1000000000000000 + 35923272735434) * 1000000000000000 + 510165201529695) * 1000000000000000 + 961630682009774) * 1000000000000000 + 156276543793709) * 1000000000000000 + 120175175868704) * 1000000000000000 + 793583100342043) * 1000000000000000 + 410830168864454) * 1000000000000000 + 809254008973241) * 1000000000000000 + 793096521651438) * 1000000000000000 + 618286191820018) * 1000000000000000 + 921361147726496)
  | _ => 0
def gbK4 : Nat → Nat
  | 0 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((771593 * 1000000000000000 + 615988458450335) * 1000000000000000 + 969753282432052) * 1000000000000000 + 236168037381560) * 1000000000000000 + 215926470003896) * 1000000000000000 + 424697452223047) * 1000000000000000 + 62738279257338) * 1000000000000000 + 862114685618451) * 1000000000000000 + 526128699070060) * 1000000000000000 + 552120287524837) * 1000000000000000 + 531538244190710) * 1000000000000000 + 332984459520291) * 1000000000000000 + 125136880160932) * 1000000000000000 + 750689986221371) * 1000000000000000 + 16033230888644) * 1000000000000000 + 461253872703411) * 1000000000000000 + 852952615254586) * 1000000000000000 + 365420557447512) * 1000000000000000 + 19388342344356) * 1000000000000000 + 14464280143633) * 1000000000000000 + 897135111837208) * 1000000000000000 + 603867005436669) * 1000000000000000 + 583687042639081) * 1000000000000000 + 74457775025333) * 1000000000000000 + 339071556888856) * 1000000000000000 + 948562503907125) * 1000000000000000 + 961714875645977) * 1000000000000000 + 898057465273116) * 1000000000000000 + 337809555801169) * 1000000000000000 + 156239815164283) * 1000000000000000 + 774518511406230) * 1000000000000000 + 658942111288692) * 1000000000000000 + 208467534006981) * 1000000000000000 + 720015744945190) * 1000000000000000 + 604919693537082) * 1000000000000000 + 78068245322103) * 1000000000000000 + 978794433893654) * 1000000000000000 + 840342581166219) * 1000000000000000 + 342425731549997) * 1000000000000000 + 310829592256253) * 1000000000000000 + 869989528868892) * 1000000000000000 + 741691138189663) * 1000000000000000 + 389172312457506) * 1000000000000000 + 308207949381737) * 1000000000000000 + 868594286395611) * 1000000000000000 + 482680085156231) * 1000000000000000 + 781262388986867) * 1000000000000000 + 397652774879545) * 1000000000000000 + 557732738441491) * 1000000000000000 + 632657281693958) * 1000000000000000 + 17993825164160) * 1000000000000000 + 7389725313733) * 1000000000000000 + 446473900204447) * 1000000000000000 + 343515135908965) * 1000000000000000 + 996046599404686) * 1000000000000000 + 78419788226489) * 1000000000000000 + 983982444225226) * 1000000000000000 + 315961248125705) * 1000000000000000 + 317029524309696) * 1000000000000000 + 439496624374271) * 1000000000000000 + 846937262199200) * 1000000000000000 + 108875214128697) * 1000000000000000 + 83647827177449) * 1000000000000000 + 168330066452950) * 1000000000000000 + 942086827348699) * 1000000000000000 + 458638795043015) * 1000000000000000 + 260119063598684) * 1000000000000000 + 158720247857118) * 1000000000000000 + 490844356239551) * 1000000000000000 + 497945388813361) * 1000000000000000 + 874222307049294) * 1000000000000000 + 853452976324236) * 1000000000000000 + 683399223561398) * 1000000000000000 + 916663526520641) * 1000000000000000 + 288334162222371) * 1000000000000000 + 607293860969107) * 1000000000000000 + 740035141848306) * 1000000000000000 + 685171159735588) * 1000000000000000 + 449356576707912) * 1000000000000000 + 832648962763908) * 1000000000000000 + 414729641691575) * 1000000000000000 + 924813511362935) * 1000000000000000 + 268210545191623) * 1000000000000000 + 814235311309461) * 1000000000000000 + 529375207128021) * 1000000000000000 + 170630950650564) * 1000000000000000 + 192430103047541) * 1000000000000000 + 265221820175773) * 1000000000000000 + 427390929721275) * 1000000000000000 + 421284846784255) * 1000000000000000 + 858965402793066) * 1000000000000000 + 648007202872565) * 1000000000000000 + 260271326083700) * 1000000000000000 + 895059255173294) * 1000000000000000 + 9346275441924) * 1000000000000000 + 755527697115082) * 1000000000000000 + 36152366067198) * 1000000000000000 + 873486449996302) * 1000000000000000 + 344434390661107) * 1000000000000000 + 911906038933504) * 1000000000000000 + 90974888665040) * 1000000000000000 + 60484558072353) * 1000000000000000 + 847299601421724) * 1000000000000000 + 206141834244318) * 1000000000000000 + 80357242965967) * 1000000000000000 + 284088076839196) * 1000000000000000 + 96168397015263) * 1000000000000000 + 379586578662247) * 1000000000000000 + 201220214367674) * 1000000000000000 + 491329545112782) * 1000000000000000 + 976720430761192) * 1000000000000000 + 838400596244205) * 1000000000000000 + 150359494082136) * 1000000000000000 + 848259656923468) * 1000000000000000 + 672358988613384) * 1000000000000000 + 64109461670618) * 1000000000000000 + 706351218227761) * 1000000000000000 + 935889181582245) * 1000000000000000 + 88929412592941) * 1000000000000000 + 778633182208467) * 1000000000000000 + 647883345536833) * 1000000000000000 + 803510471315264) * 1000000000000000 + 634448458009180) * 1000000000000000 + 459515018593797) * 1000000000000000 + 302238910505992) * 1000000000000000 + 694255730049058) * 1000000000000000 + 584160759853632) * 1000000000000000 + 48385372663737) * 1000000000000000 + 800491428330912) * 1000000000000000 + 886053487604059) * 1000000000000000 + 376555931676336) * 1000000000000000 + 551319714429446) * 1000000000000000 + 363851404920888) * 1000000000000000 + 971101614236003) * 1000000000000000 + 217690472192118) * 1000000000000000 + 231359597766509) * 1000000000000000 + 151525876246020) * 1000000000000000 + 6760774373987) * 1000000000000000 + 669702099213577) * 1000000000000000 + 103992356656454) * 1000000000000000 + 714565325655955) * 1000000000000000 + 232429877326536) * 1000000000000000 + 571947915152703) * 1000000000000000 + 808525933124862) * 1000000000000000 + 14388969423831) * 1000000000000000 + 899312263401231) * 1000000000000000 + 108681005765107) * 1000000000000000 + 110905546748984) * 1000000000000000 + 598718144528566) * 1000000000000000 + 408294994080305) * 1000000000000000 + 564428927566311) * 1000000000000000 + 38027769581750) * 1000000000000000 + 833873792872357) * 1000000000000000 + 610031270707989) * 1000000000000000 + 317086832335650) * 1000000000000000 + 328420458141291) * 1000000000000000 + 171094229642517) * 1000000000000000 + 434806755351024) * 1000000000000000 + 195223438094259) * 1000000000000000 + 236468456773295) * 1000000000000000 + 459830899659964) * 1000000000000000 + 349529210759122) * 1000000000000000 + 168842435696788) * 1000000000000000 + 858531028383131) * 1000000000000000 + 485656470290704)
  | 1 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((753143 * 1000000000000000 + 318487851496078) * 1000000000000000 + 206621533775210) * 1000000000000000 + 151798067866313) * 1000000000000000 + 335031036293423) * 1000000000000000 + 48406987017743) * 1000000000000000 + 57135899426487) * 1000000000000000 + 617221273205565) * 1000000000000000 + 655419856455422) * 1000000000000000 + 92187070399031) * 1000000000000000 + 570232297867355) * 1000000000000000 + 731155700416227) * 1000000000000000 + 782936640344406) * 1000000000000000 + 290552511261622) * 1000000000000000 + 347273085251577) * 1000000000000000 + 148559674541877) * 1000000000000000 + 503342903174843) * 1000000000000000 + 513051475370364) * 1000000000000000 + 684962065869765) * 1000000000000000 + 297514234247570) * 1000000000000000 + 281238609221632) * 1000000000000000 + 686096088323969) * 1000000000000000 + 626690281075305) * 1000000000000000 + 909674199819023) * 1000000000000000 + 135982563275303) * 1000000000000000 + 694257411505302) * 1000000000000000 + 956484998871214) * 1000000000000000 + 583380193389218) * 1000000000000000 + 630509760113022) * 1000000000000000 + 892311064880165) * 1000000000000000 + 653432297014361) * 1000000000000000 + 715103361249064) * 1000000000000000 + 450385490530159) * 1000000000000000 + 566027913354347) * 1000000000000000 + 403678189675678) * 1000000000000000 + 752973064823901) * 1000000000000000 + 184721007325788) * 1000000000000000 + 603759539144439) * 1000000000000000 + 216275934639017) * 1000000000000000 + 949702256928602) * 1000000000000000 + 294448120627313) * 1000000000000000 + 94025135928196) * 1000000000000000 + 214803394752059) * 1000000000000000 + 941969916981597) * 1000000000000000 + 637317760110835) * 1000000000000000 + 766567217706986) * 1000000000000000 + 436463034137423) * 1000000000000000 + 762547719086957) * 1000000000000000 + 336474772402585) * 1000000000000000 + 218532354199724) * 1000000000000000 + 681313912487994) * 1000000000000000 + 181027637882917) * 1000000000000000 + 192794336535676) * 1000000000000000 + 890390135224276) * 1000000000000000 + 568590882472885) * 1000000000000000 + 350411684231322) * 1000000000000000 + 635515943618838) * 1000000000000000 + 901804943754166) * 1000000000000000 + 502714732325415) * 1000000000000000 + 837629706748266) * 1000000000000000 + 853622857847507) * 1000000000000000 + 999026514810909) * 1000000000000000 + 479681535442140) * 1000000000000000 + 105385238686783) * 1000000000000000 + 843662232378629) * 1000000000000000 + 17447681676711) * 1000000000000000 + 490575594266333) * 1000000000000000 + 215245066446039) * 1000000000000000 + 236760342840049) * 1000000000000000 + 831673153252539) * 1000000000000000 + 242378856661768) * 1000000000000000 + 490423865094343) * 1000000000000000 + 82585691408857) * 1000000000000000 + 563673325589766) * 1000000000000000 + 547466322580398) * 1000000000000000 + 323408974159748) * 1000000000000000 + 616474318272830) * 1000000000000000 + 521455908504048) * 1000000000000000 + 759556204794236) * 1000000000000000 + 711713491932120) * 1000000000000000 + 859055315055776) * 1000000000000000 + 483850791092495) * 1000000000000000 + 318805931929826) * 1000000000000000 + 516531691501692) * 1000000000000000 + 317714204888267) * 1000000000000000 + 916208321026401) * 1000000000000000 + 660393323508102) * 1000000000000000 + 11975166876477) * 1000000000000000 + 197404295407472) * 1000000000000000 + 70532706970238) * 1000000000000000 + 367751008278730) * 1000000000000000 + 150852383641387) * 1000000000000000 + 296800185207119) * 1000000000000000 + 543172384442730) * 1000000000000000 + 310619777909074) * 1000000000000000 + 275275649774308) * 1000000000000000 + 619074911589431) * 1000000000000000 + 480292661378194) * 1000000000000000 + 836431591529630) * 1000000000000000 + 902849820790345) * 1000000000000000 + 851749454937113) * 1000000000000000 + 822801908348833) * 1000000000000000 + 320082183518781) * 1000000000000000 + 888870499675035) * 1000000000000000 + 708497170698967) * 1000000000000000 + 253272500569585) * 1000000000000000 + 128873769907784) * 1000000000000000 + 523035006306495) * 1000000000000000 + 750568756131192) * 1000000000000000 + 108544233192341) * 1000000000000000 + 179059749029045) * 1000000000000000 + 749019054048441) * 1000000000000000 + 593913262145493) * 1000000000000000 + 858963292535172) * 1000000000000000 + 815820040651263) * 1000000000000000 + 397274405036499) * 1000000000000000 + 403560472510036) * 1000000000000000 + 771741020729467) * 1000000000000000 + 863635772559553) * 1000000000000000 + 341134945857805) * 1000000000000000 + 458120279016100) * 1000000000000000 + 457490966498265) * 1000000000000000 + 517940296563137) * 1000000000000000 + 587453086626268) * 1000000000000000 + 180312865485047) * 1000000000000000 + 605655097592037) * 1000000000000000 + 572757833064763) * 1000000000000000 + 91622250911752) * 1000000000000000 + 81993353251116) * 1000000000000000 + 267387842648710) * 1000000000000000 + 429426865544978) * 1000000000000000 + 124750272424562) * 1000000000000000 + 556395659654070) * 1000000000000000 + 984122158789996) * 1000000000000000 + 764612849682420) * 1000000000000000 + 128649166512694) * 1000000000000000 + 795716211910611) * 1000000000000000 + 178258300219258) * 1000000000000000 + 729003772212106) * 1000000000000000 + 192083231205359) * 1000000000000000 + 308977501563424) * 1000000000000000 + 318968749170081) * 1000000000000000 + 121282217687639) * 1000000000000000 + 975648468663293) * 1000000000000000 + 496689963442466) * 1000000000000000 + 167727854157726) * 1000000000000000 + 598935480969343) * 1000000000000000 + 573965894607666) * 1000000000000000 + 180987841897332) * 1000000000000000 + 970759726416275) * 1000000000000000 + 566528497794494) * 1000000000000000 + 391830505040065) * 1000000000000000 + 452149546645472) * 1000000000000000 + 821269241261261) * 1000000000000000 + 346424507852365) * 1000000000000000 + 373998245713956) * 1000000000000000 + 966145589769612) * 1000000000000000 + 79676825340442) * 1000000000000000 + 941892867088670) * 1000000000000000 + 338464438445301) * 1000000000000000 + 104175149098292) * 1000000000000000 + 467306328612259) * 1000000000000000 + 914104276168739) * 1000000000000000 + 810662051819603) * 1000000000000000 + 590132906221568)
  | 2 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((302600 * 1000000000000000 + 414505326774880) * 1000000000000000 + 700682434737112) * 1000000000000000 + 40492811351258) * 1000000000000000 + 98413542542359) * 1000000000000000 + 960140195379537) * 1000000000000000 + 595059491131942) * 1000000000000000 + 629358939137353) * 1000000000000000 + 241337438013087) * 1000000000000000 + 671969233775173) * 1000000000000000 + 565475520815794) * 1000000000000000 + 241061000721279) * 1000000000000000 + 87340187280536) * 1000000000000000 + 202844488336420) * 1000000000000000 + 129000196524230) * 1000000000000000 + 400219170823546) * 1000000000000000 + 782134548657057) * 1000000000000000 + 511180912114114) * 1000000000000000 + 475993468608502) * 1000000000000000 + 756762617481610) * 1000000000000000 + 771554584319783) * 1000000000000000 + 327891772325553) * 1000000000000000 + 887592127446040) * 1000000000000000 + 560780821717818) * 1000000000000000 + 7230679434499) * 1000000000000000 + 301310749619596) * 1000000000000000 + 401259256702776) * 1000000000000000 + 126531416432088) * 1000000000000000 + 810245390153937) * 1000000000000000 + 750073408544858) * 1000000000000000 + 260826521606021) * 1000000000000000 + 39824877829019) * 1000000000000000 + 213448456655461) * 1000000000000000 + 378655623032973) * 1000000000000000 + 998130174401302) * 1000000000000000 + 6037897824032) * 1000000000000000 + 950965643408282) * 1000000000000000 + 72530737429581) * 1000000000000000 + 778577704085006) * 1000000000000000 + 889288614396352) * 1000000000000000 + 923906987959547) * 1000000000000000 + 310153158205858) * 1000000000000000 + 362468632191607) * 1000000000000000 + 160181811291730) * 1000000000000000 + 453171308576640) * 1000000000000000 + 862655579849230) * 1000000000000000 + 658810618696411) * 1000000000000000 + 347151152796977) * 1000000000000000 + 343226885851221) * 1000000000000000 + 644749579651055) * 1000000000000000 + 745442273635085) * 1000000000000000 + 253681334808688) * 1000000000000000 + 573078560546954) * 1000000000000000 + 461213004609566) * 1000000000000000 + 337884135297584) * 1000000000000000 + 526266052493204) * 1000000000000000 + 459382230368023) * 1000000000000000 + 787126534683232) * 1000000000000000 + 467609009506563) * 1000000000000000 + 833027373121495) * 1000000000000000 + 580932492937225) * 1000000000000000 + 921403991309982) * 1000000000000000 + 516765664429848) * 1000000000000000 + 294924812762738) * 1000000000000000 + 129226334288973) * 1000000000000000 + 584329023131844) * 1000000000000000 + 59610039903557) * 1000000000000000 + 98078945572562) * 1000000000000000 + 995717153664271) * 1000000000000000 + 441549820624825) * 1000000000000000 + 891036410731113) * 1000000000000000 + 894859053961923) * 1000000000000000 + 809325789525491) * 1000000000000000 + 774224172843276) * 1000000000000000 + 215913470178778) * 1000000000000000 + 429483574536126) * 1000000000000000 + 789254040860051) * 1000000000000000 + 640105725881407) * 1000000000000000 + 857691045829261) * 1000000000000000 + 93716302340663) * 1000000000000000 + 574615213922593) * 1000000000000000 + 764635372225600) * 1000000000000000 + 411533706242142) * 1000000000000000 + 27098986123637) * 1000000000000000 + 184099223391917) * 1000000000000000 + 470342367306057) * 1000000000000000 + 935896170677786) * 1000000000000000 + 717540364023514) * 1000000000000000 + 427813956768128) * 1000000000000000 + 402177396910107) * 1000000000000000 + 275283290530048) * 1000000000000000 + 519231710678481) * 1000000000000000 + 149602801516803) * 1000000000000000 + 233117197595925) * 1000000000000000 + 124409698399270) * 1000000000000000 + 373078491106841) * 1000000000000000 + 136482322921674) * 1000000000000000 + 131719501093544) * 1000000000000000 + 354258151416727) * 1000000000000000 + 556294019991845) * 1000000000000000 + 786721550057090) * 1000000000000000 + 431169308695036) * 1000000000000000 + 15655525741135) * 1000000000000000 + 406717671550377) * 1000000000000000 + 385217994914994) * 1000000000000000 + 703681597032233) * 1000000000000000 + 403230273906056) * 1000000000000000 + 355258693154446) * 1000000000000000 + 933869624441712) * 1000000000000000 + 668466540414088) * 1000000000000000 + 414017121991451) * 1000000000000000 + 145877770901465) * 1000000000000000 + 802425335708934) * 1000000000000000 + 800179223611846) * 1000000000000000 + 513093975119074) * 1000000000000000 + 572305430880784) * 1000000000000000 + 414764891941413) * 1000000000000000 + 592240823521240) * 1000000000000000 + 313359279640646) * 1000000000000000 + 869297912621258) * 1000000000000000 + 647910075000660) * 1000000000000000 + 256687382329929) * 1000000000000000 + 231858460856580) * 1000000000000000 + 451536322142641) * 1000000000000000 + 908611274994960) * 1000000000000000 + 255500558801695) * 1000000000000000 + 699039527207429) * 1000000000000000 + 503610474445333) * 1000000000000000 + 158126438033888) * 1000000000000000 + 42888685197258) * 1000000000000000 + 589009517579734) * 1000000000000000 + 650937978021623) * 1000000000000000 + 880434805581644) * 1000000000000000 + 355574770544190) * 1000000000000000 + 773993437178053) * 1000000000000000 + 700373193046433) * 1000000000000000 + 573572549507297) * 1000000000000000 + 860410235028072) * 1000000000000000 + 822540487754756) * 1000000000000000 + 141792996356415) * 1000000000000000 + 389908839695818) * 1000000000000000 + 435140596917347) * 1000000000000000 + 158004280389478) * 1000000000000000 + 41955148028513) * 1000000000000000 + 350058237084341) * 1000000000000000 + 172100616396193) * 1000000000000000 + 308439216331914) * 1000000000000000 + 654467090070377) * 1000000000000000 + 880148574419973) * 1000000000000000 + 533073056135966) * 1000000000000000 + 379846200293583) * 1000000000000000 + 810064469206884) * 1000000000000000 + 582594837520896) * 1000000000000000 + 656344178614441) * 1000000000000000 + 918855547289581) * 1000000000000000 + 708820622560272) * 1000000000000000 + 263834608021895) * 1000000000000000 + 795622735674990) * 1000000000000000 + 581641798560498) * 1000000000000000 + 595929095298392) * 1000000000000000 + 71556793955317) * 1000000000000000 + 465690398231430) * 1000000000000000 + 264696566682478) * 1000000000000000 + 692351935195631) * 1000000000000000 + 880751850717447)
  | 3 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((204516 * 1000000000000000 + 323774370569046) * 1000000000000000 + 428068072606910) * 1000000000000000 + 994184658328105) * 1000000000000000 + 540823548608678) * 1000000000000000 + 120689637514836) * 1000000000000000 + 740599798758041) * 1000000000000000 + 857378131546055) * 1000000000000000 + 92772121898836) * 1000000000000000 + 289425048992906) * 1000000000000000 + 407185729324451) * 1000000000000000 + 275259083060293) * 1000000000000000 + 41653770068613) * 1000000000000000 + 952224208204218) * 1000000000000000 + 531615453015180) * 1000000000000000 + 578529966684025) * 1000000000000000 + 552150701099368) * 1000000000000000 + 715486972767578) * 1000000000000000 + 379850071621626) * 1000000000000000 + 174093911396202) * 1000000000000000 + 79197185808877) * 1000000000000000 + 204850161045819) * 1000000000000000 + 478598096831012) * 1000000000000000 + 785073927276495) * 1000000000000000 + 938107308977027) * 1000000000000000 + 978631678844699) * 1000000000000000 + 957781824343006) * 1000000000000000 + 577083567979372) * 1000000000000000 + 830846041054576) * 1000000000000000 + 52911281923599) * 1000000000000000 + 953657919565001) * 1000000000000000 + 339403384876207) * 1000000000000000 + 121124012112264) * 1000000000000000 + 285645009274186) * 1000000000000000 + 978586491808507) * 1000000000000000 + 358530344335096) * 1000000000000000 + 425810754250654) * 1000000000000000 + 919476882467738) * 1000000000000000 + 583760443919236) * 1000000000000000 + 742860529163793) * 1000000000000000 + 570543048183270) * 1000000000000000 + 836812517737131) * 1000000000000000 + 764490050102043) * 1000000000000000 + 320623245661783) * 1000000000000000 + 242594007892265) * 1000000000000000 + 945426862189925) * 1000000000000000 + 707462537846595) * 1000000000000000 + 922330495182223) * 1000000000000000 + 973511199022391) * 1000000000000000 + 255256485482021) * 1000000000000000 + 917426949767661) * 1000000000000000 + 207987583456909) * 1000000000000000 + 715479221905818) * 1000000000000000 + 113058720449491) * 1000000000000000 + 853004376068054) * 1000000000000000 + 890869250180131) * 1000000000000000 + 80408797727438) * 1000000000000000 + 686959408203368) * 1000000000000000 + 310534512553503) * 1000000000000000 + 812911035688106) * 1000000000000000 + 404477728381965) * 1000000000000000 + 713384898043948) * 1000000000000000 + 716057619388720) * 1000000000000000 + 628754800881813) * 1000000000000000 + 979130986557158) * 1000000000000000 + 761193261966652) * 1000000000000000 + 532745560393684) * 1000000000000000 + 538404167916228) * 1000000000000000 + 931873508205535) * 1000000000000000 + 726298304279686) * 1000000000000000 + 174841261061259) * 1000000000000000 + 620345827943717) * 1000000000000000 + 515827850423838) * 1000000000000000 + 839344563208317) * 1000000000000000 + 399176660597990) * 1000000000000000 + 952807694412800) * 1000000000000000 + 960368308445455) * 1000000000000000 + 237935634984743) * 1000000000000000 + 623152587549467) * 1000000000000000 + 856095593864768) * 1000000000000000 + 617453525972857) * 1000000000000000 + 912899868334277) * 1000000000000000 + 582094599742855) * 1000000000000000 + 894787205649076) * 1000000000000000 + 516045744399182) * 1000000000000000 + 421473061801687) * 1000000000000000 + 803788857205120) * 1000000000000000 + 486770527243900) * 1000000000000000 + 383260167278680) * 1000000000000000 + 348370351687846) * 1000000000000000 + 665631394710172) * 1000000000000000 + 645017722065007) * 1000000000000000 + 358966790994510) * 1000000000000000 + 581978442623482) * 1000000000000000 + 596528234617427) * 1000000000000000 + 880954914982988) * 1000000000000000 + 905811616515680) * 1000000000000000 + 627045855990907) * 1000000000000000 + 450018435759659) * 1000000000000000 + 420178915224630) * 1000000000000000 + 97412064831234) * 1000000000000000 + 344354331923387) * 1000000000000000 + 558642831604953) * 1000000000000000 + 887888776656591) * 1000000000000000 + 218425656369256) * 1000000000000000 + 830164843581857) * 1000000000000000 + 12095622731012) * 1000000000000000 + 209561979656221) * 1000000000000000 + 945362546147758) * 1000000000000000 + 395212154902495) * 1000000000000000 + 441723326025575) * 1000000000000000 + 469326478095601) * 1000000000000000 + 650321161350990) * 1000000000000000 + 469715495742226) * 1000000000000000 + 717841532840651) * 1000000000000000 + 230396314677836) * 1000000000000000 + 162436195403650) * 1000000000000000 + 242614200577455) * 1000000000000000 + 648704379684306) * 1000000000000000 + 818411989000530) * 1000000000000000 + 512003532892252) * 1000000000000000 + 675263981300732) * 1000000000000000 + 756423676733297) * 1000000000000000 + 529752841131032) * 1000000000000000 + 189050869495235) * 1000000000000000 + 777946464669901) * 1000000000000000 + 500168676267638) * 1000000000000000 + 714224201879487) * 1000000000000000 + 616126386696965) * 1000000000000000 + 569132595404210) * 1000000000000000 + 976550614857434) * 1000000000000000 + 840173878716645) * 1000000000000000 + 181470842360170) * 1000000000000000 + 566829263678326) * 1000000000000000 + 714632170172432) * 1000000000000000 + 412145789477685) * 1000000000000000 + 279186058276328) * 1000000000000000 + 171254369576902) * 1000000000000000 + 682933020687100) * 1000000000000000 + 241813636431131) * 1000000000000000 + 524237564149670) * 1000000000000000 + 322521144509422) * 1000000000000000 + 478296111618690) * 1000000000000000 + 311811725182079) * 1000000000000000 + 930985918742096) * 1000000000000000 + 750245750763012) * 1000000000000000 + 298949675164636) * 1000000000000000 + 919734728179977) * 1000000000000000 + 551550691719422) * 1000000000000000 + 323897960476608) * 1000000000000000 + 702189567637887) * 1000000000000000 + 427775197518133) * 1000000000000000 + 577422989953356) * 1000000000000000 + 1190532902571) * 1000000000000000 + 276762443592312) * 1000000000000000 + 270516081233682) * 1000000000000000 + 154392865542475) * 1000000000000000 + 293613966904656) * 1000000000000000 + 891241959065178) * 1000000000000000 + 5148485070554) * 1000000000000000 + 704373144084111) * 1000000000000000 + 105987767725925) * 1000000000000000 + 953337326959787) * 1000000000000000 + 233849758509360) * 1000000000000000 + 364221821506912)
  | 4 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((61118 * 1000000000000000 + 817109510852038) * 1000000000000000 + 934954091581404) * 1000000000000000 + 487713582339169) * 1000000000000000 + 544830689022210) * 1000000000000000 + 700389228228539) * 1000000000000000 + 485152097877081) * 1000000000000000 + 752800786498930) * 1000000000000000 + 891126519149052) * 1000000000000000 + 524382033504728) * 1000000000000000 + 722566919315451) * 1000000000000000 + 223561895170039) * 1000000000000000 + 720845512379891) * 1000000000000000 + 633817041594892) * 1000000000000000 + 659980241674506) * 1000000000000000 + 861766134735329) * 1000000000000000 + 808389699986285) * 1000000000000000 + 809206096751033) * 1000000000000000 + 438762187283674) * 1000000000000000 + 790703857257613) * 1000000000000000 + 184671173288517) * 1000000000000000 + 656719806219238) * 1000000000000000 + 318901855707720) * 1000000000000000 + 450001229916383) * 1000000000000000 + 796929568943095) * 1000000000000000 + 970781096232274) * 1000000000000000 + 162982737846874) * 1000000000000000 + 535103771248476) * 1000000000000000 + 14369799825907) * 1000000000000000 + 648434661830350) * 1000000000000000 + 596384723646334) * 1000000000000000 + 824567804531974) * 1000000000000000 + 383849275191787) * 1000000000000000 + 825344297373555) * 1000000000000000 + 936045449492279) * 1000000000000000 + 502462688264158) * 1000000000000000 + 810244754028351) * 1000000000000000 + 292227377330535) * 1000000000000000 + 432420220695742) * 1000000000000000 + 456749187562697) * 1000000000000000 + 86360472420591) * 1000000000000000 + 945688776293552) * 1000000000000000 + 745412392555335) * 1000000000000000 + 354664753030857) * 1000000000000000 + 385813126648364) * 1000000000000000 + 454598318093497) * 1000000000000000 + 856253409420211) * 1000000000000000 + 286693242397438) * 1000000000000000 + 883300281889918) * 1000000000000000 + 290623000900377) * 1000000000000000 + 223851879399406) * 1000000000000000 + 625779280417182) * 1000000000000000 + 559892279801000) * 1000000000000000 + 171913014334372) * 1000000000000000 + 459666391024454) * 1000000000000000 + 340048113056960) * 1000000000000000 + 913981142843007) * 1000000000000000 + 360054669343923) * 1000000000000000 + 196391822723469) * 1000000000000000 + 647166332506707) * 1000000000000000 + 516703042283171) * 1000000000000000 + 522050330838368) * 1000000000000000 + 809461319431174) * 1000000000000000 + 815019676124002) * 1000000000000000 + 811925595358368) * 1000000000000000 + 323655515894443) * 1000000000000000 + 844268984000862) * 1000000000000000 + 483655757330018) * 1000000000000000 + 885257271354176) * 1000000000000000 + 840789652588844) * 1000000000000000 + 505908859863028) * 1000000000000000 + 212328042737351) * 1000000000000000 + 755595455969300) * 1000000000000000 + 337578800949593) * 1000000000000000 + 178565374959614) * 1000000000000000 + 238525592555733) * 1000000000000000 + 340694688128902) * 1000000000000000 + 517693515580751) * 1000000000000000 + 58946127440094) * 1000000000000000 + 312818937024700) * 1000000000000000 + 822962342078152) * 1000000000000000 + 406291530820837) * 1000000000000000 + 233182054820906) * 1000000000000000 + 643112396987633) * 1000000000000000 + 346381403953521) * 1000000000000000 + 358755035025953) * 1000000000000000 + 793877116464108) * 1000000000000000 + 676593036273440) * 1000000000000000 + 246894936892376) * 1000000000000000 + 28814497861637) * 1000000000000000 + 364711009303703) * 1000000000000000 + 374207358725825) * 1000000000000000 + 740840169878100) * 1000000000000000 + 86674022214818) * 1000000000000000 + 944776308143214) * 1000000000000000 + 370543055671475) * 1000000000000000 + 819984463614864) * 1000000000000000 + 505434417223805) * 1000000000000000 + 44700741731336) * 1000000000000000 + 413641784550420) * 1000000000000000 + 133681363439020) * 1000000000000000 + 699526859245251) * 1000000000000000 + 362027464748526) * 1000000000000000 + 80162755272340) * 1000000000000000 + 461231416465191) * 1000000000000000 + 374248302853440) * 1000000000000000 + 333433651754740) * 1000000000000000 + 486929304003799) * 1000000000000000 + 41183153543444) * 1000000000000000 + 505034431006954) * 1000000000000000 + 472207152186037) * 1000000000000000 + 424911749643317) * 1000000000000000 + 318855950791554) * 1000000000000000 + 13694607264056) * 1000000000000000 + 86714046569294) * 1000000000000000 + 967223849697073) * 1000000000000000 + 372818559295539) * 1000000000000000 + 180461641834825) * 1000000000000000 + 597268461593240) * 1000000000000000 + 989479823564923) * 1000000000000000 + 808136207548940) * 1000000000000000 + 542051218918858) * 1000000000000000 + 54701214952003) * 1000000000000000 + 388643029468868) * 1000000000000000 + 165981365235711) * 1000000000000000 + 41363109858385) * 1000000000000000 + 849658912672596) * 1000000000000000 + 561903052464591) * 1000000000000000 + 360162108443541) * 1000000000000000 + 552827217894698) * 1000000000000000 + 887922449685467) * 1000000000000000 + 549802634074400) * 1000000000000000 + 920627311043082) * 1000000000000000 + 437217201038687) * 1000000000000000 + 119592063081783) * 1000000000000000 + 507230826955606) * 1000000000000000 + 436680478272798) * 1000000000000000 + 892067942265656) * 1000000000000000 + 938021790847127) * 1000000000000000 + 570365497207084) * 1000000000000000 + 861021965918148) * 1000000000000000 + 33251959963324) * 1000000000000000 + 742462575754086) * 1000000000000000 + 979680796217469) * 1000000000000000 + 825693710827245) * 1000000000000000 + 596235068337733) * 1000000000000000 + 78865912868023) * 1000000000000000 + 999302527561458) * 1000000000000000 + 442926344061249) * 1000000000000000 + 176856814114678) * 1000000000000000 + 53039051668886) * 1000000000000000 + 146118695083469) * 1000000000000000 + 113078591952801) * 1000000000000000 + 718811734830573) * 1000000000000000 + 922639642459198) * 1000000000000000 + 26072306663124) * 1000000000000000 + 883905387329740) * 1000000000000000 + 410275142442513) * 1000000000000000 + 490146284519700) * 1000000000000000 + 753832318732390) * 1000000000000000 + 996195836070168) * 1000000000000000 + 261088101998203) * 1000000000000000 + 976272536522025) * 1000000000000000 + 904798487218128) * 1000000000000000 + 145940332937227)
  | 5 => (((((((((((((((((((((((((((((19528510 * 1000000000000000 + 553697586648155) * 1000000000000000 + 805463608954710) * 1000000000000000 + 797088855398508) * 1000000000000000 + 37239380752779) * 1000000000000000 + 20581094243875) * 1000000000000000 + 239937178473945) * 1000000000000000 + 352703889692324) * 1000000000000000 + 148578715810901) * 1000000000000000 + 575685599054247) * 1000000000000000 + 564464290596766) * 1000000000000000 + 986642631253806) * 1000000000000000 + 481989752416349) * 1000000000000000 + 344510168254274) * 1000000000000000 + 505744764131871) * 1000000000000000 + 443461887764115) * 1000000000000000 + 643537165044513) * 1000000000000000 + 679152457464834) * 1000000000000000 + 510426373504446) * 1000000000000000 + 36449475570991) * 1000000000000000 + 217784270336270) * 1000000000000000 + 385732651440024) * 1000000000000000 + 602559153444369) * 1000000000000000 + 495865140570948) * 1000000000000000 + 772089718287171) * 1000000000000000 + 212799171050267) * 1000000000000000 + 486600920442) * 1000000000000000 + 371394106345906) * 1000000000000000 + 89410153523712) * 1000000000000000 + 497953375559168)
  | _ => 0
def gbK3 : Nat → Nat
  | 0 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((8404934 * 1000000000000000 + 91115455194019) * 1000000000000000 + 337225338290591) * 1000000000000000 + 440783544073388) * 1000000000000000 + 607617100483114) * 1000000000000000 + 581679578588623) * 1000000000000000 + 57576623947943) * 1000000000000000 + 103315647353454) * 1000000000000000 + 656705271593395) * 1000000000000000 + 229547503509933) * 1000000000000000 + 581366272873379) * 1000000000000000 + 387173586061452) * 1000000000000000 + 520235896057087) * 1000000000000000 + 66870042616068) * 1000000000000000 + 504460614688141) * 1000000000000000 + 752353260860124) * 1000000000000000 + 337271950918727) * 1000000000000000 + 538773361367634) * 1000000000000000 + 325480734575267) * 1000000000000000 + 854054467959566) * 1000000000000000 + 569607709245648) * 1000000000000000 + 221308626495942) * 1000000000000000 + 176458353053519) * 1000000000000000 + 75905339711730) * 1000000000000000 + 322950457712200) * 1000000000000000 + 931704497873440) * 1000000000000000 + 968530450358017) * 1000000000000000 + 780487117354071) * 1000000000000000 + 758409310325320) * 1000000000000000 + 511610090007479) * 1000000000000000 + 589022976425238) * 1000000000000000 + 408165789123581) * 1000000000000000 + 316545760287400) * 1000000000000000 + 427720731817064) * 1000000000000000 + 640368274906940) * 1000000000000000 + 217033139036113) * 1000000000000000 + 410116744257125) * 1000000000000000 + 820238412197446) * 1000000000000000 + 408862383468744) * 1000000000000000 + 44368575876721) * 1000000000000000 + 10874272163366) * 1000000000000000 + 457660751303758) * 1000000000000000 + 301938022650194) * 1000000000000000 + 575803062775151) * 1000000000000000 + 193900548978995) * 1000000000000000 + 388634116251635) * 1000000000000000 + 42427389058664) * 1000000000000000 + 286877920174413) * 1000000000000000 + 961781963668066) * 1000000000000000 + 205071275961279) * 1000000000000000 + 527514504023379) * 1000000000000000 + 294371108228856) * 1000000000000000 + 530491813156513) * 1000000000000000 + 944364812800330) * 1000000000000000 + 266861735250585) * 1000000000000000 + 901759264898159) * 1000000000000000 + 679362173256205) * 1000000000000000 + 319136986444850) * 1000000000000000 + 373511149299200) * 1000000000000000 + 521991631624887) * 1000000000000000 + 654288410637020) * 1000000000000000 + 930501462009214) * 1000000000000000 + 858388783680644) * 1000000000000000 + 218350701952974) * 1000000000000000 + 760811895701945) * 1000000000000000 + 8432615942036) * 1000000000000000 + 797463804469744) * 1000000000000000 + 864498897535603) * 1000000000000000 + 844374877619561) * 1000000000000000 + 118829857092606) * 1000000000000000 + 246741921455964) * 1000000000000000 + 458358230395483) * 1000000000000000 + 24183039586210) * 1000000000000000 + 888409595774257) * 1000000000000000 + 321876181213306) * 1000000000000000 + 638786243239652) * 1000000000000000 + 277414803335957) * 1000000000000000 + 268557384748958) * 1000000000000000 + 878485739911054) * 1000000000000000 + 629614430714931) * 1000000000000000 + 325682202464650) * 1000000000000000 + 959023302213320) * 1000000000000000 + 219520980764497) * 1000000000000000 + 554157081511842) * 1000000000000000 + 66368462971583) * 1000000000000000 + 808362521676282) * 1000000000000000 + 552266908161451) * 1000000000000000 + 849668626659125) * 1000000000000000 + 769137233026922) * 1000000000000000 + 615853669045959) * 1000000000000000 + 528126107120106) * 1000000000000000 + 713719437264010) * 1000000000000000 + 275423571350716) * 1000000000000000 + 625211078111656) * 1000000000000000 + 863274191860065) * 1000000000000000 + 786877058291389) * 1000000000000000 + 648623776856358) * 1000000000000000 + 835209252356298) * 1000000000000000 + 663112130950125) * 1000000000000000 + 241271271909) * 1000000000000000 + 506329575584950) * 1000000000000000 + 875998789206225) * 1000000000000000 + 289859471965837) * 1000000000000000 + 336599830187120) * 1000000000000000 + 161914736620297) * 1000000000000000 + 208639690609409) * 1000000000000000 + 273553147864928) * 1000000000000000 + 74668326041049) * 1000000000000000 + 356447925589887) * 1000000000000000 + 958553457141491) * 1000000000000000 + 361177646678998) * 1000000000000000 + 357500079222162) * 1000000000000000 + 181917302117325) * 1000000000000000 + 8320787231467) * 1000000000000000 + 221637655386654) * 1000000000000000 + 891845614764738) * 1000000000000000 + 949495834192363) * 1000000000000000 + 12039419518000) * 1000000000000000 + 993717603021479) * 1000000000000000 + 801705167360144) * 1000000000000000 + 90970451510368) * 1000000000000000 + 885030145208243) * 1000000000000000 + 626211256370332) * 1000000000000000 + 399893351622990) * 1000000000000000 + 768065191332169) * 1000000000000000 + 756246359578934) * 1000000000000000 + 394403805020451) * 1000000000000000 + 434934843597550) * 1000000000000000 + 162234695343888) * 1000000000000000 + 391677166297762) * 1000000000000000 + 304919379459588) * 1000000000000000 + 392460905924026) * 1000000000000000 + 392270637485615) * 1000000000000000 + 174953993240614) * 1000000000000000 + 88533561206474) * 1000000000000000 + 602457942387240) * 1000000000000000 + 566933116992334) * 1000000000000000 + 426947923729476) * 1000000000000000 + 812755475093546) * 1000000000000000 + 556885422732559) * 1000000000000000 + 906898427963891) * 1000000000000000 + 138572577663252) * 1000000000000000 + 285509375320472) * 1000000000000000 + 17480287904047) * 1000000000000000 + 27480798941918) * 1000000000000000 + 987793179287859) * 1000000000000000 + 53314835461434) * 1000000000000000 + 281724204997719) * 1000000000000000 + 483926329233054) * 1000000000000000 + 687617083783849) * 1000000000000000 + 550676472589950) * 1000000000000000 + 153789217303054) * 1000000000000000 + 311439664555666) * 1000000000000000 + 663058018449054) * 1000000000000000 + 971899602583824)
  | _ => 0
def gbK2 : Nat → Nat
  | 0 => (((((((((((((((((((((((((((((((((((636848891742538 * 1000000000000000 + 672303621789249) * 1000000000000000 + 30338009099997) * 1000000000000000 + 367886462799097) * 1000000000000000 + 708892925449501) * 1000000000000000 + 377155037852358) * 1000000000000000 + 92815045543995) * 1000000000000000 + 102944299882150) * 1000000000000000 + 505030639876350) * 1000000000000000 + 206493196885588) * 1000000000000000 + 27549200885188) * 1000000000000000 + 246752066437978) * 1000000000000000 + 208114460511028) * 1000000000000000 + 265477261244430) * 1000000000000000 + 123938457263777) * 1000000000000000 + 770376441565222) * 1000000000000000 + 94534745704411) * 1000000000000000 + 871992828936189) * 1000000000000000 + 460824849218518) * 1000000000000000 + 842418262131179) * 1000000000000000 + 211677827015156) * 1000000000000000 + 380376275032779) * 1000000000000000 + 990920013933375) * 1000000000000000 + 315110935977963) * 1000000000000000 + 331421708421295) * 1000000000000000 + 398924547377212) * 1000000000000000 + 872517674130661) * 1000000000000000 + 545138273296261) * 1000000000000000 + 186034322751376) * 1000000000000000 + 497579165655472) * 1000000000000000 + 704477475739839) * 1000000000000000 + 414882019363972) * 1000000000000000 + 39914265374810) * 1000000000000000 + 21084588594203) * 1000000000000000 + 886982506597194) * 1000000000000000 + 600681196291344)
  | _ => 0
def gbHint : Nat → Nat
  | 0 => 0x0
  | 1 => 0x2
  | 2 => 0x3
  | 3 => 0x4
  | 4 => 0x5
  | 5 => 0x6
  | 6 => 0x94e
  | 7 => 0x1
  | 8 => 0x124e
  | 9 => 0x98e
  | 10 => 0x128e
  | 11 => 0x9ce
  | 12 => 0x12ca
  | 13 => 0x12ce
  | 14 => 0xa0e
  | 15 => 0x130e
  | 16 => 0x130b
  | 17 => 0x134a
  | 18 => 0x134b
  | 19 => 0x134c
  | 20 => 0x134d
  | 21 => 0xb0e
  | 22 => 0xb4e
  | 23 => 0xb8b
  | 24 => 0xb8c
  | 25 => 0xb8e
  | 26 => 0x184b
  | 27 => 0x184c
  | 28 => 0x184e
  | 29 => 0xbcb
  | 30 => 0xbcc
  | 31 => 0xbcd
  | 32 => 0xcca
  | 33 => 0xccd
  | 34 => 0xcce
  | 35 => 0x170a
  | 36 => 0x170d
  | 37 => 0x170e
  | 38 => 0xd0e
  | 39 => 0xd4a
  | 40 => 0xd4c
  | 41 => 0xd4d
  | 42 => 0xe8e
  | 43 => 0xe8a
  | 44 => 0xe8b
  | 45 => 0xeca
  | 46 => 0xecb
  | 47 => 0xecd
  | 48 => 0x104a
  | 49 => 0x104b
  | 50 => 0x104c
  | 51 => 0x14a
  | 52 => 0xb8956
  | 53 => 0x14b
  | 54 => 0xcc996
  | 55 => 0x14c
  | 56 => 0x14d
  | 57 => 0xb9354
  | 58 => 0xcd355
  | 59 => 0xb8b16
  | 60 => 0xccb16
  | 61 => 0x1a0a
  | 62 => 0x19cb
  | 63 => 0x1a4a
  | 64 => 0x19cc
  | 65 => 0xccb96
  | 66 => 0x170b96
  | 67 => 0xd4b94
  | 68 => 0x1a8a
  | 69 => 0x104b94
  | 70 => 0x19cd
  | 71 => 0xcd856
  | 72 => 0x171856
  | 73 => 0xccbd5
  | 74 => 0x154e
  | 75 => 0x16ce
  | 76 => 0x1a8b
  | 77 => 0x1a4b
  | 78 => 0xeccd5
  | 79 => 0x1a0c
  | 80 => 0x1a0d
  | 81 => 0x140e
  | 82 => 0x188e
  | 83 => 0x1a8c
  | 84 => 0x1a4d
  | 85 => 0x144e
  | 86 => 0x15ce
  | 87 => 0x18ce
  | 88 => 0x148e
  | 89 => 0x160e
  | 90 => 0x178e
  | 91 => 0xca
  | 92 => 0x10b
  | 93 => 0x134b94
  | 94 => 0x134cd5
  | 95 => 0xccb8b1e
  | 96 => 0x14b94
  | 97 => 0x19cb94
  | 98 => 0x1a0b94
  | 99 => 0xbccd5
  | 100 => 0x1a8b94
  | 101 => 0x140b96
  | 102 => 0x14cd5
  | 103 => 0x19ccd5
  | 104 => 0x1a0cd5
  | 105 => 0x1a4cd5
  | 106 => 0x154cd6
  | _ => 0
def gbN (k : Nat) : Nat :=
  match k with
  | 8 => 1
  | 7 => 74
  | 6 => 1139
  | 5 => 1584
  | 4 => 520
  | 3 => 94
  | 2 => 20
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
  | 7 => packedAt gbK7 (2092+((h/24+packedAt gbK7 (1924+(h % 24)*7) 7) % 89)*8) 8
  | 6 => packedAt gbK6 (46312+((h/379+packedAt gbK6 (42143+(h % 379)*11) 11) % 1367)*12) 12
  | 5 => packedAt gbK5 (82368+((h/528+packedAt gbK5 (76032+(h % 528)*12) 12) % 2300)*12) 12
  | 4 => packedAt gbK4 (32410+((h/173+packedAt gbK4 (30680+(h % 173)*10) 10) % 913)*11) 11
  | 3 => packedAt gbK3 (6797+((h/31+packedAt gbK3 (6580+(h % 31)*7) 7) % 113)*8) 8
  | 2 => packedAt gbK2 (1650+((h/6+packedAt gbK2 (1620+(h % 6)*5) 5) % 25)*6) 6
  | _ => 0
def gbPos : Nat → Bits
  | 0 => ((354111432683569 * 1000000000000000 + 611761104899825) * 1000000000000000 + 735080660464847)
  | 1 => (((5 * 1000000000000000 + 363247221511091) * 1000000000000000 + 266380103315036) * 1000000000000000 + 534643296455475)
  | 2 => ((11144938704839 * 1000000000000000 + 19411732241136) * 1000000000000000 + 738201686477884)
  | 3 => (((5 * 1000000000000000 + 697840408858393) * 1000000000000000 + 108340511014505) * 1000000000000000 + 908172312285120)
  | 4 => ((10633823 * 1000000000000000 + 966278118057410) * 1000000000000000 + 859428082610176)
  | 5 => (((5 * 1000000000000000 + 708990760190015) * 1000000000000000 + 557953816894567) * 1000000000000000 + 541655465885696)
  | _ => 0
def gbNeg : Nat → Bits
  | 0 => ((11156157399508 * 1000000000000000 + 57953433747469) * 1000000000000000 + 350384009482309)
  | 1 => ((361083851940249 * 1000000000000000 + 633880325480229) * 1000000000000000 + 25555321340178)
  | 2 => (((2 * 1000000000000000 + 950199164833992) * 1000000000000000 + 428489266156854) * 1000000000000000 + 738629848763432)
  | 3 => (((3 * 1000000000000000 + 858769466766573) * 1000000000000000 + 247698648937216) * 1000000000000000 + 358111503453824)
  | 4 => ((179802659421071 * 1000000000000000 + 276262782150359) * 1000000000000000 + 651091920936960)
  | 5 => (((4 * 1000000000000000 + 604825171221636) * 1000000000000000 + 705588340898645) * 1000000000000000 + 331624249524224)
  | _ => 0
def gbAtlas : Atlas := ⟨8,rawDecor 63 gbPos gbNeg, ((((((((((13354 * 1000000000000000 + 397094232445072) * 1000000000000000 + 775243779946223) * 1000000000000000 + 651523330840772) * 1000000000000000 + 271310027253664) * 1000000000000000 + 220222355935461) * 1000000000000000 + 236794913371284) * 1000000000000000 + 569815139742245) * 1000000000000000 + 750478741570286) * 1000000000000000 + 208661325445150) * 1000000000000000 + 841006735421160), gbN, gbR, gbH, gbI⟩
end PEqualNP.Outside.L_meta_120300.SmallBody
namespace PEqualNP.Outside.L_meta_120300.SmallBody
open PEqualNP.Outside.L_meta_120300.SmallBody.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_3_0 : Interval s0Atlas 3 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls0_3 : Interval s0Atlas 3 0 1 := bs0_3_0
theorem alls0 : ∀ k ≤ 3, ∀ i < count s0Atlas k, checkRow s0Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls0_3 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs1_2_0 : Interval s1Atlas 2 0 4 := block_range (n:=4) (by decide +kernel)
theorem alls1_2 : Interval s1Atlas 2 0 4 := bs1_2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs1_3_0 : Interval s1Atlas 3 0 21 := block_range (n:=21) (by decide +kernel)
theorem alls1_3 : Interval s1Atlas 3 0 21 := bs1_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs1_4_0 : Interval s1Atlas 4 0 17 := block_range (n:=17) (by decide +kernel)
theorem alls1_4 : Interval s1Atlas 4 0 17 := bs1_4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs1_5_0 : Interval s1Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls1_5 : Interval s1Atlas 5 0 1 := bs1_5_0
theorem alls1 : ∀ k ≤ 5, ∀ i < count s1Atlas k, checkRow s1Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls1_2 i (by omega) hi
  · exact alls1_3 i (by omega) hi
  · exact alls1_4 i (by omega) hi
  · exact alls1_5 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_2_0 : Interval s2Atlas 2 0 4 := block_range (n:=4) (by decide +kernel)
theorem alls2_2 : Interval s2Atlas 2 0 4 := bs2_2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_3_0 : Interval s2Atlas 3 0 21 := block_range (n:=21) (by decide +kernel)
theorem alls2_3 : Interval s2Atlas 3 0 21 := bs2_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_4_0 : Interval s2Atlas 4 0 17 := block_range (n:=17) (by decide +kernel)
theorem alls2_4 : Interval s2Atlas 4 0 17 := bs2_4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_5_0 : Interval s2Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls2_5 : Interval s2Atlas 5 0 1 := bs2_5_0
theorem alls2 : ∀ k ≤ 5, ∀ i < count s2Atlas k, checkRow s2Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls2_2 i (by omega) hi
  · exact alls2_3 i (by omega) hi
  · exact alls2_4 i (by omega) hi
  · exact alls2_5 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs3_2_0 : Interval s3Atlas 2 0 4 := block_range (n:=4) (by decide +kernel)
theorem alls3_2 : Interval s3Atlas 2 0 4 := bs3_2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs3_3_0 : Interval s3Atlas 3 0 16 := block_range (n:=16) (by decide +kernel)
theorem alls3_3 : Interval s3Atlas 3 0 16 := bs3_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs3_4_0 : Interval s3Atlas 4 0 13 := block_range (n:=13) (by decide +kernel)
theorem alls3_4 : Interval s3Atlas 4 0 13 := bs3_4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs3_5_0 : Interval s3Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls3_5 : Interval s3Atlas 5 0 1 := bs3_5_0
theorem alls3 : ∀ k ≤ 5, ∀ i < count s3Atlas k, checkRow s3Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls3_2 i (by omega) hi
  · exact alls3_3 i (by omega) hi
  · exact alls3_4 i (by omega) hi
  · exact alls3_5 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs4_2_0 : Interval s4Atlas 2 0 4 := block_range (n:=4) (by decide +kernel)
theorem alls4_2 : Interval s4Atlas 2 0 4 := bs4_2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs4_3_0 : Interval s4Atlas 3 0 16 := block_range (n:=16) (by decide +kernel)
theorem alls4_3 : Interval s4Atlas 3 0 16 := bs4_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs4_4_0 : Interval s4Atlas 4 0 13 := block_range (n:=13) (by decide +kernel)
theorem alls4_4 : Interval s4Atlas 4 0 13 := bs4_4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs4_5_0 : Interval s4Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls4_5 : Interval s4Atlas 5 0 1 := bs4_5_0
theorem alls4 : ∀ k ≤ 5, ∀ i < count s4Atlas k, checkRow s4Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls4_2 i (by omega) hi
  · exact alls4_3 i (by omega) hi
  · exact alls4_4 i (by omega) hi
  · exact alls4_5 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_2_0 : Interval s5Atlas 2 0 4 := block_range (n:=4) (by decide +kernel)
theorem alls5_2 : Interval s5Atlas 2 0 4 := bs5_2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_3_0 : Interval s5Atlas 3 0 16 := block_range (n:=16) (by decide +kernel)
theorem alls5_3 : Interval s5Atlas 3 0 16 := bs5_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_4_0 : Interval s5Atlas 4 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_4_32 : Interval s5Atlas 4 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_4_64 : Interval s5Atlas 4 64 28 := block_range (n:=28) (by decide +kernel)
theorem alls5_4 : Interval s5Atlas 4 0 92 := (concat bs5_4_0 (concat bs5_4_32 bs5_4_64))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_5_0 : Interval s5Atlas 5 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_5_32 : Interval s5Atlas 5 32 12 := block_range (n:=12) (by decide +kernel)
theorem alls5_5 : Interval s5Atlas 5 0 44 := (concat bs5_5_0 bs5_5_32)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_6_0 : Interval s5Atlas 6 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls5_6 : Interval s5Atlas 6 0 1 := bs5_6_0
theorem alls5 : ∀ k ≤ 6, ∀ i < count s5Atlas k, checkRow s5Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls5_2 i (by omega) hi
  · exact alls5_3 i (by omega) hi
  · exact alls5_4 i (by omega) hi
  · exact alls5_5 i (by omega) hi
  · exact alls5_6 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_2_0 : Interval gbAtlas 2 0 20 := block_range (n:=20) (by decide +kernel)
theorem allgb_2 : Interval gbAtlas 2 0 20 := bgb_2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_0 : Interval gbAtlas 3 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_32 : Interval gbAtlas 3 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_64 : Interval gbAtlas 3 64 30 := block_range (n:=30) (by decide +kernel)
theorem allgb_3 : Interval gbAtlas 3 0 94 := (concat bgb_3_0 (concat bgb_3_32 bgb_3_64))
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
theorem bgb_4_512 : Interval gbAtlas 4 512 8 := block_range (n:=8) (by decide +kernel)
theorem allgb_4 : Interval gbAtlas 4 0 520 := (concat (concat (concat (concat bgb_4_0 bgb_4_32) (concat bgb_4_64 bgb_4_96)) (concat (concat bgb_4_128 bgb_4_160) (concat bgb_4_192 bgb_4_224))) (concat (concat (concat bgb_4_256 bgb_4_288) (concat bgb_4_320 bgb_4_352)) (concat (concat bgb_4_384 bgb_4_416) (concat bgb_4_448 (concat bgb_4_480 bgb_4_512)))))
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
theorem bgb_5_1568 : Interval gbAtlas 5 1568 16 := block_range (n:=16) (by decide +kernel)
theorem allgb_5 : Interval gbAtlas 5 0 1584 := (concat (concat (concat (concat (concat bgb_5_0 (concat bgb_5_32 bgb_5_64)) (concat bgb_5_96 (concat bgb_5_128 bgb_5_160))) (concat (concat bgb_5_192 (concat bgb_5_224 bgb_5_256)) (concat bgb_5_288 (concat bgb_5_320 bgb_5_352)))) (concat (concat (concat bgb_5_384 (concat bgb_5_416 bgb_5_448)) (concat bgb_5_480 (concat bgb_5_512 bgb_5_544))) (concat (concat bgb_5_576 (concat bgb_5_608 bgb_5_640)) (concat (concat bgb_5_672 bgb_5_704) (concat bgb_5_736 bgb_5_768))))) (concat (concat (concat (concat bgb_5_800 (concat bgb_5_832 bgb_5_864)) (concat bgb_5_896 (concat bgb_5_928 bgb_5_960))) (concat (concat bgb_5_992 (concat bgb_5_1024 bgb_5_1056)) (concat bgb_5_1088 (concat bgb_5_1120 bgb_5_1152)))) (concat (concat (concat bgb_5_1184 (concat bgb_5_1216 bgb_5_1248)) (concat bgb_5_1280 (concat bgb_5_1312 bgb_5_1344))) (concat (concat bgb_5_1376 (concat bgb_5_1408 bgb_5_1440)) (concat (concat bgb_5_1472 bgb_5_1504) (concat bgb_5_1536 bgb_5_1568))))))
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
theorem bgb_6_1120 : Interval gbAtlas 6 1120 19 := block_range (n:=19) (by decide +kernel)
theorem allgb_6 : Interval gbAtlas 6 0 1139 := (concat (concat (concat (concat (concat bgb_6_0 bgb_6_32) (concat bgb_6_64 bgb_6_96)) (concat (concat bgb_6_128 bgb_6_160) (concat bgb_6_192 (concat bgb_6_224 bgb_6_256)))) (concat (concat (concat bgb_6_288 bgb_6_320) (concat bgb_6_352 bgb_6_384)) (concat (concat bgb_6_416 bgb_6_448) (concat bgb_6_480 (concat bgb_6_512 bgb_6_544))))) (concat (concat (concat (concat bgb_6_576 bgb_6_608) (concat bgb_6_640 bgb_6_672)) (concat (concat bgb_6_704 bgb_6_736) (concat bgb_6_768 (concat bgb_6_800 bgb_6_832)))) (concat (concat (concat bgb_6_864 bgb_6_896) (concat bgb_6_928 bgb_6_960)) (concat (concat bgb_6_992 bgb_6_1024) (concat bgb_6_1056 (concat bgb_6_1088 bgb_6_1120))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_7_0 : Interval gbAtlas 7 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_7_32 : Interval gbAtlas 7 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_7_64 : Interval gbAtlas 7 64 10 := block_range (n:=10) (by decide +kernel)
theorem allgb_7 : Interval gbAtlas 7 0 74 := (concat bgb_7_0 (concat bgb_7_32 bgb_7_64))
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

theorem bounds0 (cert : Complete s0Atlas) : Lower true (roots s0Atlas) (target s0Atlas) 4 := by
  have ready : Ready s0Atlas (asRow s0Pos) (asRow s0Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 1 zero, 4, 6),(inputs.getD 2 zero, 2, 6),(inputs.getD 3 zero, 2, 10),(inputs.getD 4 zero, 4, 20)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds1 (cert : Complete s1Atlas) : Lower true (roots s1Atlas) (target s1Atlas) 6 := by
  have ready : Ready s1Atlas (asRow s1Pos) (asRow s1Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 1, 9),(inputs.getD 4 zero, 1, 17),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds2 (cert : Complete s2Atlas) : Lower true (roots s2Atlas) (target s2Atlas) 6 := by
  have ready : Ready s2Atlas (asRow s2Pos) (asRow s2Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 2, 3),(inputs.getD 1 zero, 1, 3),(inputs.getD 3 zero, 1, 9),(inputs.getD 4 zero, 1, 17),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds3 (cert : Complete s3Atlas) : Lower true (roots s3Atlas) (target s3Atlas) 6 := by
  have ready : Ready s3Atlas (asRow s3Pos) (asRow s3Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 2, 3),(inputs.getD 1 zero, 1, 3),(inputs.getD 2 zero, 1, 5),(inputs.getD 4 zero, 1, 17),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds4 (cert : Complete s4Atlas) : Lower true (roots s4Atlas) (target s4Atlas) 6 := by
  have ready : Ready s4Atlas (asRow s4Pos) (asRow s4Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 2, 3),(inputs.getD 1 zero, 1, 3),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 1, 9),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds5 (cert : Complete s5Atlas) : Lower true (roots s5Atlas) (target s5Atlas) 7 := by
  have ready : Ready s5Atlas (asRow s5Pos) (asRow s5Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 2, 3),(inputs.getD 1 zero, 1, 3),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 1, 9),(inputs.getD 4 zero, 1, 17)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem boundgb (cert : Complete gbAtlas) (ss : ∀ v : Fin 6, Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD v.val zero)) (SBf v.val)) : Lower true (roots gbAtlas) (target gbAtlas) 9 := by
  have ready : Ready gbAtlas (asRow gbPos) (asRow gbNeg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ _; exact ss ⟨min ((tip gbAtlas k i % 8)-1) 5,by omega⟩
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 2, 3),(inputs.getD 1 zero, 1, 3),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 1, 9),(inputs.getD 4 zero, 1, 17),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
def fullRoots : List Sig := [inputs.getD 6 zero,inputs.getD 2 zero,inputs.getD 3 zero,inputs.getD 5 zero,inputs.getD 4 zero,inputs.getD 1 zero,inputs.getD 0 zero]
def fullWord : Sig := ((((((((((13407 * 1000000000000000 + 794291023177593) * 1000000000000000 + 442684237295483) * 1000000000000000 + 691766878101936) * 1000000000000000 + 359174029006191) * 1000000000000000 + 530901748700971) * 1000000000000000 + 649860467555983) * 1000000000000000 + 510746219936148) * 1000000000000000 + 123412140343445) * 1000000000000000 + 921013511414092) * 1000000000000000 + 902014494895848)
theorem fullBound (certs0 : Complete s0Atlas) (certs1 : Complete s1Atlas) (certs2 : Complete s2Atlas) (certs3 : Complete s3Atlas) (certs4 : Complete s4Atlas) (certs5 : Complete s5Atlas) (certgb : Complete gbAtlas) : Lower true fullRoots fullWord 10 := by
  have s0 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 0 zero)) (SBf 0) :=
    slice_correct (ms:=fixRows 33 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds0 certs0)
  have s1 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 1 zero)) (SBf 1) :=
    slice_correct (ms:=fixRows 2 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds1 certs1)
  have s2 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 2 zero)) (SBf 2) :=
    slice_correct (ms:=fixRows 4 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds2 certs2)
  have s3 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 3 zero)) (SBf 3) :=
    slice_correct (ms:=fixRows 8 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds3 certs3)
  have s4 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 4 zero)) (SBf 4) :=
    slice_correct (ms:=fixRows 16 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds4 certs4)
  have s5 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 5 zero)) (SBf 5) :=
    slice_correct (ms:=fixRows 32 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds5 certs5)
  have allCuts : ∀ v : Fin 6, Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD v.val zero)) (SBf v.val) := by
    intro v
    fin_cases v
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · exact s5
  have low := boundgb certgb allCuts
  have lift := lift_ok (u:=true) (ms:=fixRows 64 0) (raw:=fullRoots) (T:=fullWord) (xs:=[(inputs.getD 6 zero,1,65)]) (by decide +kernel) (proper_of _ (by decide +kernel)) (proper_of _ (by decide +kernel)) low
  have hc : ((([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card) = 1 := by decide +kernel
  rw [hc] at lift
  exact lift
def posted (x : Fin 7 → Bool) := decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true)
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
  unfold PEqualNP.Outside.L_meta_120300.SmallBody.Model.Repr at out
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

def mono : List Gate := [⟨.or,[3,4]⟩,⟨.or,[7,5]⟩,⟨.and,[8,6]⟩,⟨.or,[0,1]⟩,⟨.or,[10,2]⟩,⟨.or,[5,6]⟩,⟨.and,[11,12]⟩,⟨.or,[0,1]⟩,⟨.and,[14,4]⟩,⟨.or,[9,13]⟩,⟨.or,[16,15]⟩]
theorem monoShape : ∀ g ∈ mono, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2 := by simp [mono]
theorem monoEval : ∀ x, Circuit.eval ⟨mono,17⟩ (List.ofFn x)=posted x := by decide +kernel
theorem solve (low : Lower true fullRoots fullWord 10) : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true) := by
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
end PEqualNP.Outside.L_meta_120300.SmallBody

namespace PEqualNP.Outside.L_meta_120300.SmallResult

open PEqualNP.Outside.L_meta_120300.SmallBody in

theorem noSavings : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true) :=
  solve (fullBound alls0 alls1 alls2 alls3 alls4 alls5 allgb)

end PEqualNP.Outside.L_meta_120300.SmallResult

namespace PEqualNP.Outside.L_meta_120300.TwinLift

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

def ren (i : Nat) : Nat := if i < 7 then ([5, 6, 4, 3, 2, 8, 7] : List ℕ).getD i 0 else i + 2

def merged (x : Fin 8 → Bool) : Fin 7 → Bool := ![x 5, x 6, x 4, x 3, x 2, x 0 || x 1, x 7]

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

end PEqualNP.Outside.L_meta_120300.TwinLift

namespace PEqualNP.Outside.L_meta_120300.Elim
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

end PEqualNP.Outside.L_meta_120300.Elim

namespace PEqualNP.Outside.L_meta_120300.Permute
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity TwinLift

def reorder (y : Fin 8 → Bool) : Fin 8 → Bool := ![y 5, y 7, y 4, y 3, y 2, y 0, y 1, y 6]
def perm (i : ℕ) : ℕ := if i < 8 then ([5, 7, 4, 3, 2, 0, 1, 6] : List ℕ).getD i 0 else i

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

end PEqualNP.Outside.L_meta_120300.Permute

namespace PEqualNP.Outside.L_meta_120300.Target

def edge {n : ℕ} (es : List ℕ) (x : Fin n → Bool) := decide (∃ i < es.length / 2,
    (List.ofFn x).getD (es.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (es.getD (2 * i + 1) 0) false = true)
def graph7 : (Fin 7 → Bool) → Bool := edge [0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6]
def graph8 : (Fin 8 → Bool) → Bool := edge [0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7]
def standard (x : Fin 8 → Bool) : Bool := graph8 (Permute.reorder x)

theorem dep : ∃ x : Fin 8 → Bool, standard (Function.update x (Fin.last 7) (!x (Fin.last 7))) ≠ standard x :=
  ⟨fun i => decide (i = 0), by decide +kernel⟩

theorem nonconst : ∃ y y' : Fin 7 → Bool,
    standard (Fin.snoc y false) ≠ standard (Fin.snoc y' false) :=
  ⟨fun _ => false, fun i => decide (i = 0 ∨ i = 4), by decide +kernel⟩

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
end PEqualNP.Outside.L_meta_120300.Target

open PEqualNP.Outside.L_meta_120300 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_120300 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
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
