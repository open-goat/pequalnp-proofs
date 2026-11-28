import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55231.LiveCircuits
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 256
def zero : Sig := 0
def one : Sig := BitVec.allOnes 256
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

def bit (i : Fin 256) (a : Sig) : Bool := a.getLsbD i.val
lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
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
lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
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

lemma extract {u target} (gs : List Gate) (w : List Sig)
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

lemma b_read (i) (w : List Sig) (j : Nat) :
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

lemma execute_bits (gs : List Gate) (i) (w : List Sig)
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

abbrev Row := Fin 256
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

def inputs : List Sig := [(((((((0xaaaaaaaaaaaaaaaa * 18446744073709551616 + 0xaaaaaaaaaaaaaaaa) * 18446744073709551616 + 0xaaaaaaaaaaaaaaaa) * 18446744073709551616 + 0xaaaaaaaaaaaaaaaa) * 18446744073709551616 + 0xaaaaaaaaaaaaaaaa) * 18446744073709551616 + 0xaaaaaaaaaaaaaaaa) * 18446744073709551616 + 0xaaaaaaaaaaaaaaaa) * 18446744073709551616 + 0xaaaaaaaaaaaaaaaa),(((((((0xcccccccccccccccc * 18446744073709551616 + 0xcccccccccccccccc) * 18446744073709551616 + 0xcccccccccccccccc) * 18446744073709551616 + 0xcccccccccccccccc) * 18446744073709551616 + 0xcccccccccccccccc) * 18446744073709551616 + 0xcccccccccccccccc) * 18446744073709551616 + 0xcccccccccccccccc) * 18446744073709551616 + 0xcccccccccccccccc),(((((((0xf0f0f0f0f0f0f0f0 * 18446744073709551616 + 0xf0f0f0f0f0f0f0f0) * 18446744073709551616 + 0xf0f0f0f0f0f0f0f0) * 18446744073709551616 + 0xf0f0f0f0f0f0f0f0) * 18446744073709551616 + 0xf0f0f0f0f0f0f0f0) * 18446744073709551616 + 0xf0f0f0f0f0f0f0f0) * 18446744073709551616 + 0xf0f0f0f0f0f0f0f0) * 18446744073709551616 + 0xf0f0f0f0f0f0f0f0),(((((((0xff00ff00ff00ff00 * 18446744073709551616 + 0xff00ff00ff00ff00) * 18446744073709551616 + 0xff00ff00ff00ff00) * 18446744073709551616 + 0xff00ff00ff00ff00) * 18446744073709551616 + 0xff00ff00ff00ff00) * 18446744073709551616 + 0xff00ff00ff00ff00) * 18446744073709551616 + 0xff00ff00ff00ff00) * 18446744073709551616 + 0xff00ff00ff00ff00),(((((((0xffff0000ffff0000 * 18446744073709551616 + 0xffff0000ffff0000) * 18446744073709551616 + 0xffff0000ffff0000) * 18446744073709551616 + 0xffff0000ffff0000) * 18446744073709551616 + 0xffff0000ffff0000) * 18446744073709551616 + 0xffff0000ffff0000) * 18446744073709551616 + 0xffff0000ffff0000) * 18446744073709551616 + 0xffff0000ffff0000),(((((((0xffffffff00000000 * 18446744073709551616 + 0xffffffff00000000) * 18446744073709551616 + 0xffffffff00000000) * 18446744073709551616 + 0xffffffff00000000) * 18446744073709551616 + 0xffffffff00000000) * 18446744073709551616 + 0xffffffff00000000) * 18446744073709551616 + 0xffffffff00000000) * 18446744073709551616 + 0xffffffff00000000),(((((((0xffffffffffffffff * 18446744073709551616 + 0x0) * 18446744073709551616 + 0xffffffffffffffff) * 18446744073709551616 + 0x0) * 18446744073709551616 + 0xffffffffffffffff) * 18446744073709551616 + 0x0) * 18446744073709551616 + 0xffffffffffffffff) * 18446744073709551616 + 0x0),(((((((0xffffffffffffffff * 18446744073709551616 + 0xffffffffffffffff) * 18446744073709551616 + 0x0) * 18446744073709551616 + 0x0) * 18446744073709551616 + 0xffffffffffffffff) * 18446744073709551616 + 0xffffffffffffffff) * 18446744073709551616 + 0x0) * 18446744073709551616 + 0x0),(((((((0xffffffffffffffff * 18446744073709551616 + 0xffffffffffffffff) * 18446744073709551616 + 0xffffffffffffffff) * 18446744073709551616 + 0xffffffffffffffff) * 18446744073709551616 + 0x0) * 18446744073709551616 + 0x0) * 18446744073709551616 + 0x0) * 18446744073709551616 + 0x0)]
def graph : Sig := (((((((0xffffffffffffffff * 18446744073709551616 + 0xffffffffffeaeae8) * 18446744073709551616 + 0xfffefefcfffafaf8) * 18446744073709551616 + 0xffeeeeecffeaeae8) * 18446744073709551616 + 0xffffffffffffffff) * 18446744073709551616 + 0xffffffffffeaeae8) * 18446744073709551616 + 0xfffefefcfffafaf8) * 18446744073709551616 + 0xffeeeeecffeaeae8)
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 2) || (x 1 && x 5) || (x 2 && x 6) || (x 3 && x 4) || (x 5 && x 7) || (x 6 && x 7)
theorem edge_table : ∀ r : Row, bit r graph = edge (sample r) := by decide +kernel
theorem graph_proper : proper graph := by unfold proper; decide +kernel
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = inputs.map (bit r) := by
  rw [←input_list]
  rw [List.map_ofFn]
  rfl

theorem table_eval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates inputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl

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
  if h : r.val < 256-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(256-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 256 (256-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 256-d.val <;> simp [shifted,h,r.isLt]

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

end PEqualNP.Outside.L_meta_55231.LiveCircuits
namespace PEqualNP.Outside.L_meta_55231.Certificate
open PEqualNP.Outside.L_meta_55231.LiveCircuits
structure Spec where
 roots : List Sig
 target : Sig
 negativeRows : List Row
 slices : List (Sig × Nat)
 plans : List (List Nat)
 codes : Array Nat
 width : Nat
def swapRows (v : Nat) : Move :=
 let i := v % 16
 let j := v / 16
 let a := inputs.getD i zero
 let b := inputs.getD j zero
 (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 256 ((1 <<< j)-(1 <<< i)))
def permWord (g : Spec) (p : Nat) (w : Sig) := movedWord ((g.plans.getD p []).map swapRows) w
variable (g : Spec)
abbrev Entry := Nat × List Nat × Nat × Nat × List Nat
def Entry.cap (x : Entry) : Nat := x.1
def Entry.program (x : Entry) : List Nat := x.2.1
def Entry.livingMask (x : Entry) : Nat := x.2.2.1
def Entry.badMask (x : Entry) : Nat := x.2.2.2.1
def Entry.codes (x : Entry) : List Nat := x.2.2.2.2
def unpackGates (ws : List Sig) : List Nat → List Choice
 | [] => []
 | g::gs => let c : Choice := (g/1024,ws.getD (g % 32) 0,ws.getD ((g/32)%32) 0)
            c :: unpackGates (ws++[choiceVal c]) gs
def selectMask {α : Type} (m : Nat) : List α → List α
 | [] => []
 | w::ws => if m.testBit 0 then w::selectMask (m/2) ws else selectMask (m/2) ws
def choicesOf (e : Entry) := unpackGates g.roots e.program
def stateOf (e : Entry) := selectMask e.livingMask (g.roots++(choicesOf g e).map choiceVal)
def candidates (r : Row) : List Sig → Sig
 | [] => g.target
 | w::ws => (if bit r w then w else ~~~w) &&& candidates r ws
def indist (e : Entry) (ws : List Sig) := (selectMask e.badMask g.negativeRows).any fun r => candidates g r ws != 0
def pop (x : Nat) := (BitVec.ofNat 16 x).cpop.toNat
def readCode (e : Entry) (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : Nat :=
 let ia := ws.idxOf a
 let ib := ws.idxOf b
 let lo := min ia ib
 let hi := max ia ib
 let block := e.codes.getD (hi*(hi-1)/2+lo) 0
 let dir := ia < ib
 let slot := 4*(if dir then d else flipOp d)+(if dir then ka.toNat+2*kb.toNat else kb.toNat+2*ka.toNat)
 if block.testBit slot then (g.codes[(block >>> (16+g.width*pop (block % (2^slot)))) % (2^g.width)]?).getD 0 else 0
def verifyCut (cap : Nat) (cs : List Choice) (ch : List Sig) (code : Nat) : Bool :=
 match g.slices[code % 64-1]? with
 | none => false
 | some (dom,lb) =>
  let witness := selectMask (code/64) cs
  match makePool true dom g.roots witness with
  | none => false
  | some pool => poolCut true dom lb cap witness.length pool ch
def verifyIso (db : Array Entry) (cap : Nat) (ch : List Sig) (code : Nat) : Bool :=
 let key := code-16384
 let j := key/g.plans.length
 let dest := (db[j]?).getD default
 decide (j < db.size) && (dest.cap==cap) && decide ((ch.map (permWord g (key % g.plans.length))).toFinset = (stateOf g dest).toFinset)
def verifyChild (db : Array Entry) (e : Entry) (steps : List Choice) (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : Bool :=
 let y := bin d a b
 let ch := childTwo ws a b d ka kb
 if b.toNat ≤ a.toNat then true else
 if a==b || ws.contains y || y==zero || y==one || decide (e.cap<ch.length) then true
 else
 let code := readCode g e ws a b d ka kb
 if code==0 then indist g e ch else if 16384≤code then verifyIso g db (e.cap-1) ch code
 else verifyCut g (e.cap-1) (steps++[(d,a,b)]) ch code
def verify (db : Array Entry) (e : Entry) : Bool :=
 let ws := stateOf g e
 let cs := choicesOf g e
 decide (0 < e.cap) && decide ws.Nodup && !ws.contains g.target &&
 ws.all fun a => ws.all fun b => [0,1,2,3].all fun d => [false,true].all fun ka => [false,true].all fun kb => verifyChild g db e cs ws a b d ka kb

variable {g : Spec}
structure Good (g : Spec) : Prop where
 negatives : ∀ r ∈ g.negativeRows, bit r g.target = false
 slices : ∀ s ∈ g.slices, Slice true g.roots g.target s.1 s.2
 perms : ∀ p : Nat, permWord g p g.target = g.target ∧
  ∀ r : Row, movedRow ((g.plans.getD p []).map swapRows)
    (movedRow ((g.plans.getD p []).reverse.map swapRows) r) = r

theorem selectMask_sub {α : Type} (m : Nat) (xs : List α) : (selectMask m xs).Sublist xs := by
 induction xs generalizing m with
 | nil => exact List.Sublist.slnil
 | cons a xs ih =>
  unfold selectMask
  split
  · exact List.Sublist.cons₂ _ (ih _)
  · exact List.Sublist.cons _ (ih _)

theorem candBit (r s : Row) (ws : List Sig) :
 bit s (candidates g r ws) = true ↔ bit s g.target = true ∧ ∀ w ∈ ws, bit r w = bit s w := by
 induction ws with
 | nil => simp [candidates]
 | cons a ws ih =>
  have ba (x y : Sig) : bit s (x &&& y) = (bit s x && bit s y) := BitVec.getLsbD_and
  have bn (x : Sig) : bit s (~~~x) = !bit s x := by
   simp only [bit,BitVec.getLsbD_not,s.isLt,decide_true,Bool.true_and]
  cases hr : bit r a <;> cases hs : bit s a <;>
   simp only [candidates,hr,Bool.false_eq_true,ite_false,ite_true,ba,bn,hs,Bool.and_eq_true,
    ih,List.forall_mem_cons] <;> simp_all

theorem indistSound (good : Good g) {e ws} (bad : indist g e ws = true) (k : Nat) :
 Impossible true g.target k ws.toFinset := by
 obtain ⟨s,hs,hbad⟩ := List.any_eq_true.mp bad
 have hn := good.negatives s ((selectMask_sub e.badMask g.negativeRows).subset hs)
 intro l _ run
 have z : candidates g s ws = 0 := by
  apply bit_ext
  intro r
  cases e : bit r (candidates g s ws)
  · exact (bit_zero _).symm
  · obtain ⟨yes,all⟩ := (candBit _ _ _).mp e
    obtain ⟨w,hw,sep⟩ := live_row_difference run (show bit r g.target ≠ bit s g.target by simp [yes,hn])
    exact False.elim (sep (all w (List.mem_toFinset.mp hw)).symm)
 simp [z] at hbad

theorem isoTransfer (good : Good g) (p : Nat) (ws : List Sig) (k : Nat)
 (h : Impossible true g.target k (ws.map (permWord g p)).toFinset) :
 Impossible true g.target k ws.toFinset := by
 intro n hn run
 let ms := (g.plans.getD p []).map swapRows
 have onto : Function.Surjective (movedRow ms) := fun r =>
  ⟨movedRow ((g.plans.getD p []).reverse.map swapRows) r,(good.perms p).2 r⟩
 have hr := live_rename run (movedRow ms) onto
 have eq : rename (movedRow ms) = permWord g p := funext fun w => (moved_eq_rename ms w).symm
 rw [eq,(good.perms p).1] at hr
 have seteq : ws.toFinset.image (permWord g p) = (ws.map (permWord g p)).toFinset := by ext w; simp
 exact h n hn (seteq ▸ hr)

theorem verifiedCut (good : Good g) {cap cs ch code}
 (nd : ch.Nodup) (ok : verifyCut g cap cs ch code = true) :
 Impossible true g.target cap ch.toFinset := by
 unfold verifyCut at ok
 cases hs : g.slices[code % 64-1]? with
 | none => rw [hs] at ok; contradiction
 | some s =>
  obtain ⟨dom,lb⟩ := s
  rw [hs] at ok
  let witness := selectMask (code/64) cs
  change (match makePool true dom g.roots witness with
   | none => false
   | some pool => poolCut true dom lb cap witness.length pool ch) = true at ok
  cases hp : makePool true dom g.roots witness with
  | none => rw [hp] at ok; contradiction
  | some pool =>
   apply poolCut_sound (good.slices (dom,lb) (List.mem_of_getElem? hs)) witness hp nd
   rw [hp] at ok
   exact ok

theorem verifiedIso (good : Good g) {db cap ch code} (ok : verifyIso g db cap ch code = true)
 (prev : ∀ j, j < db.size → (db[j]?.getD default).cap = cap →
  Impossible true g.target (db[j]?.getD default).cap (stateOf g (db[j]?.getD default)).toFinset) :
 Impossible true g.target cap ch.toFinset := by
 let j := (code-16384)/g.plans.length
 let p := (code-16384)%g.plans.length
 let dest := db[j]?.getD default
 simp only [verifyIso,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
 obtain ⟨⟨hj,hcap⟩,eq⟩ := ok
 apply isoTransfer good p ch cap
 rw [eq]
 exact hcap ▸ prev j hj hcap

theorem childSwap {u : Bool} {d : Nat} (hd : allowed u d) (ws : List Sig)
    (a b : Sig) (ka kb : Bool) :
    (childTwo ws a b d ka kb).Perm (childTwo ws b a (flipOp d) kb ka) := by
  unfold childTwo
  rw [bin_flip hd a b, List.erase_comm a b]
  apply List.Perm.cons
  cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ↓reduceIte]
  all_goals first | exact List.Perm.refl _ | exact List.Perm.swap _ _ _

theorem enumStepOrdered {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a.toNat < b.toNat → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  apply enum_step hn out
  intro a ha b hb d hd ka kb ne fresh pr sz
  rcases lt_or_gt_of_ne (fun eq => ne (BitVec.toNat_inj.mp eq)) with lt | gt
  · exact twoStep a ha b hb d hd ka kb lt fresh pr sz
  · have eq := bin_flip hd a b
    have perm := childSwap hd ws a b ka kb
    have hs := twoStep b hb a ha (flipOp d) (flip_flip hd).1 kb ka gt
      (eq ▸ fresh) (eq ▸ pr) (perm.length_eq ▸ sz)
    have eqSet : (childTwo ws a b d ka kb).toFinset = (childTwo ws b a (flipOp d) kb ka).toFinset := by
      ext x
      simpa only [List.mem_toFinset] using (perm.mem_iff : x ∈ _ ↔ x ∈ _)
    exact eqSet.symm ▸ hs

theorem nodeSound (good : Good g) {db e} (ok : verify g db e = true)
 (prev : ∀ j, j < db.size → (db[j]?.getD default).cap < e.cap →
  Impossible true g.target (db[j]?.getD default).cap (stateOf g (db[j]?.getD default)).toFinset) :
 Impossible true g.target e.cap (stateOf g e).toFinset := by
 let ws := stateOf g e
 let cs := choicesOf g e
 simp only [verify,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true] at ok
 obtain ⟨⟨⟨pos,nd⟩,notout⟩,all⟩ := ok
 apply enumStepOrdered nd (by simpa using notout)
 intro a ha b hb d hd ka kb lt fresh prop len
 have reverse : ¬b.toNat ≤ a.toNat := Nat.not_le.mpr lt
 have ne : a ≠ b := fun eq => (Nat.lt_irrefl _) (eq ▸ lt)
 have op : d ∈ [0,1,2,3] := by rcases allowed_four hd with h|h|h|h <;> simp_all
 have ka' : ka ∈ [false,true] := by cases ka <;> simp
 have kb' : kb ∈ [false,true] := by cases kb <;> simp
 have chk := all a ha b hb d op ka ka' kb kb'
 have nz := prop.1
 have no := prop.2
 simp only [verifyChild,beq_iff_eq,List.contains_iff_mem,Bool.or_eq_true,decide_eq_true_eq,
  reverse,ne,fresh,nz,no,Nat.not_lt.mpr len,or_self,ite_false] at chk
 split at chk
 · exact indistSound good chk _
 · split at chk
   · have dec : e.cap-1 < e.cap := by omega
     exact verifiedIso good chk (fun j hj heq => prev j hj (heq.trans_lt dec))
   · apply verifiedCut good _ chk
     unfold childTwo kept
     have nodup := nd
     have rn : ((ws.erase a).erase b).Nodup := (nodup.erase a).erase b
     have notA : a ∉ (ws.erase a).erase b := fun h => ((nodup.mem_erase_iff).mp (List.mem_of_mem_erase h)).1 rfl
     have notB : b ∉ (ws.erase a).erase b := fun h => (((nodup.erase a).mem_erase_iff).mp h).1 rfl
     have old : ∀ x ∈ (ws.erase a).erase b, x ∈ ws := fun _ h => List.mem_of_mem_erase (List.mem_of_mem_erase h)
     have ya : bin d a b ≠ a := by intro eq; apply fresh; rw [eq]; exact ha
     have yb : bin d a b ≠ b := by intro eq; apply fresh; rw [eq]; exact hb
     have yr : bin d a b ∉ (ws.erase a).erase b := fun h => fresh (old _ h)
     change (bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))).Nodup
     cases ka <;> cases kb <;> simp [kept,ya,yb,yr,notA,notB,rn,ne]

theorem forestSound (good : Good g) (db : Array Entry)
 (checked : ∀ j, j < db.size → verify g db (db[j]?.getD default) = true)
 (j : Nat) (hj : j < db.size) :
 Impossible true g.target (db[j]?.getD default).cap (stateOf g (db[j]?.getD default)).toFinset := by
 suffices ∀ k i, i < db.size → (db[i]?.getD default).cap = k →
  Impossible true g.target (db[i]?.getD default).cap (stateOf g (db[i]?.getD default)).toFinset from this _ j hj rfl
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih =>
  intro i hi hc
  apply nodeSound good (checked i hi)
  intro j hj lt
  exact ih _ (hc ▸ lt) j hj rfl
def pack (xs : List Nat) : Nat := xs.foldr (fun x a => x+18446744073709551616*a) 0
def rootsOf (m : Nat) : List Sig := (List.range 8).filterMap fun i => if m.testBit i then some (inputs.getD i zero) else none
def targetOf (m : Nat) : Sig :=
 let x := fun i => if m.testBit i then inputs.getD i zero else zero
 (x 0 &&& x 3) ||| (x 1 &&& x 4) ||| (x 2 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7)
def domainOf (m z o : Nat) : Sig := (List.range 8).foldl (fun d i =>
 if !m.testBit i || z.testBit i then d &&& ~~~(inputs.getD i zero)
 else if o.testBit i then d &&& inputs.getD i zero else d) one
def w0 : Nat := 0x80004200012222
def w1 : Nat := 0x3a0740e81d8888
def w2 : Nat := 0x7e0001f8002222
def w3 : Nat := 0x3c0780f01e8888
def w4 : Nat := 0x42050108142222
def w5 : Nat := 0x50098148268888
def w6 : Nat := 0x7a0f41e83d8888
def w7 : Nat := 0x42094108258888
def w8 : Nat := 0x7e1041f8418888
def w9 : Nat := 0x48094100248888
def w10 : Nat := 0x40090100248888
def w11 : Nat := 0x4c0780f0268888
def w12 : Nat := 0x1401402222
def w13 : Nat := 0x720141c8052222
def w14 : Nat := 0x480780f0248888
def w15 : Nat := 0x80108200428888
def w16 : Nat := 0x4a098108258888
def w17 : Nat := 0x50094108258888
def w18 : Nat := 0x6c0081b0022222
def w19 : Nat := 0x3a0780e81d4206
def w20 : Nat := 0x42094108252222
def w21 : Nat := 0x7c0f81f03e8888
def w22 : Nat := 0x4c0740e8268888
def w23 : Nat := 0x48098100248888
def w24 : Nat := 0x50090100248888
def w25 : Nat := 0x2a0540a8158888
def w26 : Nat := 0x4a0740e8258888
def w27 : Nat := 0x4004c100132222
def w28 : Nat := 0x6c0d81b0368888
def w29 : Nat := 0x820f81f0418888
def w30 : Nat := 0x52014148052222
def w31 : Nat := 0x320900c8242222
def w32 : Nat := 0x3204c0c8132222
def w33 : Nat := 0x7457001450007227
def w34 : Nat := 0x1080100008017227
def w35 : Nat := 0x7e0fc000007227
def w36 : Nat := 0x7c0101f0042222
def w37 : Nat := 0x7a00c1e8032222
def w38 : Nat := 0x40090100242222
def w39 : Nat := 0x881041f8418888
def w40 : Nat := 0x860f81f0438888
def w41 : Nat := 0x8810c228438888
def w42 : Nat := 0x4a0780f0258888
def w43 : Nat := 0x4206c1081b2222
def w44 : Nat := 0x28054040148888
def w45 : Nat := 0x2e0540c0158888
def w46 : Nat := 0x2e050040148888
def w47 : Nat := 0x4809c150248888
def w48 : Nat := 0x6e0dc1b8372222
def w49 : Nat := 0x3032064098137227
def w50 : Nat := 0x320680c81a2222
def w51 : Nat := 0x6e0dc1b8378888
def v0 : Nat := (pack [0x104208412801aaaa,0x420841280])
def v1 : Nat := (pack [0x503c07812825c88c,0x1282])
def v2 : Nat := (pack [0x403a07412024c88c,0x1202])
def v3 : Nat := (pack [0x4008012000aaaa,0x400801200])
def v4 : Nat := (pack [0x804a02004025a8a8,0x400])
def v5 : Nat := (pack [0x207c0f821042c88c,0x2104])
def v6 : Nat := (pack [0x107a0f420841c88c,0x2084])
def v7 : Nat := (pack [0xd03a074108258cc8,0x1281])
def v8 : Nat := (pack [0xe03c078100248cc8,0x1201])
def v9 : Nat := (pack [0x4808010024a8a8,0x1002])
def v10 : Nat := (pack [0x40080100a014c88c,0xa01])
def v11 : Nat := (pack [0x10100200a001aaaa,0x100200a00])
def v12 : Nat := (pack [0x602c0580f016a8a8,0xb01])
def v13 : Nat := (pack [0x802802004014a8a8,0x400])
def book137 : Array Nat := #[]
def g137 : Spec := ⟨rootsOf 137,targetOf 137,[0,1,8,128],[],[[],[115],[48],[48,112],[112,48],[112]],book137,1⟩
def n137_0 : Entry := (3,[],7,0xe,[0x0,0x0,0x0])
def c137_0 : List Entry := [n137_0]
def entries137 : List Entry := c137_0
def db137 : Array Entry := entries137.toArray
def book146 : Array Nat := #[]
def g146 : Spec := ⟨rootsOf 146,targetOf 146,[0,2,16,128],[],[[],[116],[65],[65,113],[113,65],[113]],book146,1⟩
def n146_0 : Entry := (3,[],7,0xe,[0x0,0x0,0x0])
def c146_0 : List Entry := [n146_0]
def entries146 : List Entry := c146_0
def db146 : Array Entry := entries146.toArray
def book164 : Array Nat := #[]
def g164 : Spec := ⟨rootsOf 164,targetOf 164,[0,4,32,128],[],[[],[117],[82],[82,114],[114,82],[114]],book164,1⟩
def n164_0 : Entry := (3,[],7,0xe,[0x0,0x0,0x0])
def c164_0 : List Entry := [n164_0]
def entries164 : List Entry := c164_0
def db164 : Array Entry := entries164.toArray
def book139 : Array Nat := #[]
def g139 : Spec := ⟨rootsOf 139,targetOf 139,[0,1,2,3,8,10,128],[(domainOf 139 118 0,4)],[[]],book139,1⟩
def entries139 : List Entry := []
def db139 : Array Entry := entries139.toArray
def book141 : Array Nat := #[]
def g141 : Spec := ⟨rootsOf 141,targetOf 141,[0,1,4,5,8,12,128],[(domainOf 141 118 0,4)],[[]],book141,1⟩
def entries141 : List Entry := []
def db141 : Array Entry := entries141.toArray
def book147 : Array Nat := #[]
def g147 : Spec := ⟨rootsOf 147,targetOf 147,[0,1,2,3,16,17,128],[(domainOf 147 109 0,4)],[[]],book147,1⟩
def entries147 : List Entry := []
def db147 : Array Entry := entries147.toArray
def book150 : Array Nat := #[]
def g150 : Spec := ⟨rootsOf 150,targetOf 150,[0,2,4,6,16,20,128],[(domainOf 150 109 0,4)],[[]],book150,1⟩
def entries150 : List Entry := []
def db150 : Array Entry := entries150.toArray
def book153 : Array Nat := #[]
def g153 : Spec := ⟨rootsOf 153,targetOf 153,[0,1,8,16,17,24,128],[(domainOf 153 118 0,4)],[[]],book153,1⟩
def entries153 : List Entry := []
def db153 : Array Entry := entries153.toArray
def book154 : Array Nat := #[]
def g154 : Spec := ⟨rootsOf 154,targetOf 154,[0,2,8,10,16,24,128],[(domainOf 154 109 0,4)],[[]],book154,1⟩
def entries154 : List Entry := []
def db154 : Array Entry := entries154.toArray
def book165 : Array Nat := #[]
def g165 : Spec := ⟨rootsOf 165,targetOf 165,[0,1,4,5,32,33,128],[(domainOf 165 91 0,4)],[[]],book165,1⟩
def entries165 : List Entry := []
def db165 : Array Entry := entries165.toArray
def book166 : Array Nat := #[]
def g166 : Spec := ⟨rootsOf 166,targetOf 166,[0,2,4,6,32,34,128],[(domainOf 166 91 0,4)],[[]],book166,1⟩
def entries166 : List Entry := []
def db166 : Array Entry := entries166.toArray
def book169 : Array Nat := #[]
def g169 : Spec := ⟨rootsOf 169,targetOf 169,[0,1,8,32,33,40,128],[(domainOf 169 118 0,4)],[[]],book169,1⟩
def entries169 : List Entry := []
def db169 : Array Entry := entries169.toArray
def book172 : Array Nat := #[]
def g172 : Spec := ⟨rootsOf 172,targetOf 172,[0,4,8,12,32,40,128],[(domainOf 172 91 0,4)],[[]],book172,1⟩
def entries172 : List Entry := []
def db172 : Array Entry := entries172.toArray
def book178 : Array Nat := #[]
def g178 : Spec := ⟨rootsOf 178,targetOf 178,[0,2,16,32,34,48,128],[(domainOf 178 109 0,4)],[[]],book178,1⟩
def entries178 : List Entry := []
def db178 : Array Entry := entries178.toArray
def book180 : Array Nat := #[]
def g180 : Spec := ⟨rootsOf 180,targetOf 180,[0,4,16,20,32,48,128],[(domainOf 180 91 0,4)],[[]],book180,1⟩
def entries180 : List Entry := []
def db180 : Array Entry := entries180.toArray
def book155 : Array Nat := #[1,2,3,4,5,6,65,68,16384,16386,16392,16400,16402,16408,16409,16416,16424,16425,16432,16433,16434,16440,16441,16443,16445,16448,16456,16457,16464,16472,16480,16482,16484,16486,16488,16496,16497,16504,16506,16508,16510]
def g155 : Spec := ⟨rootsOf 155,targetOf 155,[0,1,2,3,8,10,16,17,24,128],[(domainOf 155 108 0,5),(domainOf 155 102 0,5),(domainOf 155 101 0,5),(domainOf 155 116 0,5),(domainOf 155 118 0,4),(domainOf 155 109 0,4)],[[],[65],[16,67],[16,48,64],[48],[48,65],[64,16,49],[64,49]],book155,6⟩
def n155_0 : Entry := (4,[1056,133,1094],155,0x3a8,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n155_1 : Entry := (5,[1056,133],95,0x3a8,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10010,0x20010,0x80110,0xc90110,0x0])
def n155_2 : Entry := (4,[1056,1157,2118],155,0x228,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n155_3 : Entry := (5,[1056,1157],95,0x328,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2c01001,0x3031001,0x0])
def n155_4 : Entry := (5,[1056,2181],95,0x2a8,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n155_5 : Entry := (5,[1056,3205],95,0x328,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n155_6 : Entry := (5,[1056,1152],126,0x2a8,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x60001,0x0,0x0,0x10001])
def n155_7 : Entry := (6,[1056],63,0x3a8,[0x420414206,0x1864004,0x450440,0x840440,0x1c14004,0x0,0x920440,0x540440,0x0,0x0,0x416000,0x816000,w12,0x1031032222,0x3d034a2222])
def n155_8 : Entry := (5,[1152,2053],126,0x298,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x50001,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n155_9 : Entry := (5,[1152,2085],95,0x22a,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n155_10 : Entry := (5,[1152,2117],91,0x2cc,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n155_11 : Entry := (5,[1152,2117],123,0x2cc,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n155_12 : Entry := (6,[1152],63,0x3a8,[0x920440,0x850440,0x0,0x930440,0x0,0x0,0x6420824206,0x0,0x1452020,0x0,0x6426000,0x6813412222,w33,0x6c33832222,0x826000])
def n155_13 : Entry := (4,[3200,1061,2150],151,0x212,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n155_14 : Entry := (5,[3200,1061],95,0x2b8,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x8831001,0x0])
def n155_15 : Entry := (6,[3200],63,0x3a8,[0x0,0x1864004,0x0,0x0,0x0,0x0,0x826420642,0x0,0x1452020,0x0,0x6420060,0x4018c12222,w12,0x4439032222,0x820600])
def n155_16 : Entry := (7,[],31,0x3a8,[0x425418888,0x21408888,0x15c08888,0xc25828888,0xc11018888,0xc06008888,0x9427828888,0x9817c18888,0x9c08008888,0xa038438888])
def c155_0 : List Entry := [n155_0,n155_1,n155_2,n155_3,n155_4,n155_5,n155_6,n155_7]
def c155_1 : List Entry := [n155_8,n155_9,n155_10,n155_11,n155_12,n155_13,n155_14,n155_15]
def c155_2 : List Entry := [n155_16]
def entries155 : List Entry := c155_0 ++ c155_1 ++ c155_2
def db155 : Array Entry := entries155.toArray
def book171 : Array Nat := #[]
def g171 : Spec := ⟨rootsOf 171,targetOf 171,[0,1,2,3,8,10,32,33,34,35,40,42,128],[(domainOf 171 116 0,5)],[[]],book171,1⟩
def entries171 : List Entry := []
def db171 : Array Entry := entries171.toArray
def book173 : Array Nat := #[1,2,3,4,5,6,65,68,16384,16386,16392,16400,16402,16408,16409,16416,16424,16425,16432,16433,16434,16440,16441,16443,16445,16448,16456,16457,16464,16472,16480,16482,16484,16486,16488,16496,16497,16504,16506,16508,16510]
def g173 : Spec := ⟨rootsOf 173,targetOf 173,[0,1,4,5,8,12,32,33,40,128],[(domainOf 173 90 0,5),(domainOf 173 86 0,5),(domainOf 173 83 0,5),(domainOf 173 114 0,5),(domainOf 173 118 0,4),(domainOf 173 91 0,4)],[[],[82],[32,83],[32,48,80],[48],[48,82],[80,32,50],[80,50]],book173,6⟩
def n173_0 : Entry := (4,[1056,133,1094],155,0x3a8,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n173_1 : Entry := (5,[1056,133],95,0x3a8,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10010,0x20010,0x80110,0xc90110,0x0])
def n173_2 : Entry := (4,[1056,1157,2118],155,0x228,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n173_3 : Entry := (5,[1056,1157],95,0x328,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2c01001,0x3031001,0x0])
def n173_4 : Entry := (5,[1056,2181],95,0x2a8,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n173_5 : Entry := (5,[1056,3205],95,0x328,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n173_6 : Entry := (5,[1056,1152],126,0x2a8,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x60001,0x0,0x0,0x10001])
def n173_7 : Entry := (6,[1056],63,0x3a8,[0x420414206,0x1864004,0x450440,0x840440,0x1c14004,0x0,0x920440,0x540440,0x0,0x0,0x416000,0x816000,w12,0x1031032222,0x3d034a2222])
def n173_8 : Entry := (5,[1152,2053],126,0x298,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x50001,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n173_9 : Entry := (5,[1152,2085],95,0x22a,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n173_10 : Entry := (5,[1152,2117],91,0x2cc,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n173_11 : Entry := (5,[1152,2117],123,0x2cc,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n173_12 : Entry := (6,[1152],63,0x3a8,[0x920440,0x850440,0x0,0x930440,0x0,0x0,0x6420824206,0x0,0x1452020,0x0,0x6426000,0x6813412222,w33,0x6c33832222,0x826000])
def n173_13 : Entry := (4,[3200,1061,2150],151,0x212,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n173_14 : Entry := (5,[3200,1061],95,0x2b8,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x8831001,0x0])
def n173_15 : Entry := (6,[3200],63,0x3a8,[0x0,0x1864004,0x0,0x0,0x0,0x0,0x826420642,0x0,0x1452020,0x0,0x6420060,0x4018c12222,w12,0x4439032222,0x820600])
def n173_16 : Entry := (7,[],31,0x3a8,[0x425418888,0x21408888,0x15c08888,0xc25828888,0xc11018888,0xc06008888,0x9427828888,0x9817c18888,0x9c08008888,0xa038438888])
def c173_0 : List Entry := [n173_0,n173_1,n173_2,n173_3,n173_4,n173_5,n173_6,n173_7]
def c173_1 : List Entry := [n173_8,n173_9,n173_10,n173_11,n173_12,n173_13,n173_14,n173_15]
def c173_2 : List Entry := [n173_16]
def entries173 : List Entry := c173_0 ++ c173_1 ++ c173_2
def db173 : Array Entry := entries173.toArray
def book179 : Array Nat := #[]
def g179 : Spec := ⟨rootsOf 179,targetOf 179,[0,1,2,3,16,17,32,33,34,35,48,49,128],[(domainOf 179 108 0,5)],[[]],book179,1⟩
def entries179 : List Entry := []
def db179 : Array Entry := entries179.toArray
def book181 : Array Nat := #[]
def g181 : Spec := ⟨rootsOf 181,targetOf 181,[0,1,4,5,16,17,20,21,32,33,48,49,128],[(domainOf 181 90 0,5)],[[]],book181,1⟩
def entries181 : List Entry := []
def db181 : Array Entry := entries181.toArray
def book182 : Array Nat := #[1,2,3,4,5,6,65,68,16384,16386,16392,16400,16402,16408,16409,16416,16424,16425,16432,16433,16434,16440,16441,16443,16445,16448,16456,16457,16464,16472,16480,16482,16484,16486,16488,16496,16497,16504,16506,16508,16510]
def g182 : Spec := ⟨rootsOf 182,targetOf 182,[0,2,4,6,16,20,32,34,48,128],[(domainOf 182 89 0,5),(domainOf 182 77 0,5),(domainOf 182 75 0,5),(domainOf 182 105 0,5),(domainOf 182 109 0,4),(domainOf 182 91 0,4)],[[],[82],[33,84],[33,65,81],[65],[65,82],[81,33,66],[81,66]],book182,6⟩
def n182_0 : Entry := (4,[1056,133,1094],155,0x3a8,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n182_1 : Entry := (5,[1056,133],95,0x3a8,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10010,0x20010,0x80110,0xc90110,0x0])
def n182_2 : Entry := (4,[1056,1157,2118],155,0x228,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n182_3 : Entry := (5,[1056,1157],95,0x328,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2c01001,0x3031001,0x0])
def n182_4 : Entry := (5,[1056,2181],95,0x2a8,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n182_5 : Entry := (5,[1056,3205],95,0x328,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n182_6 : Entry := (5,[1056,1152],126,0x2a8,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x60001,0x0,0x0,0x10001])
def n182_7 : Entry := (6,[1056],63,0x3a8,[0x420414206,0x1864004,0x450440,0x840440,0x1c14004,0x0,0x920440,0x540440,0x0,0x0,0x416000,0x816000,w12,0x1031032222,0x3d034a2222])
def n182_8 : Entry := (5,[1152,2053],126,0x298,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x50001,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n182_9 : Entry := (5,[1152,2085],95,0x22a,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n182_10 : Entry := (5,[1152,2117],91,0x2cc,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n182_11 : Entry := (5,[1152,2117],123,0x2cc,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n182_12 : Entry := (6,[1152],63,0x3a8,[0x920440,0x850440,0x0,0x930440,0x0,0x0,0x6420824206,0x0,0x1452020,0x0,0x6426000,0x6813412222,w33,0x6c33832222,0x826000])
def n182_13 : Entry := (4,[3200,1061,2150],151,0x212,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n182_14 : Entry := (5,[3200,1061],95,0x2b8,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x8831001,0x0])
def n182_15 : Entry := (6,[3200],63,0x3a8,[0x0,0x1864004,0x0,0x0,0x0,0x0,0x826420642,0x0,0x1452020,0x0,0x6420060,0x4018c12222,w12,0x4439032222,0x820600])
def n182_16 : Entry := (7,[],31,0x3a8,[0x425418888,0x21408888,0x15c08888,0xc25828888,0xc11018888,0xc06008888,0x9427828888,0x9817c18888,0x9c08008888,0xa038438888])
def c182_0 : List Entry := [n182_0,n182_1,n182_2,n182_3,n182_4,n182_5,n182_6,n182_7]
def c182_1 : List Entry := [n182_8,n182_9,n182_10,n182_11,n182_12,n182_13,n182_14,n182_15]
def c182_2 : List Entry := [n182_16]
def entries182 : List Entry := c182_0 ++ c182_1 ++ c182_2
def db182 : Array Entry := entries182.toArray
def book185 : Array Nat := #[]
def g185 : Spec := ⟨rootsOf 185,targetOf 185,[0,1,8,16,17,24,32,33,40,48,49,56,128],[(domainOf 185 102 0,5)],[[]],book185,1⟩
def entries185 : List Entry := []
def db185 : Array Entry := entries185.toArray
def book186 : Array Nat := #[]
def g186 : Spec := ⟨rootsOf 186,targetOf 186,[0,2,8,10,16,24,32,34,40,42,48,56,128],[(domainOf 186 101 0,5)],[[]],book186,1⟩
def entries186 : List Entry := []
def db186 : Array Entry := entries186.toArray
def book188 : Array Nat := #[]
def g188 : Spec := ⟨rootsOf 188,targetOf 188,[0,4,8,12,16,20,24,28,32,40,48,56,128],[(domainOf 188 83 0,5)],[[]],book188,1⟩
def entries188 : List Entry := []
def db188 : Array Entry := entries188.toArray
def book159 : Array Nat := #[]
def g159 : Spec := ⟨rootsOf 159,targetOf 159,[0,1,2,3,4,5,6,7,8,10,12,14,16,17,20,21,24,28,128],[(domainOf 159 100 0,8)],[[]],book159,1⟩
def entries159 : List Entry := []
def db159 : Array Entry := entries159.toArray
def book175 : Array Nat := #[]
def g175 : Spec := ⟨rootsOf 175,targetOf 175,[0,1,2,3,4,5,6,7,8,10,12,14,32,33,34,35,40,42,128],[(domainOf 175 82 0,8)],[[]],book175,1⟩
def entries175 : List Entry := []
def db175 : Array Entry := entries175.toArray
def book183 : Array Nat := #[]
def g183 : Spec := ⟨rootsOf 183,targetOf 183,[0,1,2,3,4,5,6,7,16,17,20,21,32,33,34,35,48,49,128],[(domainOf 183 73 0,8)],[[]],book183,1⟩
def entries183 : List Entry := []
def db183 : Array Entry := entries183.toArray
def book187 : Array Nat := #[]
def g187 : Spec := ⟨rootsOf 187,targetOf 187,[0,1,2,3,8,10,16,17,24,32,33,34,35,40,42,48,49,56,128],[(domainOf 187 100 0,8)],[[]],book187,1⟩
def entries187 : List Entry := []
def db187 : Array Entry := entries187.toArray
def book189 : Array Nat := #[]
def g189 : Spec := ⟨rootsOf 189,targetOf 189,[0,1,4,5,8,12,16,17,20,21,24,28,32,33,40,48,49,56,128],[(domainOf 189 82 0,8)],[[]],book189,1⟩
def entries189 : List Entry := []
def db189 : Array Entry := entries189.toArray
def book190 : Array Nat := #[]
def g190 : Spec := ⟨rootsOf 190,targetOf 190,[0,2,4,6,8,10,12,14,16,20,24,28,32,34,40,42,48,56,128],[(domainOf 190 73 0,8)],[[]],book190,1⟩
def entries190 : List Entry := []
def db190 : Array Entry := entries190.toArray
def book191 : Array Nat := #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,65,66,67,68,70,71,72,129,130,131,132,133,134,136,137,139,141,193,194,195,196,198,199,200,257,258,259,260,261,262,265,267,273,321,322,323,324,326,327,328,385,386,388,389,392,393,449,450,451,454,455,513,515,517,518,577,578,582,583,584,641,642,645,649,705,706,708,710,769,770,772,773,777,833,834,835,836,839,840,898,900,901,904,905,961,962,966,1218,1474,1607,1669,1673,1730,1797,1858,16384,16386,16432,16480,16482,16488,16496,16528,16536,16544,16576,16624,16672,16674,16680,16688,16720,16728,16736,16768,16770,16816,16824,16832,16864,16912,16913,16960,17008,17016,17024,17056,17104,17152,17200,17208,17216,17248,17296,17344,17352,17360,17392,17440,17448,17456,17488,17496,17504,17536,17538,17584,17592,17600,17632,17680,17681,17728,17736,17744,17776,17784,17792,17824,17872,17880,17888,17920,17921,17968,18016,18024,18032,18064,18112,18160,18168,18176,18208,18256,18264,18272,18304,18305,18312,18320,18352,18353,18400,18408,18416,18448,18496,18512,18544,18560,18592,18593,18608,18640,18641,18642,18688,18689,18696,18704,18736,18737,18784,18832,18840,18880,18928,18976,19024,19032,19072,19120,19168,19176,19216,19224,19264,19312,19313,19360,19408,19456,19464,19504,19552,19560,19600,19648,19656,19696,19697,19744,19745,19752,19792,19793,19840,19841,19848,19888,19889,19936,19937,19944,19984,20032,20033,20080,20128,20136,20176,20224,20272,20320,20368,20376,20416,20464,20512,20560,20568,20608,20656,20704,20712,20752,20760,20800,20848,20896,20897,20944,20945,20992,20993,21000,21040,21041,21088,21136,21184,21192,21232,21280,21281,21328,21329,21376,21377,21384,21424,21425,21472,21473,21520,21521,21528,21568,21569,21616,21617,21664,21665,21672,21712,21720,21760,21808,21809,21856,21904,21912,21952,22000,22008,22048,22056,22096,22104,22144,22145,22152,22192,22240,22248,22288,22289,22296,22336,22344,22384,22392,22432,22480,22481,22528,22536,22576,22624,22672,22680,22720,22768,22816,22864,22912,22960,22968,23008,23056,23104,23105,23152,23160,23200,23201,23248,23296,23344,23352,23392,23400,23440,23448,23488,23496,23504,23536,23544,23584,23592,23632,23640,23680,23728,23729,23736,23776,23777,23824,23872,23873,23920,23921,23928,23968,23969,24016,24064,24065,24112,24113,24160,24168,24208,24209,24216,24256,24257,24264,24304,24312,24352,24400,24448,24496,24504,24544,24554,24558,24592,24593,24594,24598,24602,24606,24640,24688,24689,24690,24694,24736,24738,24740,24742,24784,24792,24832,24880,24888,24928,24976,25024,25032,25072,25080,25120,25121,25168,25216,25264,25312,25320,25360,25408,25416,25456,25504,25552,25553,25600,25608,25648,25649,25696,25704,25744,25792,25800,25840,25888,25936,25937,25984,25992,26032,26080,26081,26128,26176,26184,26224,26272,26280,26320,26321,26328,26368,26369,26370,26376,26378,26416,26424,26464,26472,26512,26520,26560,26608,26656,26657,26664,26704,26752,26753,26800,26848,26849,26896,26904,26912,26944,26945,26992,26994,26996,26998,27040,27088,27090,27092,27094,27096,27136,27184,27194,27198,27232,27233,27242,27246,27280,27282,27288,27290,27294,27328,27329,27330,27334,27338,27342,27376,27378,27380,27382,27424,27472,27480,27520,27528,27568,27616,27624,27664,27712,27713,27760,27768,27808,27856,27904,27952,27954,27958,27960,27970,28000,28002,28048,28050,28054,28096,28098,28102,28144,28145,28146,28150,28192,28193,28194,28198,28240,28288,28336,28338,28340,28342,28384,28432,28440,28480,28482,28484,28486,28528,28576,28584,28586,28590,28624,28625,28626,28630,28632,28634,28638,28672,28674,28680,28720,28721,28722,28726,28728,28768,28770,28772,28774,28776,28816,28864,28912,28920,28960,28968,29008,29056,29104,29152,29162,29166,29200,29210,29214,29248,29256,29266,29296,29306,29310,29344,29354,29358,29392,29402,29406,29440,29448,29488,29536,29584,29632,29680,29728,29776,29784,29824,29834,29838,29872,29880,29882,29886,29920,29930,29934,29942,29958,29968,30016,30064,30072,30112,30122,30126,30160,30170,30174,30208,30256,30266,30270,30278,30294,30304,30314,30318,30326,30342,30352,30353,30362,30366,30374,30390,30400,30448,30456,30496,30504,30544,30552,30592,30640,30688,30736,30744,30784,30832,30840,30850,30880,30888,30928,30976,30984,31024,31034,31038,31072,31080,31120,31130,31134,31168,31176,31216,31224,31264,31312,31360,31408,31418,31422,31456,31504,31514,31552,31562,31566,31600,31608,31610,31614,31648,31658,31696,31704,31706,31710,31744,31745,31754,31758,31766,31782,31792,31794,31796,31798,31802,31804,31806,31812,31814,31820,31822,31830,31840,31841,31888,31936,31984,32032,32080,32082,32084,32086,32128,32176,32178,32180,32182,32224,32272,32274,32276,32278,32320,32322,32324,32326,32368,32416,32464,32466,32468,32470,32512,32514,32516,32518,32560,32608,32616,32656,32658,32660,32662,32664,32704,32706,32708,32710,32712,32752,32800,32808,32848,32849,32856,32896,32944,32992,33000,33040,33088,33136,33184,33232,33280,33328,33329,33376,33377,33424,33472,33474,33520,33521,33522,33568,33569,33616,33664,33712,33760,33808,33856,33857,33858,33904,33905,33952,34000,34048,34096,34144,34192,34193,34240,34241,34242,34246,34288,34336,34338,34340,34342,34384,34386,34388,34390,34432,34434,34436,34438,34480,34528,34576,34577,34624,34672,34673,34720,34722,34768,34769,34816,34826,34830,34864,34865,34866,34870,34874,34878,34912,34914,34960,34961,34962,34966,35008,35010,35012,35014,35056,35104,35120,35152,35200,35248,35249,35296,35297,35344,35345,35392,35440,35488,35490,35492,35494,35536,35538,35540,35542,35584,35592,35632,35634,35636,35638,35680,35728,35729,35776,35824,35872,35874,35876,35878,35920,35968,35969,36016,36064,36066,36068,36070,36112,36160,36168,36208,36210,36212,36214,36216,36256,36304,36305,36352,36354,36356,36358,36400,36448,36496,36498,36500,36502,36544,36592,36640,36688,36690,36692,36694,36736,36738,36740,36742,36784,36786,36788,36790,36792,36832,36834,36836,36838,36880,36928,36930,36932,36934,36976,36984,37024,37040,37064,37072,37073,37088,37112,37120,37122,37124,37126,37128,37136,37152,37160,37168,37176,37184,37192,37200,37208,37216,37218,37264,37312,37360,37408,37409,37456,37457,37504,37505,37552,37553,37600,37601,37648,37696,37697,37744,37745,37792,37802,37840,37841,37888,37936,37984,38032,38080,38088,38128,38129,38144,38176,38184,38224,38225,38226,38230,38234,38238,38272,38274,38276,38278,38320,38368,38369,38416,38464,38465,38466,38512,38513,38560,38608,38656,38657,38704,38705,38706,38710,38752,38760,38800,38802,38804,38806,38848,38896,38944,38945,38992,38993,39040,39042,39044,39046,39088,39090,39092,39094,39136,39144,39152,39160,39168,39176]
def g191 : Spec := ⟨rootsOf 191,targetOf 191,[0,1,2,3,4,5,6,7,8,10,12,14,16,17,20,21,24,28,32,33,34,35,40,42,48,49,56,128],[(domainOf 191 80 0,9),(domainOf 191 72 0,9),(domainOf 191 68 0,9),(domainOf 191 66 0,9),(domainOf 191 65 0,9),(domainOf 191 96 0,9),(domainOf 191 100 0,8),(domainOf 191 82 0,8),(domainOf 191 73 0,8),(domainOf 191 70 0,6),(domainOf 191 67 0,6),(domainOf 191 69 0,6),(domainOf 191 74 0,6),(domainOf 191 76 0,6),(domainOf 191 84 0,6),(domainOf 191 102 0,5),(domainOf 191 75 0,5),(domainOf 191 83 0,5),(domainOf 191 101 0,5)],[[],[82],[33,84],[33,65,81],[65],[65,82],[81,33,66],[81,66],[16,67],[16,82,67],[16,32,67,83],[16,32,48,64,80],[16,48,64],[16,48,82,64],[16,80,32,67,50],[16,80,50,66],[32,16,83,67],[32,16,65,83,49],[32,83],[32,48,80],[32,49,16,80,64],[32,49,64,81],[32,65,83],[32,65,48,80],[48],[48,82],[48,33,84],[48,33,65,81],[48,65],[48,65,82],[48,81,33,66],[48,81,66],[64,16,49],[64,16,82,49],[64,33,16,49,83],[64,33,49,80],[64,49],[64,49,82],[64,81,32,49],[64,81,50,33,32],[80,16,33,50,67],[80,16,66,50],[80,32,50],[80,50],[80,49,33,64],[80,49,66,33,16],[80,65,32,50],[80,65,50]],book191,11⟩
def n191_0 : Entry := (6,[1056,1095,200,1033,1065],3196,0xc004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_1 : Entry := (6,[1056,1095,200,1033,1129],3190,0xc022280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_2 : Entry := (6,[1056,1095,200,1033,1161],3182,0xc008680,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_3 : Entry := (7,[1056,1095,200,1033],1662,0xc022280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x318720110,0x2f0730110,0x200740110,0x328750110,0x300760110,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_4 : Entry := (6,[1056,1095,200,1129,2058],3190,0xc005800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_5 : Entry := (6,[1056,1095,200,1129,1216],3190,0xa208800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420001])
def n191_6 : Entry := (6,[1056,1095,200,1129,1217],3189,0xc300800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x670001,0x0,0x0,0x0])
def n191_7 : Entry := (7,[1056,1095,200,1129],1143,0xc20b800,[0x0,0x0,0x0,0x0,0x338674004,0x0,0x0,0x0,0x3485e4004,0x0,0xc81903e8642460,0x3187e0440,0x2f07f0440,0x0,0x0,0x3e0644004,0x0,0x0,0x0,0x0,0x0])
def n191_8 : Entry := (6,[1056,1095,200,1129,1161],3175,0xc022280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_9 : Entry := (7,[1056,1095,200,1129],1655,0xc022280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x320740110,0x318770110,0x2f0780110,0x328850110,0x300860110,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11000])
def n191_10 : Entry := (7,[1056,1095,200,3273],1599,0xc822080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10])
def n191_11 : Entry := (7,[1056,1095,200,3273],1151,0xc820080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_12 : Entry := (6,[1056,1095,200,1216,2346],2174,0xa004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_13 : Entry := (7,[1056,1095,200,1216],1662,0xe208800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xb0010,0xa0010,0x7d0010,0x800010,0x810010,0x0,0x0,0x0,0x420001,0x0,0x0,0x0,0x8d1000])
def n191_14 : Entry := (8,[1056,1095,200],639,0xe821180,[0x0,0x0,0x0,0x210424004,0x0,0x0,0x0,0x208414004,0x0,0x0,0x0,0x0,0x220364004,0x0,0x0,0x7c0f84703e2460,0x7a0f44783d2460,0x6c0d8480362460,0x0,0x0,0x0,(pack [0x40f20f8048042672,0xf81f00]),(pack [0x30f40f4058032672,0xf41e80]),(pack [0x20f60d8050022672,0xd81b00]),(pack [0x110e100410012772,0x801000080]),(pack [0x1100fc418002772,0x7e0fc0000]),(pack [0x51120e4420052772,0x720e40280]),0x4508b0600])
def n191_15 : Entry := (7,[1056,1095,200,3337],1151,0x8220280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_16 : Entry := (6,[1056,1095,200,1129,1216],3382,0xb004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_17 : Entry := (7,[1056,1095,200,1129],1399,0xe004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x930010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_18 : Entry := (6,[1056,1095,200,1224,2346],2111,0xa0200,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_19 : Entry := (7,[1056,1095,200,1224],1599,0x4820082,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x971000])
def n191_20 : Entry := (7,[1056,1095,200,1216],1854,0xb020080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x930010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_21 : Entry := (8,[1056,1095,200],895,0xc820080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x990010,0x9a0010,0x9b0010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x450980110,0xf0090110,0xe80b0110,0xa80a0110,0x128940110,0x120950110,0x140960110,0x0,0x920100])
def n191_22 : Entry := (7,[1056,1095,1224,2057],1662,0x8004980,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x400001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n191_23 : Entry := (7,[1056,1095,1224,2153],1143,0xa820080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_24 : Entry := (6,[1056,1095,1224,2153,2185],3175,0x8004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_25 : Entry := (7,[1056,1095,1224,2153],1655,0x9004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x518651001,0x520601001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10100])
def n191_26 : Entry := (7,[1056,1095,1224,2249],1599,0x8014880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n191_27 : Entry := (8,[1056,1095,1224],639,0xe820080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4e83e6000,0x4f03d6000,0x4f8366000,(pack [w34,0x14a1005000]),(pack [w35,0x14c0fc5080]),(pack [0x50720e4028057227,0x14e0e45100]),0x540926000])
def n191_28 : Entry := (7,[1056,1095,1224,2057],1406,0x8820180,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n191_29 : Entry := (7,[1056,1095,1224,2153],1399,0x9820080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_30 : Entry := (8,[1056,1095,1224],895,0x8820180,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x540981001,0xab1000,0xac1000,0xad1000,0x570251001,0x578241001,0x580281001,0x0,0x8b1000])
def n191_31 : Entry := (6,[1056,1095,2248,1225,2154],2167,0x8004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_32 : Entry := (7,[1056,1095,2248,1225],1151,0xc004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x590011001,0x598001001,0x5a0051001,0x0])
def n191_33 : Entry := (8,[1056,1095,2248],639,0xba20180,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f03e2020,0x1e83d2020,0x1b0362020,0x0,0x0,0x0,w36,w37,w18,w0,w2,w13,0x540b50060])
def n191_34 : Entry := (6,[1056,1095,2248,3337,1130],2167,0xc006800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_35 : Entry := (7,[1056,1095,2248,3337],1151,0xc022280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x90010,0xb0010,0xa0010,0x8b80110,0xb90110,0x28ba0110,0x0])
def n191_36 : Entry := (7,[1056,1095,2248,3272],1599,0xc004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x970010])
def n191_37 : Entry := (7,[1056,1095,2248,1216],1854,0xa021080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_38 : Entry := (8,[1056,1095,2248],895,0x8820180,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xbd0010,0xbe0010,0xbf0010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5e0a80110,0x481e1001,0x581d1001,0x50151001,0x0,0x0,0x0,0x0,0xbb0100])
def n191_39 : Entry := (7,[1056,1095,3272,1033],1662,0xa020080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420001,0x0,0x0,0x0,0x1000])
def n191_40 : Entry := (7,[1056,1095,3272,1216],1662,0xa020080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420001,0x0,0x0,0x0,0x91000])
def n191_41 : Entry := (8,[1056,1095,3272],639,0xc228800,[0x0,0x0,0x0,0x210424004,0x0,0x0,0x0,0x208414004,0x0,0x0,0x0,0x0,0x220364004,0x0,0x0,0x1f0c40440,0x1e8c60440,0x1b0c70440,0x0,0x0,0x0,0x6083e0060,0x6103d0060,0x618360060,w0,w2,w13,0x450bb0600])
def n191_42 : Entry := (7,[1056,1095,3272,1033],1406,0xa020080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x250001,0x0,0x0,0x0,0x1])
def n191_43 : Entry := (8,[1056,1095,3272],895,0xc820080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5e08a1001,0xca0010,0xcb0010,0xcc0010,0x0,0x0,0x0,0x0,0xb50010])
def n191_44 : Entry := (6,[1056,1095,1216,265,2153],3190,0x90040c0,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_45 : Entry := (7,[1056,1095,1216,265],1662,0xa120180,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x670521001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_46 : Entry := (7,[1056,1095,1216,2153],1910,0xa004080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xce0001,0x0,0x0,0x0,0x0,0x0,0x0,0x250100])
def n191_47 : Entry := (7,[1056,1095,1216,1217],1916,0x8220282,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x540001,0x0,0x0,0x0,0x90001,0x0,0x0,0x410001,0x0,0x0,0xb0001,0x0])
def n191_48 : Entry := (8,[1056,1095,1216],894,0xa820080,[0x0,0x0,0x0,0x208414004,0x0,0x0,0x0,0x220364004,0x0,0x0,0x1e8d50440,0x1b0d70440,0x108212020,0x0,0x0,0x583d6000,0x50366000,0x108212020,0x1f83f2020,0x1c8392020,0x17a3104c88e4206,0x0,0x0,(pack [0x204a084128254207,0xd]),0x0,0x0,0xf01e6000,(pack [0x4012340048094207,0xc])])
def n191_49 : Entry := (9,[1056,1095],383,0xa820980,[0x3a0740a81d8888,w25,w25,v1,w26,0x4a0540a8258888,w14,v2,0x480540a8248888,w9,w3,w1,(pack [0x802a0540a815c88c,0xa82]),0x500940c0258888,0x500900c0248888,(pack [0xe03c0786c01e8cc8,0xf01]),(pack [0xd03a0746d01d8cc8,0xe81]),(pack [0x502a0546d8158cc8,0xa81]),w7,w10,0x300a00c0288888,0x780481ee000,0x740581de000,0x5405015e000,v0,v3,(pack [0x503006014005aaaa,0x300601400]),(pack [0x81622a44e091aaaa,0x1802dc668c])])
def n191_50 : Entry := (6,[1056,1095,200,1129,1216],3254,0xe200800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_51 : Entry := (7,[1056,1095,200,1129],1271,0xe008808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xde0010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_52 : Entry := (7,[1056,1095,200,1193],1247,0xc208c00,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_53 : Entry := (7,[1056,1095,200,1223],1599,0xc888010,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_54 : Entry := (7,[1056,1095,200,3271],1599,0xe800480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10])
def n191_55 : Entry := (7,[1056,1095,200,1216],1726,0xb800080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xde0010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_56 : Entry := (8,[1056,1095,200],767,0xe800480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xe40010,0xe50010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x718e20110,0x20090110,0x180b0110,0xa0010,0xa0df0110,0x98e00110,0xb8e10110,0x0,0x40280a8361111])
def n191_57 : Entry := (7,[1056,1095,1224,2281],1151,0x8208810,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_58 : Entry := (7,[1056,1095,1224,2057],1278,0x8208810,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n191_59 : Entry := (7,[1056,1095,1224,2153],1271,0xa800081,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_60 : Entry := (7,[1056,1095,1224,2217],1247,0xa800081,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_61 : Entry := (8,[1056,1095,1224],767,0x8248810,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xe81000,0xe91000,0x0,0x750141001,0x758131001,0x760171001,0x0,0xe71000])
def n191_62 : Entry := (7,[1056,1095,2248,1223],1599,0x8210280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1000])
def n191_63 : Entry := (7,[1056,1095,2248,3271],1599,0x8020380,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_64 : Entry := (7,[1056,1095,2248,1216],1726,0x8209800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_65 : Entry := (8,[1056,1095,2248],767,0x8208900,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf10010,0xf20010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x780ef0110,0x48041001,0x58031001,0x0,0x0,0x0,0x0,0x0,0x40280a8361111])
def n191_66 : Entry := (6,[1056,1095,3272,1257,2154],2167,0x8200280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_67 : Entry := (7,[1056,1095,3272,1257],1151,0x8260280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x7a0011001,0x7a8001001,0x0,0x0])
def n191_68 : Entry := (7,[1056,1095,3272,1033],1278,0xa800080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x140001,0x0,0x0,0x0,0x1])
def n191_69 : Entry := (8,[1056,1095,3272],767,0xa860080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf70010,0xf80010,0x0,0x0,0x0,0x0,0x0,0xf60010])
def n191_70 : Entry := (7,[1056,1095,1223,2153],1399,0xb004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_71 : Entry := (8,[1056,1095,1223],895,0x8228800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x778e21001,0x0,0x0,0x568151001,0x7d8251001,0x7e8241001,0x0,0x0,0x1160081b0151111])
def n191_72 : Entry := (7,[1056,1095,3271,1033],1406,0xa800080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x250001,0x0,0x0,0x0,0x20001])
def n191_73 : Entry := (8,[1056,1095,3271],895,0xc820080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x780e31001,0x1000010,0x1020010,0xa8cc0110,0x0,0x0,0x0,0x0,0x6c0545a8021111])
def n191_74 : Entry := (8,[1056,1095,1216],1022,0xa8200a0,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x50361001,0x0,0x0,0x0,0xa1000,0xb1000,0x0,0x0,0x0,0x0,0x788e41001,0x0,0x0,0x0,0x250001,0x0,0x0,0x0,0x1d0001,0x48090101])
def n191_75 : Entry := (8,[1056,1095,1218],1019,0xa820080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x91000,0xb1000,0x0,0x0,0x0,0x0,0x21000,0x0,0x0,0x0,0x0,0x280001,0x0,0x500a0101,0xa0001])
def n191_76 : Entry := (9,[1056,1095],511,0xaa68800,[w19,0x0,0x0,0x128254004,0xe8210440,0x0,0xf0200440,0x120244004,0x0,0x0,0x0,0x0,0x140154004,0x0,0x0,0xf1050440,0xe9070440,0xa9080440,0x0,0x0,0x0,0xe81d6000,0xf01d6000,(pack [0xa02a0540a8157207,0x280a80]),w20,w38,0x300a00c0282222,0x1440c7f00a2222,0x240f0097000,0x2c0e80b7000,0x50156000,w4,w27,0x3005c0c0172222,0x1e63e4768e62222,0x540a8027000])
def n191_77 : Entry := (6,[1056,2119,1192,201,1098],2651,0x8420280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_78 : Entry := (6,[1056,2119,1192,201,1130],2647,0x8020280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_79 : Entry := (7,[1056,2119,1192,201],1631,0x8420280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f00f0110,0x1e8120110,0x1b10b0110,0x2110c0110,0x2090d0110,0x0,0x0])
def n191_80 : Entry := (6,[1056,2119,1192,1225,2122],2651,0x8010280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_81 : Entry := (7,[1056,2119,1192,1225],1631,0xc008808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x878361001,0x0,0x0,0x0,0x0])
def n191_82 : Entry := (7,[1056,2119,1192,2249],1631,0x8022280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_83 : Entry := (6,[1056,2119,1192,3273,1034],2654,0xc000288,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420001,0x0,0x0,0x0])
def n191_84 : Entry := (7,[1056,2119,1192,3273],1631,0xc020208,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1b1120110,0x1b1130110,0x0,0x0,0x0,0x0,0x0])
def n191_85 : Entry := (6,[1056,2119,1192,1216,2154],3670,0x800804c,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420100])
def n191_86 : Entry := (6,[1056,2119,1192,1216,1217],3676,0x802028a,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x6b0001,0x0,0x0,0x0,0x0,0x0,0x670001,0x0,0x0,0x0])
def n191_87 : Entry := (7,[1056,2119,1192,1216],1630,0xc028808,[0x0,0x0,0x0,0x338674004,0x0,0x0,0x319160440,0x0,0x200402020,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,(pack [0x5084100210424207,0x11]),0x0,0x1f03e6000,0x0])
def n191_88 : Entry := (8,[1056,2119,1192],607,0x8022288,[0x7a0f41b03d8888,w28,w28,v5,0x840f41e8428888,0x840d81b0428888,w29,v6,0x820d81b0418888,0x821081f8418888,(pack [0xe07c0f88b83e8cc8,0x1f03]),(pack [0xd07a0f48c03d8cc8,0x1e83]),w28,w15,w8,0x7c0d81b0368888,0x7a0d81b0368888,w28,w15,w8,0x2224508810e8888])
def n191_89 : Entry := (8,[1056,2119,1224],639,0xea28a00,[0x0,0x1b03e2020,0x1b03d2020,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1b0362020,0x0,0x0,0x0,0x7c0081b0022222,0x7a0081b0022222,w18,w0,w2,w13,0x500a6000])
def n191_90 : Entry := (7,[1056,2119,3272,1033],1662,0xa208200,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420001,0x0,0x0,0x0,0x21000])
def n191_91 : Entry := (7,[1056,2119,3272,1216],1662,0xc20a000,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420001,0x0,0x0,0x0,0x91000])
def n191_92 : Entry := (8,[1056,2119,3272],639,0xa822080,[0x0,0x0,0x0,0x210424004,0x0,0x0,0x0,0x208414004,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f11d0440,0x1e91e0440,0x1b0362020,0x0,0x0,0x0,(pack [0x200446c1f0022762,0xd81b00]),(pack [0x20044701e8022762,0xd81b00]),w18,w0,w2,w13,0x500a0600])
def n191_93 : Entry := (7,[1056,2119,1216,2313],1662,0xa800480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x520001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_94 : Entry := (7,[1056,2119,1216,2153],1910,0x820a044,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1150010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x250100])
def n191_95 : Entry := (7,[1056,2119,1216,1217],1916,0xc220202,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1160010,0x0,0x0,0x540001,0x0,0x0,0x0,0x0,0x0,0x0,0x410001,0x0,0x0,0x0,0x0])
def n191_96 : Entry := (8,[1056,2119,1216],894,0xea28800,[0x1b03d2020,0x0,0x0,0x208414004,0x0,0x0,0x0,0x0,0x0,0x0,0x1e9230440,0x0,0x108212020,0x0,0x0,0x1e8362020,0x50360060,0x108212020,0x1f83f2020,(pack [0x90720281c9172470,0x3]),0x8e80a0202,0x0,0x0,(pack [0x104a084128254207,0x12]),0x0,0x0,0xf01e6000,0x9003d4004])
def n191_97 : Entry := (9,[1056,2119],383,0xea20080,[0x3a0740a81d8888,(pack [0x502a0540f015a8a8,0xa81]),(pack [0x502a0540e815a8a8,0xa81]),v1,w26,0x4a0540a8258888,w14,v2,0x480540a8248888,w9,w3,w1,w25,0x500940c0258888,0x500900c0248888,(pack [0xe03c0789281e8cc8,0xf01]),(pack [0xd03a0749381d8cc8,0xe81]),w25,w7,w10,0x300a00c0288888,(pack [0x202a0540a802aaaa,0x3a00c0a80]),(pack [0x202a0540a802aaaa,0x3a0740a80]),0x540501500e0,v0,v3,(pack [0xa03046414005affa,0x1401800a0140c00,0x3006]),(pack [0xf0144680500aaaaa,0x140280511])])
def n191_98 : Entry := (7,[1056,199,1096,1193],1659,0xc021280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x440001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_99 : Entry := (7,[1056,199,1096,2217],1659,0xc220280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_100 : Entry := (6,[1056,199,1096,3273,1034],2682,0xa020080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420001,0x0,0x0,0x0,0x0])
def n191_101 : Entry := (7,[1056,199,1096,3273],1659,0xc020280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x12c0010,0x12d0010,0x0,0x0,0x0,0x0,0x0])
def n191_102 : Entry := (6,[1056,199,1096,1216,2154],3698,0xa004080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420100])
def n191_103 : Entry := (6,[1056,199,1096,1216,1217],3704,0xc2002a0,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x6b0001,0x0,0x0,0x0,0x0,0x0,0x670001,0x0,0x0,0x0,0x0])
def n191_104 : Entry := (7,[1056,199,1096,1216],1658,0xa820080,[0x0,0x338674004,0x0,0x0,0x0,0x0,0x319310440,0x200402020,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,(pack [0xf084100210424207,0x12]),0x0,0x0,0x1f03e6000,0x0])
def n191_105 : Entry := (6,[1056,199,1096,1221,2346],2171,0x8010208,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_106 : Entry := (7,[1056,199,1096,1221],1659,0xc8a0080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x9b0261001])
def n191_107 : Entry := (6,[1056,199,1096,3269,1034],2682,0xc004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420001,0x0,0x0,0x0,0x0])
def n191_108 : Entry := (7,[1056,199,1096,3269],1659,0xc880080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f13a0110,0x1e93c0110,0x0,0x0,0x0,0x0,0x0])
def n191_109 : Entry := (8,[1056,199,1096],635,0xa860080,[w6,v5,0x840f41e8428888,w29,v6,0x821081f8418888,w21,w6,0x88108200428888,w39,(pack [0xe07c0f89983d8cc8,0x1f03]),(pack [0xd07a0f49a83d8cc8,0x1e83]),w15,w8,0x27a1109c0448888,w21,w6,w15,w8,0x256110950448888,0x4c4b86887b8888])
def n191_110 : Entry := (7,[1056,199,1096,1216],1662,0xa020280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420001,0x0,0x0,0x0,0x0])
def n191_111 : Entry := (6,[1056,199,1096,3266,1034],2682,0xa020080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420001,0x0,0x0,0x0,0x0])
def n191_112 : Entry := (7,[1056,199,1096,3266],1659,0xc020280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f1440110,0x1e9450110,0x0,0x0,0x0,0x0,0x100])
def n191_113 : Entry := (8,[1056,199,1096],639,0xc208800,[0x0,0x4c0f81f0262222,0x4c0f41e8262222,0x210424004,0x0,0x84098200424444,0x0,0x208414004,0x820981f8414444,0x0,0x0,0x0,0x88098148264444,0x0,0x0,0x1f1410440,0x1e9430440,0x28c098688264444,0x0,0x0,0x0,w36,w37,0x50266000,w0,w2,w30,0x422c010262222])
def n191_114 : Entry := (6,[1056,199,1128,1216,2346],3190,0x8208040,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x250100])
def n191_115 : Entry := (6,[1056,199,1128,1216,1217],3700,0xc2002a0,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x6a0001,0x0,0x670001,0x0,0x0,0x0,0x0])
def n191_116 : Entry := (7,[1056,199,1128,1216],1654,0xc288800,[0x0,0x338674004,0x0,0x0,0x0,0x0,0xc618ca50632460,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x80210440,0x0,0x0,0x0,0x0,0x1f03e6000,(pack [0x904a084128254207,0x14])])
def n191_117 : Entry := (6,[1056,199,1128,1217,2186],3685,0x8600800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x410100])
def n191_118 : Entry := (7,[1056,199,1128,1217],1653,0xc308800,[0x0,0x0,0x0,0x0,0x0,0x0,0xc8190a50642460,0x0,0x1f83f2020,0x0,0x80644004,0x0,0x0,0x0,0x0,0x0,0x0,(pack [0xd0820fc208414207,0x14]),0x0,0x1e83d6000,0x0])
def n191_119 : Entry := (6,[1056,199,1128,1218,2218],2647,0x801080a,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_120 : Entry := (7,[1056,199,1128,1218],1655,0x88228a0,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xa88441001,0x0,0x0])
def n191_121 : Entry := (6,[1056,199,1128,3266,1034],2678,0x80a0880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x230001])
def n191_122 : Entry := (6,[1056,199,1128,3266,1066],2677,0x8128080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x410001,0x0,0x0,0x0])
def n191_123 : Entry := (7,[1056,199,1128,3266],1655,0x8220920,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f1560110,0x1e9570110,0x0,0x0,0x0,0x0,0x0])
def n191_124 : Entry := (8,[1056,199,1128],631,0xd208800,[w6,w40,0x860f41e8438888,w29,v6,0x8210c1f8418888,w21,w6,w41,w39,(pack [0xe07c5301f03dace8,0x7c0f81f03]),(pack [0xd07a0f4a783d8cc8,0x1e83]),0x2b210ca98438888,w8,0x2b4110aa0448888,(pack [0x7c0f81f03ec88c,0x1f01]),w6,0x2010c080438888,w8,0x20110080448888,0x4a040108218888])
def n191_125 : Entry := (7,[1056,199,3272,1033],1662,0xa800080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420001,0x0,0x0,0x0,0x1000])
def n191_126 : Entry := (6,[1056,199,3272,1097,2218],2143,0x8010808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_127 : Entry := (7,[1056,199,3272,1097],1151,0x8230280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xb00051001,0x0])
def n191_128 : Entry := (7,[1056,199,3272,1216],1662,0xa020080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420001,0x0,0x0,0x0,0x31000])
def n191_129 : Entry := (8,[1056,199,3272],639,0xa820880,[0x0,0x0,0x0,0x210424004,0x0,0x0,0x0,0x208414004,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f1630440,0x1e9640440,0x0,0x0,0x0,0x0,0xaf03e0060,0xaf83d0060,0x116008b08022222,w0,w2,0x118014b10052222,0x1e8240600])
def n191_130 : Entry := (6,[1056,199,1216,2313,2154],3190,0x810c040,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_131 : Entry := (6,[1056,199,1216,2313,1217],3196,0x8020820,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x670001,0x0,0x0,0x0])
def n191_132 : Entry := (7,[1056,199,1216,2313],1150,0xa820880,[0x0,0x0,0x0,0x338674004,0x0,0x0,0x0,0x0,0x0,0x0,0x319670440,0x0,0x0,0x0,0x0,0x0,0x0,0xb30524004,0x0,0x0,0x0])
def n191_133 : Entry := (6,[1056,199,1216,2313,2153],3190,0x810c040,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_134 : Entry := (7,[1056,199,1216,2313],1662,0xc008880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xb50521001,0x0,0x0,0x0,0x0,0x0,0x1491000,0x0,0x0,0x0,0x0])
def n191_135 : Entry := (7,[1056,199,1216,2153],1910,0x9208000,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x480010,0x12f0010,0x14e0010,0x1300010,0x0,0x0,0x0,0x0,0x0,0x0,0x16a1000,0x0,0x0,0x0,0x0,0x0,0x1491000,0x250100])
def n191_136 : Entry := (7,[1056,199,1216,1217],1916,0xc2002a0,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1310010,0x14a0010,0x14b0010,0x1320010,0x0,0x0,0x540001,0x0,0x0,0x0,0x1671000,0x0,0x0,0x410001,0x0,0x0,0x1681000,0x0])
def n191_137 : Entry := (8,[1056,199,1216],894,0xc288800,[0x0,0x0,0x0,0x208414004,0x0,0x0,0x0,0x0,0x0,0x0,0x7a0f4b683d2460,0x0,0x108212020,0x0,0x0,(pack [0xd07a0781e8042470,0x3]),0xa014028a09332470,(pack [0x10420281094c2470,0x2]),(pack [0xf07e0281f9502470,0x3]),0xa014028a11342470,0x51630600,0x0,0x0,(pack [0xc04a084128254207,0x16]),0x0,0x0,0xf01e6000,0x5ac051697000])
def n191_138 : Entry := (7,[1056,199,1218,2313],1151,0x8230280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x20001,0x0,0x0,0x9b8051001,0x0])
def n191_139 : Entry := (7,[1056,199,1218,2217],1375,0x801021a,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x590010,0x5a0010,0x238cf0110,0x2c1510110,0x2b9520110,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x9b8301010])
def n191_140 : Entry := (8,[1056,199,1218],895,0x88210e2,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2e0010,0x2f0010,0x10d10110,0x161530110,0x159550110,0x181390110,0x0,0x0,0x0,0x0,0x0,0x0,0xb88281001,0x0,0x1701000])
def n191_141 : Entry := (7,[1056,199,3266,1033],1406,0x80a0880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2f0010,0x1440010,0x1560010,0x1580010,0x13b0010,0x0,0x0,0x0,0x250001,0x0,0x0,0x0,0x8d1000])
def n191_142 : Entry := (8,[1056,199,3266],895,0x8620820,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2e0010,0x2f0010,0x11460110,0x161590110,0x1595b0110,0x1813e0110,0x0,0xf1740110,0xe9750110,0x0,0x0,0x0,0x0,0x0,0x116008010261111])
def n191_143 : Entry := (9,[1056,199],383,0xc228810,[w1,w11,w22,v1,w26,w16,w14,v2,w23,w9,w3,w1,w5,w17,w24,(pack [0xe03c5b80f01dace8,0x3c0780f01]),(pack [0xd03a5bc0e81dace8,0x3a0740e81]),0x2ec098b90268888,w7,w10,0x2ee0a0b98288888,(pack [0xd00600c0e81daefa,0x40181e03c0100e81,0x7]),(pack [0xe03a0100e803aefa,0x40e81d03a00c0e81,0x7]),(pack [0xa28e4fc13002affa,0x81300a0040080500,0x1402]),(pack [0xa04257012801affa,0x4128210020041080,0x4208]),(pack [0xa04057412000affa,0x120200000001000,0x4008]),(pack [0xa29050014005affa,0x81400a00a0140500,0x1402]),0x28051650e00])
def n191_144 : Entry := (7,[1056,1223,2056,2088],1916,0x8028880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_145 : Entry := (7,[1056,1223,2056,2152],1910,0x8200281,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x530100,0x0,0x0,0x0,0x0,0x0,0x420100,0x0])
def n191_146 : Entry := (7,[1056,1223,2056,2184],1902,0x8408480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x520001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x240100,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_147 : Entry := (8,[1056,1223,2056],894,0xea08c00,[0x0,0x1e8210440,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xbc83d6000,0x0,(pack [0xa084084210214207,0x17]),0xbe03f4004,0x0,0x500a6000,0x0,0x0,0x0,0x1f83f2020,0x0,0x0,0xf4120000700])
def n191_148 : Entry := (7,[1056,1223,1096,2057],1406,0x8200380,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x400001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n191_149 : Entry := (6,[1056,1223,1096,2153,2184],3175,0x8000680,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_150 : Entry := (7,[1056,1223,1096,2153],1399,0x8068880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc18651001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x8250101])
def n191_151 : Entry := (6,[1056,1223,1096,2217,2152],3159,0x8004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_152 : Entry := (7,[1056,1223,1096,2217],1375,0x8028881,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc38661001,0xc40651001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_153 : Entry := (7,[1056,1223,1096,2152],1655,0x9004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc20531001,0xc38561001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xd0100])
def n191_154 : Entry := (8,[1056,1223,1096],895,0x8260280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4f8261001,0xc50401001,0xc603f1001,0x0,0x0,0x1801000,0x1811000,0x0,0xc28251001,0xc30241001,0xc48281001,0xef1000,0x21000])
def n191_155 : Entry := (7,[1056,1223,2120,1218],1659,0xc004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x440001,0x0,0x1000])
def n191_156 : Entry := (8,[1056,1223,2120],639,0xe860080,[0x0,0x1303e2020,0x1303d2020,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x220264004,0x0,0x0,0x0,0x0,0x1318f0440,0x0,0x0,0x0,0x7c008130022222,0x7a008130022222,0x4f8260060,w0,w2,w30,0x14008130022222])
def n191_157 : Entry := (7,[1056,1223,2120,2152],1655,0x8004280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_158 : Entry := (8,[1056,1223,2120],895,0x8068a80,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1309f0110,0xc90401001,0xca03f1001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x20100])
def n191_159 : Entry := (6,[1056,1223,2152,1097,2218],2647,0x8004280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_160 : Entry := (7,[1056,1223,2152,1097],1655,0x8805080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xcb8441001,0x0,0x0])
def n191_161 : Entry := (7,[1056,1223,2152,2121],1655,0x9204880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_162 : Entry := (6,[1056,1223,2152,1218,2218],2647,0x8000288,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_163 : Entry := (7,[1056,1223,2152,1218],1655,0x8205280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xce0441001,0x0,0x0])
def n191_164 : Entry := (7,[1056,1223,2152,3266],1655,0x8804080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_165 : Entry := (8,[1056,1223,2152],631,0xa804080,[w6,w40,0x860f41e8438888,w29,0x820f41e8418888,0x8210c1f8418888,w21,w6,w41,w39,0x7c0f81e83e8888,w6,0x34210ccf0438888,w8,0x344110cf8448888,0x7c0941f03e8888,0x7a0941e83d8888,0x33410ccc0438888,w8,0x336110cc8448888,0x64094108218888])
def n191_166 : Entry := (7,[1056,1223,2152,2089],1909,0x9004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3f0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x250100,0x0])
def n191_167 : Entry := (7,[1056,1223,2152,2184],1639,0xa800090,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_168 : Entry := (7,[1056,1223,2152,2184],1895,0x8048890,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x540100,0x0,0x0,0x0,0x0,0x0,0x410100,0x0])
def n191_169 : Entry := (8,[1056,1223,2152],887,0xba08810,[0x0,0x0,0x0,0x1f03f0440,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xbd03e6000,0xbe83d6000,0x32410cc50432222,(pack [0x107e0fc2083f7227,0x3500fcd384]),0x326110c58442222,0x190326000,0x0,0xd303d4004,0x0,0x0,0x0,0x0,0x94128010700])
def n191_170 : Entry := (7,[1056,1223,1218,2217],1375,0x8010298,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xce0581001,0xce8571001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_171 : Entry := (8,[1056,1223,1218],895,0x822aa80,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc78021001,0xcf02c1001,0xd002b1001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xd58281001,0x0,0x4028130021111])
def n191_172 : Entry := (7,[1056,1223,3266,3337],1151,0x8248800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_173 : Entry := (8,[1056,1223,3266],895,0xa860080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xd082c1001,0xd182b1001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1b40100])
def n191_174 : Entry := (9,[1056,1223],383,0xea08810,[w1,w11,w22,w42,v7,w16,v8,0x480740e8248888,w23,w9,w3,w1,w5,w17,w24,0x3c0780e81e8888,w1,0x36a098d70268888,w7,w10,0x36c0a0d78288888,0x78bf01ee000,0x74bf81de000,(pack [0x231a2a413002aaaa,0x32a6401300]),(pack [0x104a08400801faaf,0x4109a404a0041082,0x426a]),(pack [0x4808000000faaf,0x8101a50480001002,0x406a]),(pack [0x531c2a814005aaaa,0x32c6441400]),0x280500ae000])
def n191_175 : Entry := (7,[1056,1223,2280,2152],1655,0xb800080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_176 : Entry := (8,[1056,1223,2280],895,0xa860080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xde8401001,0xdf03f1001,0x0,0xa1000,0x0,0x0,0x0,0x0,0x0,0x0,0xa0100,0x130100])
def n191_177 : Entry := (8,[1056,1223,2056],766,0xac28880,[0x0,0x1e8210440,0x0,0x208414004,0x0,0x0,0x0,0x0,0x0,0x0,0x1e81e0440,0x0,0x0,0x0,0x0,0xf03d6000,0x0,0x210420202,0x0,0x0,0x140281e80a6024,0x7a00c0f0030642,0x0,0xa0140202,0x1f83f2020,0x0,0x18032020,(pack [0xd0260001e8030742,0x3])])
def n191_178 : Entry := (7,[1056,1223,2056,2088],1788,0xe800080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_179 : Entry := (7,[1056,1223,2056,2152],1782,0xa800081,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x530100,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_180 : Entry := (7,[1056,1223,2056,2184],1774,0xa800180,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x240100,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_181 : Entry := (8,[1056,1223,2056],1022,0xa840480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x500a1001,0x1c21000,0x0,0xe18211001,0xe203f1001,0x0,0xa1000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x240100,0x130100])
def n191_182 : Entry := (8,[1056,1223,2120],767,0xa848890,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x130ad0110,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x116008130151111])
def n191_183 : Entry := (7,[1056,1223,2152,2281],1655,0x9004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x540100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100100,0x0])
def n191_184 : Entry := (7,[1056,1223,2152,1033],1782,0x8108800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x250001,0x0])
def n191_185 : Entry := (7,[1056,1223,2152,2089],1781,0xb004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x540100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x250100,0x0])
def n191_186 : Entry := (8,[1056,1223,2152],759,0xa808809,[0x7a0f81e83d4206,0x0,0x0,0x1f03f0440,0x208414004,0x0,0x0,0x0,0x0,0x0,0x1f03d0440,0x1e83e0440,0x0,0x0,0x0,0x1e83d6000,0x1f03d6000,0x6410c7d8432222,0x7e1041f8412222,0x641107e0442222,0x646f41e8322222,0x129cb0440,0xe603d4004,0x0,0x0,0x0,0x0,0x394094108214444])
def n191_187 : Entry := (7,[1056,1223,2152,2184],1767,0xa800081,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_188 : Entry := (8,[1056,1223,2152],1015,0xa840090,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x190321001,0x1c31000,0x1c51000,0x0,0xe783f1001,0x0,0x0,0x1bd1000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x140100])
def n191_189 : Entry := (9,[1056,1223],511,0xa848818,[w19,0x0,0x0,0x128254004,0xe8210440,0x0,0xf0200440,0x120244004,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf01d0440,0xe81e0440,0x0,0x0,0x0,0x0,0xe81d6000,0xf01d6000,0x140987f0262222,w20,w38,0x140a07f8282222,(pack [0xa37e0280500a7207,0x280500]),0x7180f1c07000,0x71c0e9c17000,0x390054768152222,(pack [0x40420840a0147227,0x3a0084e681]),(pack [0x3040080098137227,0x3a2080e701]),0x39205c770172222,0x500a6000,0x6fc051657000])
def n191_190 : Entry := (7,[1056,2247,1096,1218],1659,0x8208800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x440001,0x0,0x1])
def n191_191 : Entry := (8,[1056,2247,1096],639,0xaa60080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x220264004,0x0,0x0,0x0,0x0,0x131d30440,0x0,0x0,0x0,w36,w37,0x50266000,w0,w2,w30,0x4c0085a8022222])
def n191_192 : Entry := (7,[1056,2247,1224,2057],1662,0xc008480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x400001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n191_193 : Entry := (7,[1056,2247,1224,2121],1151,0x8020280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_194 : Entry := (7,[1056,2247,1224,2153],1143,0xa804080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_195 : Entry := (6,[1056,2247,1224,2153,2185],3175,0x8000290,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_196 : Entry := (7,[1056,2247,1224,2153],1655,0x804c880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xee0651001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10100])
def n191_197 : Entry := (8,[1056,2247,1224],639,0xea08810,[0x0,0x0,0x0,0x0,0x1e8400440,0x0,0x1f03f0440,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xeb03e6000,0xeb83d6000,0x3b00085a8022222,(pack [w34,0x3ba100ed00]),(pack [w35,0x3bc0fced80]),0x3b20145b0052222,0x1e8246000])
def n191_198 : Entry := (7,[1056,2247,1218,2217],1375,0x8002280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_199 : Entry := (8,[1056,2247,1218],895,0x820af00,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11d30110,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf00281001,0x0,0x40985a8021111])
def n191_200 : Entry := (6,[1056,2247,3266,1289,2154],2167,0x9004800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_201 : Entry := (7,[1056,2247,3266,1289],1151,0xa860008,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x20001,0x20001,0x0,0xf18011001,0xf20001001,0x0,0x0])
def n191_202 : Entry := (8,[1056,2247,3266],895,0x8248810,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1e50010])
def n191_203 : Entry := (9,[1056,2247],383,0xa868880,[w1,w11,w22,w42,v7,w16,v8,0x480740e8248888,w23,w9,w3,w1,w5,w17,w24,(pack [0xe03a0780f01ea8a8,0xf01]),(pack [0xd03a0740e81da8a8,0xe81]),0x3cc098f08268888,w7,w10,0x3ce0a0f10288888,(pack [0x403a00c0e81daaaa,0x3a00c0f00]),(pack [0x303a0740e803aaaa,0x3a0740e80]),(pack [0x201475013002aaaa,0x140281300]),v0,v3,(pack [0x501475414005aaaa,0x140281400]),0x28051df00e0])
def n191_204 : Entry := (7,[1056,3271,1032,2153],1910,0x8208040,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x631000,0x0,0x0,0x0,0x0,0x0,0x0,0x250100])
def n191_205 : Entry := (7,[1056,3271,1032,1064],1916,0xa800080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x540001,0x0,0x0,0x0,0x0,0x0,0x0,0x410001,0x0,0x0,0x0,0x0])
def n191_206 : Entry := (6,[1056,3271,1032,1096,2218],2654,0x8002280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x6f0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_207 : Entry := (7,[1056,3271,1032,1096],1662,0x8809808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x540001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1ec1000,0x0,0x0])
def n191_208 : Entry := (7,[1056,3271,1032,2120],1662,0xa800080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x540001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x20100])
def n191_209 : Entry := (7,[1056,3271,1032,1217],1916,0x8820080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x540001,0x0,0x0,0x0,0x0,0x0,0x0,0x410001,0x0,0x0,0x1e1000,0x0])
def n191_210 : Entry := (8,[1056,3271,1032],894,0xa820080,[0x0,0x0,0x0,0x208414004,0x0,0x0,0x0,0x0,0x0,0x0,0x1e9f60440,0x0,0x0,0x0,0x0,0xf583d0060,0xf89ee2020,0x108212020,0x1f83f2020,0xf91ef2020,0x500a0600,0x0,0x0,(pack [0x904a084128254207,0x1e]),0x0,0x0,0xf03d2020,0xf4120007000])
def n191_211 : Entry := (6,[1056,3271,1096,2217,1216],3166,0x8008808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x680001,0x0,0x0,0x0])
def n191_212 : Entry := (7,[1056,3271,1096,2217],1119,0x8018808,[0x0,0x0,0x0,0x340684004,0x0,0x0,0x0,0x338674004,0x0,0x0,0x321fa0440,0x319fb0440,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_213 : Entry := (7,[1056,3271,1096,2217],1631,0x8030288,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x50100])
def n191_214 : Entry := (7,[1056,3271,1096,1216],1662,0xa020280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1fa1000,0x0,0x0,0x0,0x420001,0x0,0x0,0x0,0x0])
def n191_215 : Entry := (7,[1056,3271,1096,3266],1659,0x8820080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x490001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n191_216 : Entry := (8,[1056,3271,1096],639,0xaa20080,[0x0,0x1303e2020,0x1303d2020,0x210424004,0x0,0x130400440,0x0,0x208414004,0x1303f0440,0x0,0x0,0x0,0x130290440,0x0,0x0,0x1f1fe0440,0x1ea000440,0x1008264004,0x0,0x0,0x0,0x4c0081f0022222,0x4c0081e8022222,0x618266000,w0,w2,(pack [0x50520a4028057227,0x3fa0a4fe00]),0x4028010262222])
def n191_217 : Entry := (7,[1056,3271,1096,2217],1375,0x8010808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1ec0010,0x1ed0010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_218 : Entry := (8,[1056,3271,1096],895,0x8822080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1ee0010,0x1f00010,0x618261001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1020281001,0x0,0x21000])
def n191_219 : Entry := (7,[1056,3271,2120,1033],1406,0xa800080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x250001,0x0,0x0,0x0,0x1000])
def n191_220 : Entry := (8,[1056,3271,2120],895,0xc800480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f10010,0x1f40010,0x130c30110,0x0,0x0,0x0,0x0,0x2070010,0x2080010,0x0,0x0,0x0,0x0,0xe30100,0x20100])
def n191_221 : Entry := (7,[1056,3271,1216,2153],1910,0xa004080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x591000,0x0,0x0,0x0,0x0,0x0,0x0,0x250100])
def n191_222 : Entry := (7,[1056,3271,1216,1217],1916,0xc200282,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x540001,0x0,0x0,0x0,0x31000,0x0,0x0,0x410001,0x0,0x0,0x41000,0x0])
def n191_223 : Entry := (8,[1056,3271,1216],894,0xa820080,[0x0,0x0,0x0,0x208414004,0x0,0x0,0x0,0x0,0x0,0x0,0x1ea100440,0x0,0x108212020,0x0,0x0,0xfb83d0060,0x621fe2020,0x108212020,0x1f83f2020,0x629ff2020,0x500a0600,0x0,0x0,(pack [0xc04a084128254207,0x20]),0x0,0x0,0xf01e6000,0xb80e8037000])
def n191_224 : Entry := (7,[1056,3271,1218,2313],1151,0xc020280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xa0010,0x0,0x0,0x0,0x0])
def n191_225 : Entry := (7,[1056,3271,1218,2217],1375,0x8010808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_226 : Entry := (8,[1056,3271,1218],895,0x8822080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x638021001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10b8281001,0x0,0x2161000])
def n191_227 : Entry := (7,[1056,3271,3266,1033],1406,0xa004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x250001,0x0,0x0,0x0,0x31000])
def n191_228 : Entry := (8,[1056,3271,3266],895,0xc020280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x12010110,0x0,0x0,0x0,0x0,0xf21e0110,0xea200110,0x0,0x0,0x0,0x0,0x0,0x14008010261111])
def n191_229 : Entry := (9,[1056,3271],383,0xa820880,[w1,w11,w22,v1,w26,w16,w14,v2,w23,w9,w3,w1,w5,w17,w24,(pack [0xe03c0790881e8cc8,0xe81]),(pack [0xd03a0750a81d8cc8,0xe81]),0x4460990d0268888,w7,w10,0x4480a10d8288888,0x78fc01e00e0,0x74fc81d00e0,(pack [0x240a80813002aaaa,0x4143201300]),v0,v3,(pack [0x540c80c14005aaaa,0x4163241400]),0x280500a0e00])
def n191_230 : Entry := (7,[1056,3271,1032,2153],1782,0x8208040,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x630001,0x0,0x0,0x0,0x0,0x0,0x0,0x140100])
def n191_231 : Entry := (7,[1056,3271,1032,1217],1788,0x8208800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4b0001,0x0,0x0,0x0,0x0,0x0,0x0,0x410001,0x0,0x0,0x1e0001,0x0])
def n191_232 : Entry := (8,[1056,3271,1032],766,0xa808808,[0x0,0x1e8210440,0x0,0x208414004,0x0,0x0,0x0,0x0,0x0,0x0,0x1ea2e0440,0x0,0x0,0x0,0x0,0xf03d6000,0x51002020,0x108212020,0x1f83f2020,0x51012020,0x140f40500a4206,0x3c00c1e8034206,0x0,(pack [0xd0280840a0144207,0x22]),0x1f83f2020,0x0,0x203d2020,(pack [0xd0060f4098004207,0x3])])
def n191_233 : Entry := (7,[1056,3271,1032,1064],1788,0x8208800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x540001,0x0,0x0,0x0,0x0,0x0,0x0,0x410001,0x0,0x0,0x0,0x0])
def n191_234 : Entry := (8,[1056,3271,1032],1022,0xa820080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x500a1001,0x2320010,0x0,0x0,0x0,0x0,0xa0100,0x0,0x0,0x0,0x250001,0x0,0x0,0x0,0x240001,0x131000])
def n191_235 : Entry := (7,[1056,3271,1096,2217],1247,0x8028808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_236 : Entry := (8,[1056,3271,1096],767,0xa828880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x130cc0110,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11a8171001,0x0,0x4c0545a8021111])
def n191_237 : Entry := (8,[1056,3271,1216],1022,0xa820080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x500a1001,0x22f0010,0x0,0x0,0x0,0x0,0xa0100,0x0,0x0,0x0,0x250001,0x0,0x0,0x0,0x1d0001,0x31000])
def n191_238 : Entry := (9,[1056,3271],511,0xa818808,[w19,0x0,0x0,0x128254004,0xe8210440,0x0,0xf0200440,0x120244004,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf2380440,0xea390440,0x0,0x0,0x0,0x0,0xe81d6000,0xf01d6000,0x14098818262222,w20,w38,0x140a0820282222,(pack [0xa37e0280500a7027,0x280500]),0x8cc0f2300070,0x8d00ea310070,0x1f20551b0152222,w4,w27,0x1f405d1b8172222,0x500a0600,0x6fc051df0070])
def n191_239 : Entry := (7,[1056,1216,2088,2152],2036,0x8209040,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420100,0x0])
def n191_240 : Entry := (8,[1056,1216,2088],1020,0xb828808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x188312020,0x0,0x0,0x0,0x0,0x0,0x0,0x500a4004,0x0,(pack [0xb0840c4210314207,0x23]),0x100202020,0x0,0x1782f6000,0xe81d0202,0x0,0x188312020,0x120240202,0x0,0x201d2020,0x1201d0202,0xe81d0600])
def n191_241 : Entry := (7,[1056,1216,1096,2281],1406,0x8208800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5b0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x30100])
def n191_242 : Entry := (7,[1056,1216,1096,2089],1532,0x8809480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5b0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_243 : Entry := (7,[1056,1216,1096,2153],1526,0x8208800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x630001,0x0,0x0,0x0,0x0,0x0,0x0,0x140100])
def n191_244 : Entry := (7,[1056,1216,1096,2217],1502,0xa000280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5b0001,0x0,0x0,0x630001,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_245 : Entry := (8,[1056,1216,1096],1022,0xa828880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x310001,0x0,0x0,0x0,0x3d0001,0x12101d1001,0x0,0x1220251001,0x0,0x1238281001,0xb1000,0x11e81d1001,0x0])
def n191_246 : Entry := (8,[1056,1216,2120],1022,0xa848880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x310001,0x0,0x0,0x0,0x3d0001,0x0,0x0,0x0,0x0,0x0,0x0,0x6200a1001,0x0])
def n191_247 : Entry := (6,[1056,1216,2152,233,3338],2678,0x9200042,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x700001,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_248 : Entry := (7,[1056,1216,2152,233],1910,0x9208040,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5a0001,0x540100,0x0,0x0,0x0,0x0,0x0,0x2520100,0x0])
def n191_249 : Entry := (7,[1056,1216,2152,2281],1910,0xa004080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5a1000,0x540100,0x0,0x0,0x0,0x0,0x0,0x100100,0x0])
def n191_250 : Entry := (7,[1056,1216,2152,2089],2036,0x8104082,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5a1000,0x0,0x540100,0x0,0x0,0x0,0x0,0x0,0x100100,0x0])
def n191_251 : Entry := (7,[1056,1216,2152,1217],2036,0x8208040,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d0001,0x0,0x0,0x0,0x0,0x0,0x4b0100,0x0,0x410001,0x0,0x0,0x2f0001,0x0,0x0])
def n191_252 : Entry := (8,[1056,1216,2152],1014,0xa308040,[0x0,0x208414004,0x0,0x0,0x0,0x0,0x1ea590440,0x0,0x0,0x0,0x1783d6000,0x908d22020,0x1f83f2020,0x910d32020,0x648301916c4206,0x4760f41e83d4206,0x0,0x1f83f2020,0x0,0x1782f6000,(pack [0xc07a0f41e83d4207,0x20]),0x12c03d4004,0x0,0x0,0x0,0x1782f4004,0x12a2534004,0x94128140700])
def n191_253 : Entry := (8,[1056,1216,1217],1020,0xaa08880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x188312020,0x100202020,0x0,0x918d52020,0x188312020,0x100202020,0x920d62020,0x148400516d4206,0x0,(pack [0x906a0c41a8354207,0x25]),0x100202020,0x0,0x1782f6000,(pack [0x6074018034207,0x21]),0x0,0x188312020,(pack [0xa048080120244207,0x25]),0x0,0xe81d6000,(pack [0x80bc020044207,0x21]),0x60100181d4206])
def n191_254 : Entry := (7,[1056,1216,1218,2217],1502,0x8002280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5d0001,0x0,0x0,0x590001,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_255 : Entry := (8,[1056,1216,1218],1022,0xa808880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xd70010,0x0,0x0,0x0,0x0,0x0,0x0,0x350001,0x0,0x0,0x0,0x2e0001,0x0,0x0,0x0,0x0,0x1300281001,0x0,0x11e80a1001,0x0])
def n191_256 : Entry := (7,[1056,1216,3266,1065],1532,0xa8000a0,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5d0001,0x0,0x0,0x0,0x2e0001,0x0,0x0,0x240001,0x0,0x0,0x40001,0x0])
def n191_257 : Entry := (8,[1056,1216,3266],1022,0xa8400b0,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x350001,0x0,0x0,0x0,0x2e0001,0xea6b0110,0x0,0x0,0x0,0x0,0x0,0x6200a1001,0xb0100])
def n191_258 : Entry := (9,[1056,1216],510,0xaa08800,[w22,(pack [0xd03a074040258cc8,0x1281]),0x4a098040258888,v2,w23,w9,w1,w5,0x50094040258888,w24,(pack [0xd03a0752f81d8cc8,0xe81]),0x4dc099320268888,v4,w10,0x4de0a1328288888,0x740201de000,(pack [0x504c4146c026a8a8,0x512]),v4,v9,(pack [0x60504186c828a8a8,0x512]),(pack [0x103a0280516eca8e,0x140291c21]),(pack [0x303a0740e803ca8e,0x3a8f00e80]),0x49c099250268888,(pack [0x804a0200a014ca8f,0x84b60940a00]),v9,0x49e0a1258288888,0x1002004e000,(pack [0xd03a07401803ca8f,0x2384220740181])])
def n191_259 : Entry := (7,[1056,1218,232,2216],1631,0x8018a80,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xcf0010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_260 : Entry := (8,[1056,1218,232],895,0xc028888,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x13c0391001,0x0,0x0,0x0,0x10d10110,0x0,0x0,0x0,0x0,0xe70100])
def n191_261 : Entry := (6,[1056,1218,1256,2153,2216],3159,0x8000288,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_262 : Entry := (7,[1056,1218,1256,2153],1399,0x8221280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x13d0601001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_263 : Entry := (7,[1056,1218,1256,2217],1375,0x8221280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x281f0101])
def n191_264 : Entry := (7,[1056,1218,1256,2249],1343,0x8030280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n191_265 : Entry := (6,[1056,1218,1256,2216,3370],2143,0x8000288,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_266 : Entry := (7,[1056,1218,1256,2216],1631,0x8010288,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x13d0501001,0x13d84f1001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2800100])
def n191_267 : Entry := (8,[1056,1218,1256],895,0x8232280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1408391001,0x0,0x0,0x0,0x18f1000,0x13e01b1001,0x13e81a1001,0x13f01f1001,0x27f1000,0xa1000])
def n191_268 : Entry := (7,[1056,1218,2280,1033],1662,0xa800080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420001,0x0,0x0,0x0,0x1000])
def n191_269 : Entry := (8,[1056,1218,2280],639,0xea08810,[0x0,0x0,0x0,0x210424004,0x0,0x0,0x0,0x208414004,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f23d0440,0x1ea400440,0x0,0x0,0x0,0x0,0x14383e0060,0x14403d0060,w18,w0,w2,w13,0x4028010362222])
def n191_270 : Entry := (7,[1056,1218,2280,2216],1631,0x8010298,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_271 : Entry := (8,[1056,1218,2280],895,0x880ac80,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1468391001,0x0,0x0,0x0,0x638021001,0x0,0x0,0x0,0x0,0xa0100])
def n191_272 : Entry := (7,[1056,1218,2280,1033],1278,0x8208800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x140001,0x0,0x0,0x0,0x1])
def n191_273 : Entry := (8,[1056,1218,2280],767,0x8218810,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2930010,0x2940010,0x0,0x0,0x0,0x0,0x0,0xb50010])
def n191_274 : Entry := (7,[1056,1218,3304,1193],1375,0x8022288,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf8050101])
def n191_275 : Entry := (7,[1056,1218,3304,1225],1343,0x8204880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1])
def n191_276 : Entry := (6,[1056,1218,3304,2216,1322],2143,0x8004880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_277 : Entry := (7,[1056,1218,3304,2216],1631,0x8022280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2980010])
def n191_278 : Entry := (8,[1056,1218,3304],895,0xa860080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x14c8391001,0x0,0x0,0x0,0x1d30010,0x0,0x0,0xfa960110,0x2970010,0xb50010])
def n191_279 : Entry := (6,[1056,1218,2120,1257,2154],2419,0x8200280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x6c0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_280 : Entry := (7,[1056,1218,2120,1257],1403,0x8260280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4d0001,0x0,0x0,0x0,0x29b1000,0x29c1000,0x0,0x0,0x0])
def n191_281 : Entry := (7,[1056,1218,2120,1033],1530,0x8848480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4d0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_282 : Entry := (8,[1056,1218,2120],1019,0xa860080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x180001,0x0,0x0,0x2a00010,0x2a10010,0x0,0x0,0x0,0x0,0x63a9d1010,0x130100])
def n191_283 : Entry := (6,[1056,1218,2216,233,1098],2651,0x8010808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_284 : Entry := (7,[1056,1218,2216,233],1631,0x8018808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x16aa90110,0x0,0x0,0x0,0x0])
def n191_285 : Entry := (6,[1056,1218,2216,1257,2154],2647,0x8000288,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_286 : Entry := (7,[1056,1218,2216,1257],1631,0x8010288,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x15583c1001,0x15603b1001,0x0,0x0])
def n191_287 : Entry := (7,[1056,1218,2216,2281],1631,0x8030288,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_288 : Entry := (7,[1056,1218,2216,3305],1631,0x8002a08,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_289 : Entry := (8,[1056,1218,2216],735,0x801aa08,[0x7a0f81e83d4206,0x0,0x0,0x210424004,0x1e8400440,0x0,0x1f03f0440,0x208414004,0x0,0x0,0x1f2600440,0x1ea610440,0x0,0x0,0x0,0x1e83d6000,0x1f03d6000,0x6c0b41b02d2222,0x800f02003c2222,0x7e0ec1f83b2222,0x3c085cd59712222,0x0,0x0,0x0,0x0,0x0,0x0,0x560acd56aaa4444])
def n191_290 : Entry := (8,[1056,1218,2216],991,0x800ae80,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x168d40110,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x51aa6540a781111,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x170100])
def n191_291 : Entry := (9,[1056,1218],511,0xa828880,[w19,0xa81e2020,0xa81d2020,0x128254004,0xe8210440,0xa8210440,0xf0200440,0x120244004,0xa8200440,0x0,0x0,0x0,0xa8180440,0x0,0x0,0xf2640440,0xea680440,0x5480540a8154206,0x0,0x0,0xc0182020,0xe81d6000,0xf01d6000,(pack [0x22100546d8022772,0x2a0540100]),w43,0x400681001a2222,0x3007c0c01f2222,0x3c2868d71722222,0x3c0100f0042222,0x3a00c0e8032222,0x1520156000,w4,w27,(pack [0x70300600b8177227,0x5720615a01]),0xa8156000,(pack [0xd1529e40500a7777,0x54529a014029420e,0x520a5])])
def n191_292 : Entry := (6,[1056,3266,232,1129,1032],3190,0x8022080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420001])
def n191_293 : Entry := (6,[1056,3266,232,1129,1064],3189,0x8820080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x670001,0x0,0x0,0x0])
def n191_294 : Entry := (7,[1056,3266,232,1129],1399,0xc020280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x322c40110,0x31ac50110,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_295 : Entry := (6,[1056,3266,232,1193,1032],3166,0xa020080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x680001,0x0,0x0,0x0])
def n191_296 : Entry := (7,[1056,3266,232,1193],1375,0xc020280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x322c90110,0x31aca0110,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_297 : Entry := (7,[1056,3266,232,3273],1343,0xc220200,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10])
def n191_298 : Entry := (6,[1056,3266,232,1032,2346],2174,0x8008808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_299 : Entry := (7,[1056,3266,232,1032],1662,0xa020080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1e0010,0x1440010,0x2c40010,0x2c60010,0x2c90010,0x0,0x0,0x0,0x420001,0x0,0x0,0x0,0x2cd1000])
def n191_300 : Entry := (8,[1056,3266,232],895,0xc020280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f2ce0110,0x1eacf0110,0x0,0x0,0x0,0x0,0x0,0x1d0010,0x1e0010,0x1460010,0xdac70110,0xd2c80110,0xfacb0110,0x2cc0100,0x8b0100])
def n191_301 : Entry := (7,[1056,3266,1256,2057],1662,0x8200680,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x400001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n191_302 : Entry := (7,[1056,3266,1256,2153],1143,0x9208800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3485e4004,0x0,0x0,0x0,0x2f29b0440,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_303 : Entry := (6,[1056,3266,1256,2153,2185],3175,0x8200280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_304 : Entry := (7,[1056,3266,1256,2153],1655,0x8244280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x16b0651001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10100])
def n191_305 : Entry := (8,[1056,3266,1256],639,0xa868880,[0x0,0x0,0x0,0x0,0x1e8400440,0x0,0x1f03f0440,0x0,0x0,0x0,0x0,0x0,0x220364004,0x0,0x0,0x0,0x0,0x1b29d0440,0x0,0x0,0x0,0x16883e6000,0x16903d6000,w18,(pack [w34,0x5ae1016a00]),(pack [w35,0x5b00fd6a80]),w13,0x140081b0022222])
def n191_306 : Entry := (7,[1056,3266,1256,2153],1399,0x8804080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x29b0010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_307 : Entry := (8,[1056,3266,1256],895,0xa860080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x29d0010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x16e01b1001,0x16e81a1001,0x0,0x0,0xa1000])
def n191_308 : Entry := (7,[1056,3266,1256,2057],1278,0xa820080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n191_309 : Entry := (7,[1056,3266,1256,2153],1271,0xa844080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_310 : Entry := (8,[1056,3266,1256],767,0xa840090,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2e11000,0x2e21000,0x0,0x1718141001,0x1720131001,0x0,0x0,0x8b1000])
def n191_311 : Entry := (6,[1056,3266,2280,3273,1194],2335,0xc200600,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_312 : Entry := (7,[1056,3266,2280,3273],1343,0xc022280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2e60010,0x10])
def n191_313 : Entry := (8,[1056,3266,2280],895,0xc020280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f1f30110,0x1e9f50110,0xc70010,0x0,0x0,0x0,0x0,0x0,0x0,0x2010010,0x0,0x0,0x0,0x2e70100,0xa0100])
def n191_314 : Entry := (8,[1056,3266,3304],895,0xa840090,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf60010])
def n191_315 : Entry := (7,[1056,3266,1032,2089],1788,0x8228800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x520001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_316 : Entry := (7,[1056,3266,1032,2153],1782,0x8208050,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x630001,0x0,0x0,0x0,0x0,0x0,0x0,0x140100])
def n191_317 : Entry := (8,[1056,3266,1032],766,0xea08810,[0x0,0x1e8210440,0x0,0x208414004,0x0,0x0,0x0,0x220364004,0x0,0x0,0x1ea6d0440,0x1b2a00440,0x0,0x0,0x0,0xf03d6000,0x1b0362020,0x108212020,0x1f83f2020,0x1c8392020,0x10f1740202,0x5d800c1e8034206,0x0,(pack [0xe0280840a0144207,0x2e]),0x1f83f2020,0x0,0x20362020,(pack [0x30060f4018034207,0x1f])])
def n191_318 : Entry := (7,[1056,3266,1032,1064],1788,0x8208800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x540001,0x0,0x0,0x0,0x1d0001,0x0,0x0,0x410001,0x0,0x0,0x1e0001,0x0])
def n191_319 : Entry := (8,[1056,3266,1032],1022,0xa860080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1eaf50110,0x2a00010,0x0,0x0,0x0,0x0,0xf9ace1001,0x0,0x0,0x250001,0x0,0x0,0x0,0x1d0001,0x41000])
def n191_320 : Entry := (9,[1056,3266],511,0xa868880,[w19,0x0,0x0,0x128254004,0xe8210440,0x0,0xf0200440,0x120244004,0x0,0x0,0x0,0x0,0x140154004,0x0,0x0,0xf26e0440,0xea720440,0x2a055520150642,0x0,0x0,0xc0182020,0xe81d6000,0xf01d6000,0x2a0080a8022222,w43,0x400681001a2222,0x3007c0c01f2222,0x3cc88cda9762222,(pack [0x45ee079788042772,0x3c0780200]),(pack [0x35f0075790032772,0x3a0740180]),0x1520150060,w4,w27,0x3005c0c0172222,0xa8150600,(pack [0x55b2b400500a7777,0x4642eb0140296f2e,0x5d03e])])
def n191_321 : Entry := (10,[1056],255,0xa828880,[(pack [0x300800c01803ca0e,0xc0180]),0x2a010020158888,0x2a00c018158888,v10,(pack [0x300600c040148cc8,0xa00]),w44,(pack [0x4008010038138cc8,0x980]),(pack [0x300600c09813c88c,0x981]),0x26054038138888,0x26050038138888,0x8010020048888,0x600c018038888,w45,w46,0x2e04c038138888,(pack [0x4008011398048cc8,0x200]),(pack [0x300600d3b8038cc8,0x180]),0x5f60555f0158888,0x10050040148888,0xe04c038138888,0x5f805d5f8178888,0xc01803e000,0xc02003e000,(pack [0x22123700a802aaaa,0x144a00a80]),v11,(pack [0xe01c09800aaaa,0xe01c0980]),(pack [0x52143740b805aaaa,0x144a40b80]),(pack [0x93a46e405178aaaa,0x147a11d22])])
def n191_322 : Entry := (7,[1216,2055,1064,2121],1278,0x8088a08,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5b0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_323 : Entry := (6,[1216,2055,1064,2185,2151],3302,0x8200061,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x680100,0x0])
def n191_324 : Entry := (7,[1216,2055,1064,2185],1262,0x8880480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2d85b2020,0x0,0x0,0x0,(pack [0xf0d016c3405b4207,0x30]),0x0,0x2d05a6000,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_325 : Entry := (7,[1216,2055,1064,2185],1774,0x8600820,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5b0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_326 : Entry := (7,[1216,2055,1064,2087],1788,0x8820080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5b0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_327 : Entry := (7,[1216,2055,1064,2151],1782,0x8248040,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x30f1000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420100,0x0])
def n191_328 : Entry := (7,[1216,2055,1064,3265],1788,0x8820080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5b0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xa0100,0x0])
def n191_329 : Entry := (8,[1216,2055,1064],766,0xa820080,[0x13aa20440,0x138310440,0x0,0x1382a0440,0x0,0x0,0x13aa30440,0x0,0x0,0x0,0x18b8274004,0x0,0x188312020,0x0,0x0,0x1890274004,0x0,(pack [0x30840c4210314207,0x31]),0x0,0x0,0x1782f6000,0xfb8276000,0x186a9e2020,0x188312020,(pack [0x1054c401502a7024,0x31]),0x18729f2020,0x20270202,0xb0270202])
def n191_330 : Entry := (7,[1216,2055,1064,2185],1518,0x8200820,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5b0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x550100,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_331 : Entry := (8,[1216,2055,1064],1022,0x8608800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x310001,0x0,0x0,0x0,0x1f71000,0x0,0x0,0x0,0x0,0x0,0x270100,0x0,0x0,0x0,0x18e0241001,0x0,0x0,0x0,0x0])
def n191_332 : Entry := (8,[1216,2055,2088],1022,0xa020080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x310001,0x0,0x0,0x0,0x139f70110,0x0,0x0,0x0,0x0,0x0,0x270100,0x0,0x0,0x0,0x0,0x0,0xa0100,0x270100,0x0])
def n191_333 : Entry := (7,[1216,2055,1063,2153],1526,0x8208800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5c0100,0x0,0x0,0x0,0x0,0x0,0x250100,0x0])
def n191_334 : Entry := (7,[1216,2055,1063,2185],1518,0x8800480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5b0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x340100,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_335 : Entry := (8,[1216,2055,1063],1022,0xc008818,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x310001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x340100,0x0,0x0,0x1928251001,0x1930241001,0x0,0xa1000,0x0,0x161000])
def n191_336 : Entry := (8,[1216,2055,2087],1022,0xe800080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x310001,0x0,0x0,0x0,0x3120010,0x0,0x0,0x0,0x0,0x0,0x340100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xb0271001])
def n191_337 : Entry := (8,[1216,2055,2151],1014,0xa104080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1782f6000,0x1063132020,0x106b142020,0x1073152020,0x107b162020,0x1782f0600,0xbc1a0340700,0x0,0x0,0x0,0x0,0x1782f4004,0x94128250700,0xa02f4004])
def n191_338 : Entry := (7,[1216,2055,1217,2185],1518,0x8200820,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5b0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2b0100,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_339 : Entry := (8,[1216,2055,1217],1022,0x8608800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x310001,0x0,0x0,0x0,0x2101000,0x0,0x0,0x0,0x0,0x0,0x2b0100,0x0,0x0,0x0,0x1980241001,0x0,0x0,0x0,0xa1000])
def n191_340 : Entry := (8,[1216,2055,3265],1022,0xc200282,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x310001,0x0,0x0,0x0,0x3170010,0x0,0x0,0x0,0x0,0x0,0x2b0100,0x0,0x0,0x0,0x0,0x0,0x0,0xa0100,0x20271001])
def n191_341 : Entry := (9,[1216,2055],510,0xc208800,[0x4c09d528268888,0x4a09c040258888,0x4a098040258888,w47,0x48099538248888,0x48094040248888,0x5009d530278888,w5,0x50094040258888,0x50091540248888,0x66e09d990278888,0x670099998268888,v4,0x6720919a0248888,0x6740a19a8288888,0x65609d938278888,0x658099940268888,(pack [0x804a02012808ca8f,0x865e0941280]),0x65a091948248888,0x65c0a1950288888,0x1002004e000,(pack [0x104ec758c027a8a8,0x190a1]),(pack [0x204cc798c826a8a8,0x19121]),v4,(pack [0x3048c7d8d024a8a8,0x191a1]),(pack [0x4050c818d828a8a8,0x19221]),0x10020040e00,0x8010098000f00])
def n191_342 : Entry := (6,[1216,1063,2056,1097,2218],2270,0x8000828,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x6e0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_343 : Entry := (7,[1216,1063,2056,1097],1278,0x8a01800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x520001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x33d1000,0x0,0x0])
def n191_344 : Entry := (7,[1216,1063,2056,2087],1788,0x8028080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_345 : Entry := (7,[1216,1063,2056,2151],1782,0x9008048,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4a0100,0x0,0x0,0x0,0x0,0x0,0x420100,0x0])
def n191_346 : Entry := (8,[1216,1063,2056],766,0xac28080,[0x0,0x1b8210440,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x108212020,0x0,0x0,0x6840dc1b8376024,0x0,(pack [0x3084084210214207,0x34]),0x0,0x0,0xf01e6000,0x1b8372020,0x11f33f2020,0x108212020,0x1d03a2020,0x11fb402020,0x3c0101b8370642,(pack [0x70260001b8370742,0x3])])
def n191_347 : Entry := (7,[1216,1063,2056,2152],1782,0x9008090,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x530100,0x0,0x0,0x0,0x0,0x0,0x420100,0x0])
def n191_348 : Entry := (7,[1216,1063,2056,2184],1774,0x8048480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x520001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x240100,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_349 : Entry := (7,[1216,1063,2056,2151],1910,0x8008049,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4a0100,0x0,0x0,0x0,0x0,0x0,0x100100,0x0])
def n191_350 : Entry := (8,[1216,1063,2056],1022,0x8408818,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xbc8371001,0x0,0x1a40211001,0x0,0x0,0x0,0x3421000,0x0,0x1a30211001,0x1a383a1001,0x0,0xa1000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x240100,0x130100])
def n191_351 : Entry := (7,[1216,1063,2088,2151],1909,0x90040c0,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4e0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4a0100,0x0,0x0,0x0,0x0,0x0,0x100100,0x0])
def n191_352 : Entry := (8,[1216,1063,2088],1021,0x8268800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1a50401001,0x0,0x0,0x0,0x3421000,0x0,0x0,0x190001,0x0,0xa1000,0x161000,0x0,0x0,0x0,0x0,0x0,0x0,0x160100,0x130100])
def n191_353 : Entry := (7,[1216,1063,2120,2151],1655,0x8008048,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_354 : Entry := (8,[1216,1063,2120],767,0x8062084,[0x0,0x2430010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x131820110,0x1a60401001,0x0,0x0,0x0,0x11f0151001,0x0,0x0,0x0,0x0,0x0,0x0,0x6008130151111])
def n191_355 : Entry := (7,[1216,1063,2152,2057],1782,0x8804080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x321000,0x540100,0x0,0x0,0x0,0x0,0x0,0x250100,0x0])
def n191_356 : Entry := (6,[1216,1063,2152,1095,2218],2647,0x8000290,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_357 : Entry := (7,[1216,1063,2152,1095],1655,0x8805880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1a88441001,0x0,0x68371001])
def n191_358 : Entry := (7,[1216,1063,2152,2119],1655,0x8008808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_359 : Entry := (8,[1216,1063,2152],759,0xa804080,[0x1b8370440,0x1f2450440,0x0,0x1f03a0440,0x0,0x0,0x1f2460440,0x0,0x0,0x0,0x64a0f81f03e4206,0x0,0x0,0x0,0x0,0x19283e6000,w48,0x6ac10da98432222,0x741041d0412222,0x6ae111aa0442222,0x1f03e6000,0x1a803e4004,0x0,0x0,0x0,0x0,0x190214004,(pack [0x106e0dc0a0144747,0x6e0940a00])])
def n191_360 : Entry := (7,[1216,1063,2152,2184],1767,0xa800090,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2a05f0101,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_361 : Entry := (8,[1216,1063,2152],1015,0x9208810,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xbe8371001,0x0,0x0,0x0,0x0,0x3461000,0x0,0x0,0x1ac83a1001,0x0,0x321000,0x371000,0x0,0x0,0x0,0x0,0x0,0x0,0x128370101,0x140100])
def n191_362 : Entry := (7,[1216,1063,2184,2057],1774,0xa000480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x400001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x240100,0x0])
def n191_363 : Entry := (6,[1216,1063,2184,1095,2218],2639,0x8000680,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_364 : Entry := (7,[1216,1063,2184,1095],1647,0x8800c81,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1a90421001,0x1ae0441001,0x0,0x0])
def n191_365 : Entry := (7,[1216,1063,2184,2119],1647,0x8002480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_366 : Entry := (7,[1216,1063,2184,2151],1639,0xa100090,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_367 : Entry := (7,[1216,1063,2184,2151],1767,0xa100090,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420100,0x0])
def n191_368 : Entry := (8,[1216,1063,2184],751,0xa800480,[0x1b8370440,0x1f2480440,0x0,0x1f0400440,0x0,0x0,0x1f2490440,0x0,0x0,0x0,0x64c0f81f03e4206,0x0,0x0,0x200402020,0x0,0x19303e6000,w48,0x6c010dae8432222,(pack [0x2080100210407227,0x6c6101b104]),0x6c2111af0442222,0x1f03e6000,0x1ad83e4004,0x0,0x0,0x0,0x0,0x0,0x6e0901b8374444])
def n191_369 : Entry := (7,[1216,1063,2184,2151],1895,0x8048058,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4a0100,0x0,0x0,0x0,0x0,0x0,0x330100,0x0])
def n191_370 : Entry := (8,[1216,1063,2184],1007,0x8248810,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xbd8371001,0x0,0x1b28401001,0x0,0x0,0x3471000,0x0,0x0,0x1ac8401001,0x0,0x321000,0x371000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x130100])
def n191_371 : Entry := (8,[1216,1063,1095],895,0x8828880,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc10151001,0x1a98351001,0x1ae8341001,0x0,0x0,0x0,0xc08161001,0x0,0x1aa8251001,0x0,0x1af8281001,0x0,0x400c130151111])
def n191_372 : Entry := (8,[1216,1063,2119],895,0x8168808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1ab0351001,0x1b00341001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x90100])
def n191_373 : Entry := (7,[1216,1063,2151,2089],1909,0x90040c0,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5c0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100100,0x0,0x0,0x0,0x0,0x0,0x140100,0x0])
def n191_374 : Entry := (8,[1216,1063,2151],887,0xb308050,[0x0,0x0,0x0,0x1f03a0440,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1a403e6000,0x1a50376000,0x6980d9410362222,(pack [0x40740e81a0347227,0x6ca0e9b103]),0x69a0e1418382222,0x190326000,0x0,0x1b68374004,0x0,0x0,0x0,0x0,0x400800c0700])
def n191_375 : Entry := (8,[1216,1063,2151],1015,0x9208050,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1a50371001,0x0,0x0,0x0,0x0,0x3431000,0x0,0x0,0x1b18341001,0x0,0x321000,0x371000,0x0,0x0,0x0,0x0,0x0,0x0,0x250100,0x100100])
def n191_376 : Entry := (9,[1216,1063],511,0xe208810,[0xb0160440,0xf24c0440,0x0,0xf0210440,0xb0210440,0x0,0xf0190440,0x0,0x0,0x0,0xf24d0440,0x0,0x0,0x0,0x0,0x64e0780f01e4206,0x0,0x0,0x108212020,0x0,0x0,0x19381e6000,(pack [0xf02c0580b0167207,0xd2c0b17]),0x6d2099b38262222,(pack [0x5042084128217227,0x6e4085b702]),w31,0x6d40a1b40282222,0xf01e6000,0xd240f3447000,0x1a58166000,0x69c055428152222,(pack [0x40420840a0147227,0x6b4085ac01]),(pack [w49,0x6cc065b201]),0x69e05d430172222,0x280500a7000,0x580b0037000])
def n191_377 : Entry := (7,[1216,2087,1096,2217],1119,0x8018a08,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x338674004,0x0,0x0,0x0,0x2fb3e0440,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_378 : Entry := (7,[1216,2087,1096,2217],1631,0x8018a08,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x50100])
def n191_379 : Entry := (8,[1216,2087,1096],639,0xb828088,[0x0,0x0,0x130372020,0x0,0x0,0x130400440,0x0,0x208414004,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1bb410440,0x0,0x0,0x0,0x0,0x7c00c1b8032222,0x4c0081b8022222,0x1448266000,w0,0x740001d0002222,(pack [0x50520a4028057227,0x6f60a5bd00]),0x1600c1b8032222])
def n191_380 : Entry := (7,[1216,2087,1096,2217],1375,0xa000280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_381 : Entry := (8,[1216,2087,1096],895,0x820da00,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1448261001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1bf0281001,0x0,0x21000])
def n191_382 : Entry := (7,[1216,2087,2120,1065],1405,0x9800808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x240001,0x0,0x0,0x1000])
def n191_383 : Entry := (8,[1216,2087,2120],895,0x8209802,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x132890110,0x0,0x0,0x0,0x0,0x0,0x3810010,0x0,0x0,0x0,0x0,0x0,0x20100])
def n191_384 : Entry := (7,[1216,2087,1218,2217],1375,0x8000282,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_385 : Entry := (8,[1216,2087,1218],895,0x8205a20,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1208021001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1c28281001,0x0,0x120101781e1111])
def n191_386 : Entry := (7,[1216,2087,3266,1065],1405,0x9800808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x240001,0x0,0x0,0x1000])
def n191_387 : Entry := (8,[1216,2087,3266],895,0x8281820,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xb38e0110,0x0,0x0,0x0,0x0,0x0,0x602c0b02e1111])
def n191_388 : Entry := (9,[1216,2087],383,0xca0c800,[v12,w11,0x4c0580b0268888,w42,0x4a0580b0258888,w16,(pack [0xe03c0780c8248cc8,0x1201]),(pack [0x402c05812024c88c,0x1202]),0x480980c8248888,0x480940c8248888,w3,0x2c0580b0168888,w5,w17,0x500900c8248888,0x3c0780b01e8888,(pack [0x602c059a28168cc8,0xb01]),0x720099c40268888,w7,0x320900c8248888,0x7220a1c48288888,(pack [0x302c0580b003aaaa,0x3c0780b00]),0x58bf81600e0,(pack [0x26fedf013002aaaa,0x706a2c1300]),v0,(pack [0x3206412000aaaa,0x320641200]),(pack [0x5700df414005aaaa,0x708a301400]),(pack [0x302c0580b003aaaa,0x3c0100b00])])
def n191_389 : Entry := (8,[1216,2087,2056],1022,0xe800080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x210001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3120010,0x0,0x0,0x0,0x0,0x0,0x160100,0x160100])
def n191_390 : Entry := (7,[1216,2087,1096,2057],1278,0x8808480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x400001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x30100])
def n191_391 : Entry := (6,[1216,2087,1096,2217,2151],3159,0x800804c,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_392 : Entry := (7,[1216,2087,1096,2217],1247,0x8009808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1cd8661001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_393 : Entry := (7,[1216,2087,1096,2151],1655,0x8209044,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1cd84c1001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_394 : Entry := (8,[1216,2087,1096],767,0x8289800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1c10261001,0x1ce8401001,0x0,0x0,0x0,0x1cc8161001,0x0,0x0,0x0,0x0,0x1ce0171001,0x0,0x400c0a8261111])
def n191_395 : Entry := (8,[1216,2087,2119],895,0x900c808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xab820110,0x0,0x0,0x0,0x0,0x0,0xb3810110,0x0,0x0,0x0,0x0,0x0,0x60080a8261111])
def n191_396 : Entry := (7,[1216,2087,2151,1065],1909,0x90040c0,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x410001,0x0,0x0,0x341000,0x0])
def n191_397 : Entry := (7,[1216,2087,2151,1217],1909,0xa044080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x410001,0x0,0x0,0x341000,0x0])
def n191_398 : Entry := (8,[1216,2087,2151],887,0xb1040c0,[0x1b83e2020,0x0,0x0,0x1f03a0440,0x208414004,0x0,0x0,0x0,0x0,0x0,0x0,0x1bba40440,0x0,0x0,0x0,0x7c0dc1b8372222,0x1a50370060,0x51c0d9ce8362222,0x740d01d0342222,0x51e0e1cf0382222,0x5e0dc1b8372222,0x0,0x1bba30440,0x0,0x0,0x0,0x0,0x6e0500a0374444])
def n191_399 : Entry := (8,[1216,2087,2151],1015,0x8184080,[0x23b0010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1bb4a0110,0x0,0x0,0x0,0x0,0x1060371001,0x0,0x0,0x0,0x0,0x0,0x370100,0x0,0x0,0x0,0x0,0x0,0x0,0x250100,0x0])
def n191_400 : Entry := (8,[1216,2087,1217],1021,0x88a0080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1d20401001,0x0,0x0,0x0,0x2101000,0x0,0x0,0x0,0x0,0x0,0x30100,0x3421000,0x0,0x0,0x240001,0x0,0x0,0xb0161010,0x131000])
def n191_401 : Entry := (9,[1216,2087],511,0xb820080,[(pack [0x602c0580f23c2470,0x1]),0xf2500440,0x0,0xf0210440,0x0,0x0,0xf0190440,0x120244004,0x0,0x0,0xf2510440,0x0,0x0,0x0,0x0,0x6560780f01e4206,0xb3ad0440,0x0,0x108212020,0x0,0x0,0x19581e6000,(pack [0x6696058bf8160772,0x580b01]),0x742099b58262222,(pack [0x5042084128217227,0x752085d282]),w31,0x7440a1b60282222,0xf01e6000,(pack [0x602c0580b0167227,0x7300790881]),0x1a58160060,0x522055cf8152222,w4,w32,0x52405dd00172222,0x80580b0162222,0x580b0030700])
def n191_402 : Entry := (7,[1216,2151,1064,2089],1909,0x8104080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2a0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x240100])
def n191_403 : Entry := (7,[1216,2151,1064,2121],1399,0x800408c,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_404 : Entry := (7,[1216,2151,1064,2185],1383,0xa100090,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2e8640202,0x0,0x0,0x0,0x320642020,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_405 : Entry := (7,[1216,2151,1064,2185],1895,0x8142090,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x240100])
def n191_406 : Entry := (8,[1216,2151,1064],887,0xa34c080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1a83e0202,0x76609c138274206,0x0,0x1502a2020,0x0,0x1f03e2020,0x7c0501f0142222,0x1d98276000,0x768099570262222,(pack [0x40540a8120247227,0x76e0a9db02]),0x76a0a1578282222,0x44050188142222,0x138276000])
def n191_407 : Entry := (6,[1216,2151,2088,1097,2218],2391,0x800804c,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_408 : Entry := (7,[1216,2151,2088,1097],1399,0x8209040,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1de0281001,0x0,0x0])
def n191_409 : Entry := (7,[1216,2151,2088,1217],1909,0x8104080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x410001,0x0,0x0,0x0,0x141000])
def n191_410 : Entry := (8,[1216,2151,2088],887,0x9204086,[0x1383e2020,0x0,0x0,0x0,0x208414004,0x0,0x0,0x0,0x0,0x0,0x0,0x13bbf0440,0x0,0x0,0x0,0x1a83e0202,0x4e09dd98270642,0x0,0x1502a2020,0x0,0x1f03e2020,0x7c0781f01e2222,0x1d98270060,0x562099de8262222,0x54090150242222,0x5640a1df0282222,0x3c0400f03e2222,0x138270600])
def n191_411 : Entry := (7,[1216,2151,1217,2185],1383,0x8180090,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_412 : Entry := (7,[1216,2151,1217,2185],1895,0x8240070,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x240100])
def n191_413 : Entry := (8,[1216,2151,1217],887,0x9208040,[0x1383e2020,0x0,0x13a620440,0x0,0x1382a0440,0x0,0x0,0x13a630440,0x0,0x0,0x0,0x66209c138274206,0x0,0x1502a2020,0x0,0x0,0x1df8274004,0x0,0x0,0x0,0x0,0x7c0781381e2222,0x1988276000,0x70c098d60262222,(pack [0x40540a8120247227,0x78a0a9e202]),0x70e0a0d68282222,0x138276000,0x200781f01e2222])
def n191_414 : Entry := (6,[1216,2151,3265,1097,2218],2391,0x800200c,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_415 : Entry := (7,[1216,2151,3265,1097],1399,0x8205084,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1e60281001,0x0,0x0])
def n191_416 : Entry := (8,[1216,2151,3265],887,0x9208040,[0x0,0x0,0x0,0x0,0x208414004,0x0,0x0,0x0,0x0,0x0,0x0,0x4e09d988270642,0x0,0x1502a2020,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x7c0781381e2222,0x1988270060,0x430099e68262222,0x54090150242222,0x4320a1e70282222,0x138270600,0x280880a0312222])
def n191_417 : Entry := (9,[1216,2151],375,0x9208040,[0x4e0780f0278888,w11,0x4c09d5a8268888,w14,w47,0x480995b8248888,w3,0x5009d5b0278888,w5,0x500915c0248888,w3,0x79e09de38278888,0x7a0099e40268888,0x7a2091e48248888,0x7a40a1e50288888,0x3c0500f01e8888,0x78009ddc0278888,0x782099dc8268888,0x784091dd0248888,0x7860a1dd8288888,0x3c0500f01e8888])
def n191_418 : Entry := (6,[1216,2151,2056,1065,2186],2534,0x8200061,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x6d1000,0x710100,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_419 : Entry := (7,[1216,2151,2056,1065],1526,0xa104080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x511000,0x5d0100,0x0,0x0,0x3d41000,0x0,0x0,0x0,0x0])
def n191_420 : Entry := (8,[1216,2151,2056],1014,0xa104080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf01e6000,0x0,0x0,0x0,0x0,(pack [0xe03c0780f01e7024,0x1]),0xd41a8350700,0x12a3d52020,0x12abd62020,0x12b3d72020,0x12bbd82020,0x40080600,0x200a0140700,0xf0140600])
def n191_421 : Entry := (7,[1216,2151,1064,2057],1526,0x8144080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e1000,0x5d0100,0x0,0x0,0x0,0x0,0x0,0x140100,0x0])
def n191_422 : Entry := (7,[1216,2151,1064,2185],1511,0xa100090,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x640001,0x0,0x0,0x0,0x641000,0x5d0100,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_423 : Entry := (8,[1216,2151,1064],1015,0xa144080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1d18271001,0x0,0x0,0x0,0x0,0x3e0001,0x0,0x0,0x0,0x0,0x3e1000,0x350100,0x1ed0141001,0x0,0x0,0x1ed8241001,0x0,0x110141001,0x4e050138141111,0x0])
def n191_424 : Entry := (8,[1216,2151,2088],1015,0x8184080,[0x2580010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x13b6d0110,0x0,0x0,0x0,0x0,0x3e0001,0x0,0x0,0x0,0x0,0x3e1000,0x350100,0x12a01e1001,0x0,0x0,0x0,0x0,0x0,0x100100,0x0])
def n191_425 : Entry := (8,[1216,2151,1217],1015,0x8248040,[0x2590010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1d20271001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2c0100,0x1a181e1001,0x0,0x0,0x1e30241001,0x0,0x0,0x4e078138271111,0x0])
def n191_426 : Entry := (8,[1216,2151,3265],1015,0xa104080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2c0100,0x10601e1001,0x0,0x0,0x0,0x0,0x0,0x220100,0x0])
def n191_427 : Entry := (9,[1216,2151],503,0xa104080,[(pack [0xe03c0792d8278cc8,0x1381]),(pack [0xe03c0792e0268cc8,0x1301]),0x4c09d5d0268888,(pack [0xe03c0792e8248cc8,0x1201]),w47,0x480995e0248888,(pack [0xe03c0792f01e8cc8,0xf01]),0x5009d5d8278888,w5,0x500915e8248888,(pack [0xe03c0780f01eca0e,0x799781]),0x7d209df20278888,0x7d4099f28268888,0x7d6091f30248888,0x7d80a1f38288888,0x799781ee000,(pack [0x76e4db813827aaaa,0x752e941382]),(pack [0x66e6dbc13026aaaa,0x754e981302]),(pack [0x46e8dc012024aaaa,0x756e9c1202]),(pack [0x86eadc414028aaaa,0x758ea01402]),0x780f01ee000,(pack [0x90280780f01ec88c,0xf3d]),0x7c009dee0278888,0x7c2099ee8268888,0x7c4091ef0248888,0x7c60a1ef8288888,(pack [0xe0280780f01ec88c,0xf01]),0x280500a0010f00])
def n191_428 : Entry := (9,[1216,1217],511,0xaa20080,[(pack [0x602c0580f25f2470,0x1]),0xf2660440,0xb2690440,0xf0210440,0xb0210440,0x0,0xf0190440,0xb0190440,0x0,0x0,0xf2670440,0xb26a0440,0x0,0x0,0x0,0x6640780f01e4206,0x66c0580b0164206,0x0,0x108212020,0xc8192020,0x0,0x19901e6000,(pack [0x302c058018037227,0x75a059a280]),0x714070d801c2222,(pack [0xb0420840d81b7227,0x7c8085e381]),w50,0x71607cd881f2222,0xf01e6000,(pack [0x402c078020047227,0x75c079a200]),0x19b0166000,0x718054d90152222,w4,(pack [w49,0x7d0065e581]),0x71a05cd98172222,0xb0166000,(pack [0x602c00c0b0037777,0x80181e0080100b01,0x605])])
def n191_429 : Entry := (8,[1216,3265,2056],1022,0xc200282,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3c0001,0x0,0x0,0x0,0x2100010,0x0,0x0,0x0,0x0,0x0,0xa0100,0x3170010,0x0,0x0,0x0,0x0,0xa0100,0x30100,0x40100])
def n191_430 : Entry := (7,[1216,3265,1096,2217],1247,0x8006280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1e60621001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_431 : Entry := (8,[1216,3265,1096],767,0x8209800,[0x0,0x26c0010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1c781c1001,0x1e683c1001,0x0,0x0,0x0,0x1cc8041001,0x0,0x0,0x0,0x0,0x1fa0171001,0x0,0x40280a81c1111])
def n191_432 : Entry := (9,[1216,3265],511,0xaa20080,[0xb0160440,0xf2700440,0x0,0xf0210440,0x0,0x0,0xf0190440,0x120244004,0x0,0x0,0xf2710440,0x0,0x0,0x0,0x0,0x66e0780f01e4206,0x2c0599b0160642,0x0,0x108212020,0xc8192020,0x0,0x19b81e6000,0x2c00c0b0032222,0x724070db81c2222,(pack [0xb0420840d81b7227,0x7d2085e781]),w50,0x72607cdc01f2222,0xf01e6000,(pack [0x402c078020047227,0x7e40790880]),0x19b0160060,0x438055fb8152222,w4,w32,0x43a05dfc0172222,0xb0160600,0x280500a0700])
def n191_433 : Entry := (10,[1216],255,0xa820080,[(pack [0x4008011398168cc8,0xb00]),(pack [0x40080113a0158cc8,0xa80]),0x2a059600158888,(pack [0x4008010040148cc8,0xa00]),0x28058040148888,w44,(pack [0x40080113a8138cc8,0x980]),0x260580c8138888,0x26055610138888,0x26050040138888,(pack [0x40080113b0048cc8,0x200]),0x2e059608168888,w45,w46,0x2e04d618138888,(pack [0x400801002004ca0e,0x119e00]),0x7f6059f70168888,0x7f8055f78158888,v13,0x7fa04df80138888,0x7fc05df88178888,0x119e004e000,(pack [0x36ec6e40b003aaaa,0x75ee500b00]),(pack [0x26ee6e80a802aaaa,0x760e540a80]),(pack [0x802802000801faaf,0x4043d30280040400,0x10fb]),(pack [0x6f06ec09800aaaa,0x762e580980]),(pack [0x56f26f00b805aaaa,0x764e5c0b80]),0x1002004e000])
def n191_434 : Entry := (7,[3264,1063,1096,2089],1405,0x8802808,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a0001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100])
def n191_435 : Entry := (7,[3264,1063,1096,2185],1391,0x82a0820,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x240101])
def n191_436 : Entry := (6,[3264,1063,1096,2217,2184],3151,0x8200820,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_437 : Entry := (7,[3264,1063,1096,2217],1375,0x8222820,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2060611001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_438 : Entry := (7,[3264,1063,1096,2184],1647,0x8880560,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2060561001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xe0100])
def n191_439 : Entry := (8,[3264,1063,1096],895,0x8608802,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1698261001,0x0,0x20703a1001,0x0,0x0,0x0,0x4091000,0x0,0x0,0x2058241001,0x2068281001,0x0,0x21000])
def n191_440 : Entry := (8,[3264,1063,2120],639,0xae28080,[0x0,0x0,0x130372020,0x210424004,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1b8290440,0x220264004,0x0,0x0,0x1f30d0440,0x0,0x1339a0440,0x0,0x0,0x0,0x6e00c1f0032222,0x6e008130022222,0x1698260060,w0,0x740001d0002222,w30,0x602c018372222])
def n191_441 : Entry := (7,[3264,1063,2120,2184],1647,0x8c00460,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_442 : Entry := (8,[3264,1063,2120],895,0xa208b00,[0x0,0x0,0x2ed0010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x132d30110,0x0,0x20a03a1001,0x0,0x0,0x0,0xfa0261001,0x0,0x0,0x0,0x0,0x0,0x20100])
def n191_443 : Entry := (6,[3264,1063,2184,1097,2218],2639,0x8200820,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_444 : Entry := (7,[3264,1063,2184,1097],1647,0x8080920,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x20c0441001,0x0,0x0])
def n191_445 : Entry := (7,[3264,1063,2184,2121],1647,0x8280aa0,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_446 : Entry := (6,[3264,1063,2184,3266,1034],2670,0x8080480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420001,0x0,0x0,0x0])
def n191_447 : Entry := (7,[3264,1063,2184,3266],1647,0x8080480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f41d0110,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_448 : Entry := (8,[3264,1063,2184],623,0x8880480,[w51,w40,0x860dc1b8438888,v5,0x840dc1b8428888,0x8410c200428888,w21,w51,w41,0x88108200428888,(pack [0xe07c0f98803e8cc8,0x1b83]),w51,0x83e10dfa8438888,w15,0x840111fb0448888,0x6e0dc1f0378888,0x6e0901b8378888,0x83610e0c8438888,w15,0x8381120d0448888,0x6e0441b8378888])
def n191_449 : Entry := (7,[3264,1063,2184,2089],1901,0x8880080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x530100,0x0,0x0,0x0,0x0,0x0,0x240100,0x0])
def n191_450 : Entry := (7,[3264,1063,2184,3265],1901,0x8200820,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x460100,0x0,0x0,0x0,0x0,0x0,0x240100,0x0])
def n191_451 : Entry := (8,[3264,1063,2184],879,0x8600820,[0x1b83e2020,0x0,0x1baef0440,0x210424004,0x1b8400440,0x0,0x0,0x1baf00440,0x0,0x0,0x1f3110440,0x2118374004,0x0,0x0,0x0,0x6e0dc1f0372222,0xf50376000,0x82810e070432222,0x80108200422222,0x82a112078442222,0x6e0f81b8372222,0x0,0x2110374004,0x0,0x0,0x0,0x0,0x90120000700])
def n191_452 : Entry := (7,[3264,1063,3265,1033],1916,0x8208800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x420001,0x0,0x0,0x0,0x0,0x0])
def n191_453 : Entry := (7,[3264,1063,3265,1097],1405,0x8822080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x570001,0x0,0x0,0x0,0x0,0x0,0x0,0x41e1000,0x0,0x0])
def n191_454 : Entry := (8,[3264,1063,3265],893,0xc208800,[0x0,0x210424004,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f3170440,0x0,0x0,0xc8192020,0x0,0x0,0x0,0x0,(pack [0x30560641582b4207,0x42]),0x0,0x2c00c018166024,0x2c0fa1283e2460,0x110c272020,0x200402020,0xc8192020,0x1114282020,0xb0160600,(pack [0xb048000018160742,0x2])])
def n191_455 : Entry := (8,[3264,1063,3266],895,0x8608800,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x20f82b1001,0x0,0x0,0xf4290110,0x1108161001,0x0,0x0,0x0,0x0,0x0,0x80240f02f1111])
def n191_456 : Entry := (9,[3264,1063],383,0xc208800,[v12,w11,(pack [0x602c059798268cc8,0x1301]),v1,(pack [0x602c058108258cc8,0x1281]),w16,w14,(pack [0x602c0580c8248cc8,0x1201]),0x480980c8248888,0x480940c8248888,w3,(pack [0x602c0597a0168cc8,0xb01]),w5,w17,0x500900c8248888,(pack [0xe03c0798c01e8cc8,0xb01]),(pack [0xa02c0580b016c88c,0xb42]),0x858099fc8268888,w7,0x320900c8248888,0x85a0a1fd0288888,(pack [0x303c0780b003aaaa,0x2c0580b00]),0x58fc816e000,(pack [0x2820b6813002aaaa,0x82d0481300]),v0,(pack [0x904806400000faaf,0xcc210480000c81,0x3309]),(pack [0x5822b6c14005aaaa,0x82f04c1400]),(pack [0x402c00c0b016aaaa,0x2c00c0f00])])
def n191_457 : Entry := (8,[3264,1063,2088],1021,0xe100080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f70010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x190001,0x0,0x0,0x161000,0x4260010,0x0,0x0,0x0,0x0,0xa0100,0x160100,0x130100])
def n191_458 : Entry := (8,[3264,1063,2120],767,0x8048a08,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x30d0010,0x0,0x1340a0110,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x6008130151111])
def n191_459 : Entry := (6,[3264,1063,2184,1095,2218],2639,0x8000128,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_460 : Entry := (7,[3264,1063,2184,1095],1647,0x8200582,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x21c8441001,0x0,0x0])
def n191_461 : Entry := (7,[3264,1063,2184,2119],1647,0x8600402,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x41d0010,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_462 : Entry := (8,[3264,1063,2184],751,0x8600820,[0x0,0x0,0x0,0x210424004,0x0,0x0,0x0,0x0,0x0,0x0,0x7c0f98e03e0642,0x0,0x0,0x200402020,0x0,0xc701f3100070,w48,0x87a10e1d0432222,0x80108200422222,0x87c1121d8442222,0x1f03e0600,0x0,0x0,0x0,0x0,0x0,0x0,0x6e0901b8374444])
def n191_463 : Entry := (8,[3264,1063,2184],1007,0x8600820,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3110010,0xf50371001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x371000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x130100])
def n191_464 : Entry := (8,[3264,1063,1095],895,0x8208900,[0x0,0x0,0x2f60010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2050151001,0x0,0x21d0341001,0x0,0x0,0x0,0x2048161001,0x0,0x0,0x0,0x21e0281001,0x0,0x400c130151111])
def n191_465 : Entry := (8,[3264,1063,2119],895,0xa800480,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x21e8341001,0x0,0x0,0x4290010,0xfa0161001,0x0,0x0,0x0,0x0,0x0,0x90100])
def n191_466 : Entry := (8,[3264,1063,3265],1021,0xc200282,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3170010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x340001,0x0,0x0,0x31000,0x4260010,0x0,0x0,0x0,0x0,0x0,0xb0160101,0x130100])
def n191_467 : Entry := (9,[3264,1063],511,0xa820080,[0xb01e2020,0x0,0xb2f90440,0x128254004,0xb0210440,0x0,0x0,0xb0190440,0x0,0x0,0x0,0xb2fa0440,0x0,0x0,0x0,0x3c0798e81e0642,0x2238164004,0x0,0x108212020,0x0,0x0,0xc740f3180070,(pack [0x902c0580b0167207,0x10d80b1f]),0x88609a208262222,w20,w31,0x8880a2210282222,0xf01e0600,0x2c0580f0162222,0x21b0166000,0x86e0556f8152222,w4,(pack [w49,0x8800661f81]),0x87005d700172222,0x2c0100b0162222,0x580b0037000])
def n191_468 : Entry := (8,[3264,2087,1032],1022,0xa800080,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1b9eb0110,0x0,0x0,0x0,0x0,0x0,0x4260010,0x0,0x0,0x0,0x0,0xa0100,0x0,0x0,0x0,0x250001,0x0,0x0,0x0,0x120371010,0x131000])
def n191_469 : Entry := (7,[3264,2087,1096,2217],1247,0x8018008,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1fa0010,0x2f9ed0110,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])
def n191_470 : Entry := (8,[3264,2087,1096],767,0xa020280,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1fe0010,0x1b9f00110,0x1048261001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2270171001,0x0,0x400c0a8261111])
def n191_471 : Entry := (8,[3264,2087,2119],895,0xa020084,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x21f0010,0x0,0xaa090110,0x0,0x0,0x0,0x0,0x21e0010,0xb2080110,0x0,0x0,0x0,0x0,0x0,0x60080a8261111])
def n191_472 : Entry := (9,[3264,2087],511,0xa828080,[0x0,0x0,0x0,0x128254004,0x0,0x0,0x0,0x120244004,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3c0799081e0642,0xb3f30440,0x0,0x108212020,0x0,0x0,0xc840f2110070,(pack [0x686c058fc8160772,0x580b01]),0x8a209a228262222,w20,w31,0x8a40a2230282222,0xf01e0600,0x11340f42b0070,0x21b0160060,0x5d2056278152222,w4,w32,0x5d405e280172222,0x280500a0700,0x580b0030700])
def n191_473 : Entry := (9,[3264,3265],511,0xc208880,[0x0,0x0,0x0,0x128254004,0x0,0x0,0x0,0x120244004,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3c0799b81e0642,0x2c0599d8160642,0x0,0x108212020,0xc8192020,0x0,0x19b81e0060,(pack [0x388e05a150032772,0x2c0580180]),0x44a0721701c2222,w43,w50,0x44c07e1781f2222,0xf01e0600,(pack [0x489007a158042772,0x2c0780200]),0x19d8160060,0x44e056180152222,w4,w32,0x45005e188172222,0xb0160600,(pack [0x60060580b0167777,0x200302c00c0181,0x3c01])])
def n191_474 : Entry := (10,[3264],255,0xa820080,[0x2c010020168888,0x2a010020158888,0x2a0597e8158888,v10,0x28058040148888,w44,0x26010020138888,0x260580c8138888,0x260557f8138888,0x26050040138888,0x8010020048888,0x2e0597f0168888,w45,w46,0x2e04d800138888,(pack [0x4008cf0020040eca,0x100200]),0x8ae059ff8168888,0x8b0056000158888,v13,0x8b204e008138888,0x8b405e010178888,0x119e00400e0,(pack [0x38930c80b003aaaa,0x8a68a40b00]),(pack [0x28950cc0a802aaaa,0x8a88a80a80]),v11,(pack [0x8970d009800aaaa,0x8aa8ac0980]),(pack [0x58990d40b805aaaa,0x8ac8b00b80]),0x10020040e00])
def n191_475 : Entry := (11,[],127,0xa820080,[0x6011808038888,0x4011810028888,0x400d828028888,0x2010040018888,0x200d830018888,0x2009840018888,0x11818008888,0xc038008888,0x9848008888,0x5850008888,0xa011820048888,0xa00d838038888,0xa008030028888,0xa005858018888,0xa001860008888,0x8b6012018048888,0x8b800e020038888,0x8ba00a028028888,0x8bc006030018888,0x8be002038008888,0x8c0016040058888])
def c191_0 : List Entry := [n191_0,n191_1,n191_2,n191_3,n191_4,n191_5,n191_6,n191_7]
def c191_1 : List Entry := [n191_8,n191_9,n191_10,n191_11,n191_12,n191_13,n191_14,n191_15]
def c191_2 : List Entry := [n191_16,n191_17,n191_18,n191_19,n191_20,n191_21,n191_22,n191_23]
def c191_3 : List Entry := [n191_24,n191_25,n191_26,n191_27,n191_28,n191_29,n191_30,n191_31]
def c191_4 : List Entry := [n191_32,n191_33,n191_34,n191_35,n191_36,n191_37,n191_38,n191_39]
def c191_5 : List Entry := [n191_40,n191_41,n191_42,n191_43,n191_44,n191_45,n191_46,n191_47]
def c191_6 : List Entry := [n191_48,n191_49,n191_50,n191_51,n191_52,n191_53,n191_54,n191_55]
def c191_7 : List Entry := [n191_56,n191_57,n191_58,n191_59,n191_60,n191_61,n191_62,n191_63]
def c191_8 : List Entry := [n191_64,n191_65,n191_66,n191_67,n191_68,n191_69,n191_70,n191_71]
def c191_9 : List Entry := [n191_72,n191_73,n191_74,n191_75,n191_76,n191_77,n191_78,n191_79]
def c191_10 : List Entry := [n191_80,n191_81,n191_82,n191_83,n191_84,n191_85,n191_86,n191_87]
def c191_11 : List Entry := [n191_88,n191_89,n191_90,n191_91,n191_92,n191_93,n191_94,n191_95]
def c191_12 : List Entry := [n191_96,n191_97,n191_98,n191_99,n191_100,n191_101,n191_102,n191_103]
def c191_13 : List Entry := [n191_104,n191_105,n191_106,n191_107,n191_108,n191_109,n191_110,n191_111]
def c191_14 : List Entry := [n191_112,n191_113,n191_114,n191_115,n191_116,n191_117,n191_118,n191_119]
def c191_15 : List Entry := [n191_120,n191_121,n191_122,n191_123,n191_124,n191_125,n191_126,n191_127]
def c191_16 : List Entry := [n191_128,n191_129,n191_130,n191_131,n191_132,n191_133,n191_134,n191_135]
def c191_17 : List Entry := [n191_136,n191_137,n191_138,n191_139,n191_140,n191_141,n191_142,n191_143]
def c191_18 : List Entry := [n191_144,n191_145,n191_146,n191_147,n191_148,n191_149,n191_150,n191_151]
def c191_19 : List Entry := [n191_152,n191_153,n191_154,n191_155,n191_156,n191_157,n191_158,n191_159]
def c191_20 : List Entry := [n191_160,n191_161,n191_162,n191_163,n191_164,n191_165,n191_166,n191_167]
def c191_21 : List Entry := [n191_168,n191_169,n191_170,n191_171,n191_172,n191_173,n191_174,n191_175]
def c191_22 : List Entry := [n191_176,n191_177,n191_178,n191_179,n191_180,n191_181,n191_182,n191_183]
def c191_23 : List Entry := [n191_184,n191_185,n191_186,n191_187,n191_188,n191_189,n191_190,n191_191]
def c191_24 : List Entry := [n191_192,n191_193,n191_194,n191_195,n191_196,n191_197,n191_198,n191_199]
def c191_25 : List Entry := [n191_200,n191_201,n191_202,n191_203,n191_204,n191_205,n191_206,n191_207]
def c191_26 : List Entry := [n191_208,n191_209,n191_210,n191_211,n191_212,n191_213,n191_214,n191_215]
def c191_27 : List Entry := [n191_216,n191_217,n191_218,n191_219,n191_220,n191_221,n191_222,n191_223]
def c191_28 : List Entry := [n191_224,n191_225,n191_226,n191_227,n191_228,n191_229,n191_230,n191_231]
def c191_29 : List Entry := [n191_232,n191_233,n191_234,n191_235,n191_236,n191_237,n191_238,n191_239]
def c191_30 : List Entry := [n191_240,n191_241,n191_242,n191_243,n191_244,n191_245,n191_246,n191_247]
def c191_31 : List Entry := [n191_248,n191_249,n191_250,n191_251,n191_252,n191_253,n191_254,n191_255]
def c191_32 : List Entry := [n191_256,n191_257,n191_258,n191_259,n191_260,n191_261,n191_262,n191_263]
def c191_33 : List Entry := [n191_264,n191_265,n191_266,n191_267,n191_268,n191_269,n191_270,n191_271]
def c191_34 : List Entry := [n191_272,n191_273,n191_274,n191_275,n191_276,n191_277,n191_278,n191_279]
def c191_35 : List Entry := [n191_280,n191_281,n191_282,n191_283,n191_284,n191_285,n191_286,n191_287]
def c191_36 : List Entry := [n191_288,n191_289,n191_290,n191_291,n191_292,n191_293,n191_294,n191_295]
def c191_37 : List Entry := [n191_296,n191_297,n191_298,n191_299,n191_300,n191_301,n191_302,n191_303]
def c191_38 : List Entry := [n191_304,n191_305,n191_306,n191_307,n191_308,n191_309,n191_310,n191_311]
def c191_39 : List Entry := [n191_312,n191_313,n191_314,n191_315,n191_316,n191_317,n191_318,n191_319]
def c191_40 : List Entry := [n191_320,n191_321,n191_322,n191_323,n191_324,n191_325,n191_326,n191_327]
def c191_41 : List Entry := [n191_328,n191_329,n191_330,n191_331,n191_332,n191_333,n191_334,n191_335]
def c191_42 : List Entry := [n191_336,n191_337,n191_338,n191_339,n191_340,n191_341,n191_342,n191_343]
def c191_43 : List Entry := [n191_344,n191_345,n191_346,n191_347,n191_348,n191_349,n191_350,n191_351]
def c191_44 : List Entry := [n191_352,n191_353,n191_354,n191_355,n191_356,n191_357,n191_358,n191_359]
def c191_45 : List Entry := [n191_360,n191_361,n191_362,n191_363,n191_364,n191_365,n191_366,n191_367]
def c191_46 : List Entry := [n191_368,n191_369,n191_370,n191_371,n191_372,n191_373,n191_374,n191_375]
def c191_47 : List Entry := [n191_376,n191_377,n191_378,n191_379,n191_380,n191_381,n191_382,n191_383]
def c191_48 : List Entry := [n191_384,n191_385,n191_386,n191_387,n191_388,n191_389,n191_390,n191_391]
def c191_49 : List Entry := [n191_392,n191_393,n191_394,n191_395,n191_396,n191_397,n191_398,n191_399]
def c191_50 : List Entry := [n191_400,n191_401,n191_402,n191_403,n191_404,n191_405,n191_406,n191_407]
def c191_51 : List Entry := [n191_408,n191_409,n191_410,n191_411,n191_412,n191_413,n191_414,n191_415]
def c191_52 : List Entry := [n191_416,n191_417,n191_418,n191_419,n191_420,n191_421,n191_422,n191_423]
def c191_53 : List Entry := [n191_424,n191_425,n191_426,n191_427,n191_428,n191_429,n191_430,n191_431]
def c191_54 : List Entry := [n191_432,n191_433,n191_434,n191_435,n191_436,n191_437,n191_438,n191_439]
def c191_55 : List Entry := [n191_440,n191_441,n191_442,n191_443,n191_444,n191_445,n191_446,n191_447]
def c191_56 : List Entry := [n191_448,n191_449,n191_450,n191_451,n191_452,n191_453,n191_454,n191_455]
def c191_57 : List Entry := [n191_456,n191_457,n191_458,n191_459,n191_460,n191_461,n191_462,n191_463]
def c191_58 : List Entry := [n191_464,n191_465,n191_466,n191_467,n191_468,n191_469,n191_470,n191_471]
def c191_59 : List Entry := [n191_472,n191_473,n191_474,n191_475]
def entries191 : List Entry := c191_0 ++ c191_1 ++ c191_2 ++ c191_3 ++ c191_4 ++ c191_5 ++ c191_6 ++ c191_7 ++ c191_8 ++ c191_9 ++ c191_10 ++ c191_11 ++ c191_12 ++ c191_13 ++ c191_14 ++ c191_15 ++ c191_16 ++ c191_17 ++ c191_18 ++ c191_19 ++ c191_20 ++ c191_21 ++ c191_22 ++ c191_23 ++ c191_24 ++ c191_25 ++ c191_26 ++ c191_27 ++ c191_28 ++ c191_29 ++ c191_30 ++ c191_31 ++ c191_32 ++ c191_33 ++ c191_34 ++ c191_35 ++ c191_36 ++ c191_37 ++ c191_38 ++ c191_39 ++ c191_40 ++ c191_41 ++ c191_42 ++ c191_43 ++ c191_44 ++ c191_45 ++ c191_46 ++ c191_47 ++ c191_48 ++ c191_49 ++ c191_50 ++ c191_51 ++ c191_52 ++ c191_53 ++ c191_54 ++ c191_55 ++ c191_56 ++ c191_57 ++ c191_58 ++ c191_59
def db191 : Array Entry := entries191.toArray
def book255 : Array Nat := #[]
def g255 : Spec := ⟨rootsOf 255,targetOf 255,[0,1,2,3,4,5,6,7,8,10,12,14,16,17,20,21,24,28,32,33,34,35,40,42,48,49,56,64,68,96,128,192],[(domainOf 255 64 0,12)],[[]],book255,1⟩
def entries255 : List Entry := []
def db255 : Array Entry := entries255.toArray
def fixRows (z o : Nat) : List Move := (List.range 8).filterMap fun j =>
 let x := inputs.getD j zero
 let step := Fin.ofNat 256 (1 <<< j)
 if z.testBit j then some (zero,x,step)
 else if o.testBit j then some (~~~x,zero,step) else none

def checkPerm (g : Spec) (xs : List Nat) : Bool :=
 (movedWord (xs.map swapRows) g.target == g.target) &&
 decide (∀ r : Row, movedRow (xs.map swapRows) (movedRow (xs.reverse.map swapRows) r) = r)
theorem checkedPerms {g : Spec} (ok : g.plans.all (checkPerm g) = true) (p : Nat) :
 permWord g p g.target = g.target ∧ ∀ r : Row,
 movedRow ((g.plans.getD p []).map swapRows) (movedRow ((g.plans.getD p []).reverse.map swapRows) r)=r := by
 cases h : g.plans[p]? with
 | none => simp [permWord,List.getD_eq_getElem?_getD,h,movedWord,movedRow]
 | some xs =>
  have chk := List.all_eq_true.mp ok xs (List.mem_of_getElem? h)
  simpa only [checkPerm,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,permWord,
   List.getD_eq_getElem?_getD,h,Option.getD_some] using chk

theorem lowerFrom {raw T cap} (xs : List (Sig × Row × Row)) (hp : proper T)
 (ok : checkEssential T raw xs = true) (eq : xs.map Prod.fst = raw)
 (impossible : Impossible true T cap raw.toFinset) : Lower true raw T (cap+1) := by
 apply lower_impossible hp (essential_plain ok).1 (essential_plain ok).2 _ impossible
 intro v hv
 apply essential_ok ok v
 rw [eq]
 exact List.mem_toFinset.mpr hv

theorem checkedList {g : Spec} (xs : List Entry)
 (good : xs.all (verify g xs.toArray) = true) (j : Nat) (hj : j < xs.toArray.size) :
 verify g xs.toArray (xs.toArray[j]?.getD default) = true := by
 have hlen : j < xs.length := by simpa using hj
 have hm : xs[j]?.getD default ∈ xs := by
  simp only [List.getElem?_eq_getElem hlen,Option.getD_some]
  exact List.getElem_mem hlen
 simpa using List.all_eq_true.mp good _ hm
def specBy : Nat → Spec
 | 137 => g137
 | 146 => g146
 | 164 => g164
 | 139 => g139
 | 141 => g141
 | 147 => g147
 | 150 => g150
 | 153 => g153
 | 154 => g154
 | 165 => g165
 | 166 => g166
 | 169 => g169
 | 172 => g172
 | 178 => g178
 | 180 => g180
 | 155 => g155
 | 171 => g171
 | 173 => g173
 | 179 => g179
 | 181 => g181
 | 182 => g182
 | 185 => g185
 | 186 => g186
 | 188 => g188
 | 159 => g159
 | 175 => g175
 | 183 => g183
 | 187 => g187
 | 189 => g189
 | 190 => g190
 | 191 => g191
 | 255 => g255
 | _ => g137
def dbBy : Nat → Array Entry
 | 137 => db137
 | 146 => db146
 | 164 => db164
 | 139 => db139
 | 141 => db141
 | 147 => db147
 | 150 => db150
 | 153 => db153
 | 154 => db154
 | 165 => db165
 | 166 => db166
 | 169 => db169
 | 172 => db172
 | 178 => db178
 | 180 => db180
 | 155 => db155
 | 171 => db171
 | 173 => db173
 | 179 => db179
 | 181 => db181
 | 182 => db182
 | 185 => db185
 | 186 => db186
 | 188 => db188
 | 159 => db159
 | 175 => db175
 | 183 => db183
 | 187 => db187
 | 189 => db189
 | 190 => db190
 | 191 => db191
 | 255 => db255
 | _ => #[]
def graphIds : List Nat := [137,146,164,139,141,147,150,153,154,165,166,169,172,178,180,155,171,173,179,181,182,185,186,188,159,175,183,187,189,190,191,255]
def AllChecks : Prop := ∀ m ∈ graphIds, ∀ j, j < (dbBy m).size → verify (specBy m) (dbBy m) ((dbBy m)[j]?.getD default) = true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c137_0_w : { _u : Unit // c137_0.all (verify g137 db137) = true } :=
  ⟨(), by decide +kernel⟩
lemma ok_c137_0 : c137_0.all (verify g137 db137) = true := ok_c137_0_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c146_0_w : { _u : Unit // c146_0.all (verify g146 db146) = true } :=
  ⟨ok_c137_0_w.1, by decide +kernel⟩
lemma ok_c146_0 : c146_0.all (verify g146 db146) = true := ok_c146_0_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c164_0_w : { _u : Unit // c164_0.all (verify g164 db164) = true } :=
  ⟨ok_c146_0_w.1, by decide +kernel⟩
lemma ok_c164_0 : c164_0.all (verify g164 db164) = true := ok_c164_0_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c155_0_w : { _u : Unit // c155_0.all (verify g155 db155) = true } :=
  ⟨ok_c164_0_w.1, by decide +kernel⟩
lemma ok_c155_0 : c155_0.all (verify g155 db155) = true := ok_c155_0_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c155_1_w : { _u : Unit // c155_1.all (verify g155 db155) = true } :=
  ⟨ok_c155_0_w.1, by decide +kernel⟩
lemma ok_c155_1 : c155_1.all (verify g155 db155) = true := ok_c155_1_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c155_2_w : { _u : Unit // c155_2.all (verify g155 db155) = true } :=
  ⟨ok_c155_1_w.1, by decide +kernel⟩
lemma ok_c155_2 : c155_2.all (verify g155 db155) = true := ok_c155_2_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c173_0_w : { _u : Unit // c173_0.all (verify g173 db173) = true } :=
  ⟨ok_c155_2_w.1, by decide +kernel⟩
lemma ok_c173_0 : c173_0.all (verify g173 db173) = true := ok_c173_0_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c173_1_w : { _u : Unit // c173_1.all (verify g173 db173) = true } :=
  ⟨ok_c173_0_w.1, by decide +kernel⟩
lemma ok_c173_1 : c173_1.all (verify g173 db173) = true := ok_c173_1_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c173_2_w : { _u : Unit // c173_2.all (verify g173 db173) = true } :=
  ⟨ok_c173_1_w.1, by decide +kernel⟩
lemma ok_c173_2 : c173_2.all (verify g173 db173) = true := ok_c173_2_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c182_0_w : { _u : Unit // c182_0.all (verify g182 db182) = true } :=
  ⟨ok_c173_2_w.1, by decide +kernel⟩
lemma ok_c182_0 : c182_0.all (verify g182 db182) = true := ok_c182_0_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c182_1_w : { _u : Unit // c182_1.all (verify g182 db182) = true } :=
  ⟨ok_c182_0_w.1, by decide +kernel⟩
lemma ok_c182_1 : c182_1.all (verify g182 db182) = true := ok_c182_1_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c182_2_w : { _u : Unit // c182_2.all (verify g182 db182) = true } :=
  ⟨ok_c182_1_w.1, by decide +kernel⟩
lemma ok_c182_2 : c182_2.all (verify g182 db182) = true := ok_c182_2_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_0_w : { _u : Unit // c191_0.all (verify g191 db191) = true } :=
  ⟨ok_c182_2_w.1, by decide +kernel⟩
lemma ok_c191_0 : c191_0.all (verify g191 db191) = true := ok_c191_0_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_1_w : { _u : Unit // c191_1.all (verify g191 db191) = true } :=
  ⟨ok_c191_0_w.1, by decide +kernel⟩
lemma ok_c191_1 : c191_1.all (verify g191 db191) = true := ok_c191_1_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_2_w : { _u : Unit // c191_2.all (verify g191 db191) = true } :=
  ⟨ok_c191_1_w.1, by decide +kernel⟩
lemma ok_c191_2 : c191_2.all (verify g191 db191) = true := ok_c191_2_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_3_w : { _u : Unit // c191_3.all (verify g191 db191) = true } :=
  ⟨ok_c191_2_w.1, by decide +kernel⟩
lemma ok_c191_3 : c191_3.all (verify g191 db191) = true := ok_c191_3_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_4_w : { _u : Unit // c191_4.all (verify g191 db191) = true } :=
  ⟨ok_c191_3_w.1, by decide +kernel⟩
lemma ok_c191_4 : c191_4.all (verify g191 db191) = true := ok_c191_4_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_5_w : { _u : Unit // c191_5.all (verify g191 db191) = true } :=
  ⟨ok_c191_4_w.1, by decide +kernel⟩
lemma ok_c191_5 : c191_5.all (verify g191 db191) = true := ok_c191_5_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_6_w : { _u : Unit // c191_6.all (verify g191 db191) = true } :=
  ⟨ok_c191_5_w.1, by decide +kernel⟩
lemma ok_c191_6 : c191_6.all (verify g191 db191) = true := ok_c191_6_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_7_w : { _u : Unit // c191_7.all (verify g191 db191) = true } :=
  ⟨ok_c191_6_w.1, by decide +kernel⟩
lemma ok_c191_7 : c191_7.all (verify g191 db191) = true := ok_c191_7_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_8_w : { _u : Unit // c191_8.all (verify g191 db191) = true } :=
  ⟨ok_c191_7_w.1, by decide +kernel⟩
lemma ok_c191_8 : c191_8.all (verify g191 db191) = true := ok_c191_8_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_9_w : { _u : Unit // c191_9.all (verify g191 db191) = true } :=
  ⟨ok_c191_8_w.1, by decide +kernel⟩
lemma ok_c191_9 : c191_9.all (verify g191 db191) = true := ok_c191_9_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_10_w : { _u : Unit // c191_10.all (verify g191 db191) = true } :=
  ⟨ok_c191_9_w.1, by decide +kernel⟩
lemma ok_c191_10 : c191_10.all (verify g191 db191) = true := ok_c191_10_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_11_w : { _u : Unit // c191_11.all (verify g191 db191) = true } :=
  ⟨ok_c191_10_w.1, by decide +kernel⟩
lemma ok_c191_11 : c191_11.all (verify g191 db191) = true := ok_c191_11_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_12_w : { _u : Unit // c191_12.all (verify g191 db191) = true } :=
  ⟨ok_c191_11_w.1, by decide +kernel⟩
lemma ok_c191_12 : c191_12.all (verify g191 db191) = true := ok_c191_12_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_13_w : { _u : Unit // c191_13.all (verify g191 db191) = true } :=
  ⟨ok_c191_12_w.1, by decide +kernel⟩
lemma ok_c191_13 : c191_13.all (verify g191 db191) = true := ok_c191_13_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_14_w : { _u : Unit // c191_14.all (verify g191 db191) = true } :=
  ⟨ok_c191_13_w.1, by decide +kernel⟩
lemma ok_c191_14 : c191_14.all (verify g191 db191) = true := ok_c191_14_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_15_w : { _u : Unit // c191_15.all (verify g191 db191) = true } :=
  ⟨ok_c191_14_w.1, by decide +kernel⟩
lemma ok_c191_15 : c191_15.all (verify g191 db191) = true := ok_c191_15_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_16_w : { _u : Unit // c191_16.all (verify g191 db191) = true } :=
  ⟨ok_c191_15_w.1, by decide +kernel⟩
lemma ok_c191_16 : c191_16.all (verify g191 db191) = true := ok_c191_16_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_17_w : { _u : Unit // c191_17.all (verify g191 db191) = true } :=
  ⟨ok_c191_16_w.1, by decide +kernel⟩
lemma ok_c191_17 : c191_17.all (verify g191 db191) = true := ok_c191_17_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_18_w : { _u : Unit // c191_18.all (verify g191 db191) = true } :=
  ⟨ok_c191_17_w.1, by decide +kernel⟩
lemma ok_c191_18 : c191_18.all (verify g191 db191) = true := ok_c191_18_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_19_w : { _u : Unit // c191_19.all (verify g191 db191) = true } :=
  ⟨ok_c191_18_w.1, by decide +kernel⟩
lemma ok_c191_19 : c191_19.all (verify g191 db191) = true := ok_c191_19_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_20_w : { _u : Unit // c191_20.all (verify g191 db191) = true } :=
  ⟨ok_c191_19_w.1, by decide +kernel⟩
lemma ok_c191_20 : c191_20.all (verify g191 db191) = true := ok_c191_20_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_21_w : { _u : Unit // c191_21.all (verify g191 db191) = true } :=
  ⟨ok_c191_20_w.1, by decide +kernel⟩
lemma ok_c191_21 : c191_21.all (verify g191 db191) = true := ok_c191_21_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_22_w : { _u : Unit // c191_22.all (verify g191 db191) = true } :=
  ⟨ok_c191_21_w.1, by decide +kernel⟩
lemma ok_c191_22 : c191_22.all (verify g191 db191) = true := ok_c191_22_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_23_w : { _u : Unit // c191_23.all (verify g191 db191) = true } :=
  ⟨ok_c191_22_w.1, by decide +kernel⟩
lemma ok_c191_23 : c191_23.all (verify g191 db191) = true := ok_c191_23_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_24_w : { _u : Unit // c191_24.all (verify g191 db191) = true } :=
  ⟨ok_c191_23_w.1, by decide +kernel⟩
lemma ok_c191_24 : c191_24.all (verify g191 db191) = true := ok_c191_24_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_25_w : { _u : Unit // c191_25.all (verify g191 db191) = true } :=
  ⟨ok_c191_24_w.1, by decide +kernel⟩
lemma ok_c191_25 : c191_25.all (verify g191 db191) = true := ok_c191_25_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_26_w : { _u : Unit // c191_26.all (verify g191 db191) = true } :=
  ⟨ok_c191_25_w.1, by decide +kernel⟩
lemma ok_c191_26 : c191_26.all (verify g191 db191) = true := ok_c191_26_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_27_w : { _u : Unit // c191_27.all (verify g191 db191) = true } :=
  ⟨ok_c191_26_w.1, by decide +kernel⟩
lemma ok_c191_27 : c191_27.all (verify g191 db191) = true := ok_c191_27_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_28_w : { _u : Unit // c191_28.all (verify g191 db191) = true } :=
  ⟨ok_c191_27_w.1, by decide +kernel⟩
lemma ok_c191_28 : c191_28.all (verify g191 db191) = true := ok_c191_28_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_29_w : { _u : Unit // c191_29.all (verify g191 db191) = true } :=
  ⟨ok_c191_28_w.1, by decide +kernel⟩
lemma ok_c191_29 : c191_29.all (verify g191 db191) = true := ok_c191_29_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_30_w : { _u : Unit // c191_30.all (verify g191 db191) = true } :=
  ⟨ok_c191_29_w.1, by decide +kernel⟩
lemma ok_c191_30 : c191_30.all (verify g191 db191) = true := ok_c191_30_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_31_w : { _u : Unit // c191_31.all (verify g191 db191) = true } :=
  ⟨ok_c191_30_w.1, by decide +kernel⟩
lemma ok_c191_31 : c191_31.all (verify g191 db191) = true := ok_c191_31_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_32_w : { _u : Unit // c191_32.all (verify g191 db191) = true } :=
  ⟨ok_c191_31_w.1, by decide +kernel⟩
lemma ok_c191_32 : c191_32.all (verify g191 db191) = true := ok_c191_32_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_33_w : { _u : Unit // c191_33.all (verify g191 db191) = true } :=
  ⟨ok_c191_32_w.1, by decide +kernel⟩
lemma ok_c191_33 : c191_33.all (verify g191 db191) = true := ok_c191_33_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_34_w : { _u : Unit // c191_34.all (verify g191 db191) = true } :=
  ⟨ok_c191_33_w.1, by decide +kernel⟩
lemma ok_c191_34 : c191_34.all (verify g191 db191) = true := ok_c191_34_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_35_w : { _u : Unit // c191_35.all (verify g191 db191) = true } :=
  ⟨ok_c191_34_w.1, by decide +kernel⟩
lemma ok_c191_35 : c191_35.all (verify g191 db191) = true := ok_c191_35_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_36_w : { _u : Unit // c191_36.all (verify g191 db191) = true } :=
  ⟨ok_c191_35_w.1, by decide +kernel⟩
lemma ok_c191_36 : c191_36.all (verify g191 db191) = true := ok_c191_36_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_37_w : { _u : Unit // c191_37.all (verify g191 db191) = true } :=
  ⟨ok_c191_36_w.1, by decide +kernel⟩
lemma ok_c191_37 : c191_37.all (verify g191 db191) = true := ok_c191_37_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_38_w : { _u : Unit // c191_38.all (verify g191 db191) = true } :=
  ⟨ok_c191_37_w.1, by decide +kernel⟩
lemma ok_c191_38 : c191_38.all (verify g191 db191) = true := ok_c191_38_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_39_w : { _u : Unit // c191_39.all (verify g191 db191) = true } :=
  ⟨ok_c191_38_w.1, by decide +kernel⟩
lemma ok_c191_39 : c191_39.all (verify g191 db191) = true := ok_c191_39_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_40_w : { _u : Unit // c191_40.all (verify g191 db191) = true } :=
  ⟨ok_c191_39_w.1, by decide +kernel⟩
lemma ok_c191_40 : c191_40.all (verify g191 db191) = true := ok_c191_40_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_41_w : { _u : Unit // c191_41.all (verify g191 db191) = true } :=
  ⟨ok_c191_40_w.1, by decide +kernel⟩
lemma ok_c191_41 : c191_41.all (verify g191 db191) = true := ok_c191_41_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_42_w : { _u : Unit // c191_42.all (verify g191 db191) = true } :=
  ⟨ok_c191_41_w.1, by decide +kernel⟩
lemma ok_c191_42 : c191_42.all (verify g191 db191) = true := ok_c191_42_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_43_w : { _u : Unit // c191_43.all (verify g191 db191) = true } :=
  ⟨ok_c191_42_w.1, by decide +kernel⟩
lemma ok_c191_43 : c191_43.all (verify g191 db191) = true := ok_c191_43_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_44_w : { _u : Unit // c191_44.all (verify g191 db191) = true } :=
  ⟨ok_c191_43_w.1, by decide +kernel⟩
lemma ok_c191_44 : c191_44.all (verify g191 db191) = true := ok_c191_44_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_45_w : { _u : Unit // c191_45.all (verify g191 db191) = true } :=
  ⟨ok_c191_44_w.1, by decide +kernel⟩
lemma ok_c191_45 : c191_45.all (verify g191 db191) = true := ok_c191_45_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_46_w : { _u : Unit // c191_46.all (verify g191 db191) = true } :=
  ⟨ok_c191_45_w.1, by decide +kernel⟩
lemma ok_c191_46 : c191_46.all (verify g191 db191) = true := ok_c191_46_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_47_w : { _u : Unit // c191_47.all (verify g191 db191) = true } :=
  ⟨ok_c191_46_w.1, by decide +kernel⟩
lemma ok_c191_47 : c191_47.all (verify g191 db191) = true := ok_c191_47_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_48_w : { _u : Unit // c191_48.all (verify g191 db191) = true } :=
  ⟨ok_c191_47_w.1, by decide +kernel⟩
lemma ok_c191_48 : c191_48.all (verify g191 db191) = true := ok_c191_48_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_49_w : { _u : Unit // c191_49.all (verify g191 db191) = true } :=
  ⟨ok_c191_48_w.1, by decide +kernel⟩
lemma ok_c191_49 : c191_49.all (verify g191 db191) = true := ok_c191_49_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_50_w : { _u : Unit // c191_50.all (verify g191 db191) = true } :=
  ⟨ok_c191_49_w.1, by decide +kernel⟩
lemma ok_c191_50 : c191_50.all (verify g191 db191) = true := ok_c191_50_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_51_w : { _u : Unit // c191_51.all (verify g191 db191) = true } :=
  ⟨ok_c191_50_w.1, by decide +kernel⟩
lemma ok_c191_51 : c191_51.all (verify g191 db191) = true := ok_c191_51_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_52_w : { _u : Unit // c191_52.all (verify g191 db191) = true } :=
  ⟨ok_c191_51_w.1, by decide +kernel⟩
lemma ok_c191_52 : c191_52.all (verify g191 db191) = true := ok_c191_52_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_53_w : { _u : Unit // c191_53.all (verify g191 db191) = true } :=
  ⟨ok_c191_52_w.1, by decide +kernel⟩
lemma ok_c191_53 : c191_53.all (verify g191 db191) = true := ok_c191_53_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_54_w : { _u : Unit // c191_54.all (verify g191 db191) = true } :=
  ⟨ok_c191_53_w.1, by decide +kernel⟩
lemma ok_c191_54 : c191_54.all (verify g191 db191) = true := ok_c191_54_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_55_w : { _u : Unit // c191_55.all (verify g191 db191) = true } :=
  ⟨ok_c191_54_w.1, by decide +kernel⟩
lemma ok_c191_55 : c191_55.all (verify g191 db191) = true := ok_c191_55_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_56_w : { _u : Unit // c191_56.all (verify g191 db191) = true } :=
  ⟨ok_c191_55_w.1, by decide +kernel⟩
lemma ok_c191_56 : c191_56.all (verify g191 db191) = true := ok_c191_56_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_57_w : { _u : Unit // c191_57.all (verify g191 db191) = true } :=
  ⟨ok_c191_56_w.1, by decide +kernel⟩
lemma ok_c191_57 : c191_57.all (verify g191 db191) = true := ok_c191_57_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_58_w : { _u : Unit // c191_58.all (verify g191 db191) = true } :=
  ⟨ok_c191_57_w.1, by decide +kernel⟩
lemma ok_c191_58 : c191_58.all (verify g191 db191) = true := ok_c191_58_w.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def ok_c191_59_w : { _u : Unit // c191_59.all (verify g191 db191) = true } :=
  ⟨ok_c191_58_w.1, by decide +kernel⟩
lemma ok_c191_59 : c191_59.all (verify g191 db191) = true := ok_c191_59_w.2

theorem allEntries137 : entries137.all (verify g137 db137) = true := by
 simp only [entries137,List.all_append,ok_c137_0,Bool.and_self]

theorem checked137 (j : Nat) (hj : j < db137.size) : verify g137 db137 (db137[j]?.getD default) = true := checkedList entries137 allEntries137 j hj
theorem allEntries146 : entries146.all (verify g146 db146) = true := by
 simp only [entries146,List.all_append,ok_c146_0,Bool.and_self]

theorem checked146 (j : Nat) (hj : j < db146.size) : verify g146 db146 (db146[j]?.getD default) = true := checkedList entries146 allEntries146 j hj
theorem allEntries164 : entries164.all (verify g164 db164) = true := by
 simp only [entries164,List.all_append,ok_c164_0,Bool.and_self]

theorem checked164 (j : Nat) (hj : j < db164.size) : verify g164 db164 (db164[j]?.getD default) = true := checkedList entries164 allEntries164 j hj
theorem checked139 (j : Nat) (hj : j < db139.size) : verify g139 db139 (db139[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked141 (j : Nat) (hj : j < db141.size) : verify g141 db141 (db141[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked147 (j : Nat) (hj : j < db147.size) : verify g147 db147 (db147[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked150 (j : Nat) (hj : j < db150.size) : verify g150 db150 (db150[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked153 (j : Nat) (hj : j < db153.size) : verify g153 db153 (db153[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked154 (j : Nat) (hj : j < db154.size) : verify g154 db154 (db154[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked165 (j : Nat) (hj : j < db165.size) : verify g165 db165 (db165[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked166 (j : Nat) (hj : j < db166.size) : verify g166 db166 (db166[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked169 (j : Nat) (hj : j < db169.size) : verify g169 db169 (db169[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked172 (j : Nat) (hj : j < db172.size) : verify g172 db172 (db172[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked178 (j : Nat) (hj : j < db178.size) : verify g178 db178 (db178[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked180 (j : Nat) (hj : j < db180.size) : verify g180 db180 (db180[j]?.getD default) = true := by change j < 0 at hj; omega
theorem allEntries155 : entries155.all (verify g155 db155) = true := by
 simp only [entries155,List.all_append,ok_c155_0,ok_c155_1,ok_c155_2,Bool.and_self]

theorem checked155 (j : Nat) (hj : j < db155.size) : verify g155 db155 (db155[j]?.getD default) = true := checkedList entries155 allEntries155 j hj
theorem checked171 (j : Nat) (hj : j < db171.size) : verify g171 db171 (db171[j]?.getD default) = true := by change j < 0 at hj; omega
theorem allEntries173 : entries173.all (verify g173 db173) = true := by
 simp only [entries173,List.all_append,ok_c173_0,ok_c173_1,ok_c173_2,Bool.and_self]

theorem checked173 (j : Nat) (hj : j < db173.size) : verify g173 db173 (db173[j]?.getD default) = true := checkedList entries173 allEntries173 j hj
theorem checked179 (j : Nat) (hj : j < db179.size) : verify g179 db179 (db179[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked181 (j : Nat) (hj : j < db181.size) : verify g181 db181 (db181[j]?.getD default) = true := by change j < 0 at hj; omega
theorem allEntries182 : entries182.all (verify g182 db182) = true := by
 simp only [entries182,List.all_append,ok_c182_0,ok_c182_1,ok_c182_2,Bool.and_self]

theorem checked182 (j : Nat) (hj : j < db182.size) : verify g182 db182 (db182[j]?.getD default) = true := checkedList entries182 allEntries182 j hj
theorem checked185 (j : Nat) (hj : j < db185.size) : verify g185 db185 (db185[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked186 (j : Nat) (hj : j < db186.size) : verify g186 db186 (db186[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked188 (j : Nat) (hj : j < db188.size) : verify g188 db188 (db188[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked159 (j : Nat) (hj : j < db159.size) : verify g159 db159 (db159[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked175 (j : Nat) (hj : j < db175.size) : verify g175 db175 (db175[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked183 (j : Nat) (hj : j < db183.size) : verify g183 db183 (db183[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked187 (j : Nat) (hj : j < db187.size) : verify g187 db187 (db187[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked189 (j : Nat) (hj : j < db189.size) : verify g189 db189 (db189[j]?.getD default) = true := by change j < 0 at hj; omega
theorem checked190 (j : Nat) (hj : j < db190.size) : verify g190 db190 (db190[j]?.getD default) = true := by change j < 0 at hj; omega
theorem allEntries191 : entries191.all (verify g191 db191) = true := by
 simp only [entries191,List.all_append,ok_c191_0,ok_c191_1,ok_c191_2,ok_c191_3,ok_c191_4,ok_c191_5,ok_c191_6,ok_c191_7,ok_c191_8,ok_c191_9,ok_c191_10,ok_c191_11,ok_c191_12,ok_c191_13,ok_c191_14,ok_c191_15,ok_c191_16,ok_c191_17,ok_c191_18,ok_c191_19,ok_c191_20,ok_c191_21,ok_c191_22,ok_c191_23,ok_c191_24,ok_c191_25,ok_c191_26,ok_c191_27,ok_c191_28,ok_c191_29,ok_c191_30,ok_c191_31,ok_c191_32,ok_c191_33,ok_c191_34,ok_c191_35,ok_c191_36,ok_c191_37,ok_c191_38,ok_c191_39,ok_c191_40,ok_c191_41,ok_c191_42,ok_c191_43,ok_c191_44,ok_c191_45,ok_c191_46,ok_c191_47,ok_c191_48,ok_c191_49,ok_c191_50,ok_c191_51,ok_c191_52,ok_c191_53,ok_c191_54,ok_c191_55,ok_c191_56,ok_c191_57,ok_c191_58,ok_c191_59,Bool.and_self]

theorem checked191 (j : Nat) (hj : j < db191.size) : verify g191 db191 (db191[j]?.getD default) = true := checkedList entries191 allEntries191 j hj
theorem checked255 (j : Nat) (hj : j < db255.size) : verify g255 db255 (db255[j]?.getD default) = true := by change j < 0 at hj; omega
theorem allChecked : AllChecks := by
 intro m hm
 simp only [graphIds,List.mem_cons,List.not_mem_nil,or_false] at hm
 rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · exact checked137
 · exact checked146
 · exact checked164
 · exact checked139
 · exact checked141
 · exact checked147
 · exact checked150
 · exact checked153
 · exact checked154
 · exact checked165
 · exact checked166
 · exact checked169
 · exact checked172
 · exact checked178
 · exact checked180
 · exact checked155
 · exact checked171
 · exact checked173
 · exact checked179
 · exact checked181
 · exact checked182
 · exact checked185
 · exact checked186
 · exact checked188
 · exact checked159
 · exact checked175
 · exact checked183
 · exact checked187
 · exact checked189
 · exact checked190
 · exact checked191
 · exact checked255

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm155_0_w : { _u : Unit // checkPerm g155 [] = true } := ⟨(), by decide +kernel⟩
lemma perm155_0 : checkPerm g155 [] = true := perm155_0_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm155_1_w : { _u : Unit // checkPerm g155 [65] = true } := ⟨perm155_0_w.1, by decide +kernel⟩
lemma perm155_1 : checkPerm g155 [65] = true := perm155_1_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm155_2_w : { _u : Unit // checkPerm g155 [16,67] = true } := ⟨perm155_1_w.1, by decide +kernel⟩
lemma perm155_2 : checkPerm g155 [16,67] = true := perm155_2_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm155_3_w : { _u : Unit // checkPerm g155 [16,48,64] = true } := ⟨perm155_2_w.1, by decide +kernel⟩
lemma perm155_3 : checkPerm g155 [16,48,64] = true := perm155_3_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm155_4_w : { _u : Unit // checkPerm g155 [48] = true } := ⟨perm155_3_w.1, by decide +kernel⟩
lemma perm155_4 : checkPerm g155 [48] = true := perm155_4_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm155_5_w : { _u : Unit // checkPerm g155 [48,65] = true } := ⟨perm155_4_w.1, by decide +kernel⟩
lemma perm155_5 : checkPerm g155 [48,65] = true := perm155_5_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm155_6_w : { _u : Unit // checkPerm g155 [64,16,49] = true } := ⟨perm155_5_w.1, by decide +kernel⟩
lemma perm155_6 : checkPerm g155 [64,16,49] = true := perm155_6_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm155_7_w : { _u : Unit // checkPerm g155 [64,49] = true } := ⟨perm155_6_w.1, by decide +kernel⟩
lemma perm155_7 : checkPerm g155 [64,49] = true := perm155_7_w.2

theorem allPerms155 : g155.plans.all (checkPerm g155) = true := by
 change ([[],[65],[16,67],[16,48,64],[48],[48,65],[64,16,49],[64,49]] : List (List Nat)).all (checkPerm g155) = true
 simp only [List.all_cons,List.all_nil,perm155_0,perm155_1,perm155_2,perm155_3,perm155_4,perm155_5,perm155_6,perm155_7,Bool.and_self]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm173_0_w : { _u : Unit // checkPerm g173 [] = true } := ⟨perm155_7_w.1, by decide +kernel⟩
lemma perm173_0 : checkPerm g173 [] = true := perm173_0_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm173_1_w : { _u : Unit // checkPerm g173 [82] = true } := ⟨perm173_0_w.1, by decide +kernel⟩
lemma perm173_1 : checkPerm g173 [82] = true := perm173_1_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm173_2_w : { _u : Unit // checkPerm g173 [32,83] = true } := ⟨perm173_1_w.1, by decide +kernel⟩
lemma perm173_2 : checkPerm g173 [32,83] = true := perm173_2_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm173_3_w : { _u : Unit // checkPerm g173 [32,48,80] = true } := ⟨perm173_2_w.1, by decide +kernel⟩
lemma perm173_3 : checkPerm g173 [32,48,80] = true := perm173_3_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm173_4_w : { _u : Unit // checkPerm g173 [48] = true } := ⟨perm173_3_w.1, by decide +kernel⟩
lemma perm173_4 : checkPerm g173 [48] = true := perm173_4_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm173_5_w : { _u : Unit // checkPerm g173 [48,82] = true } := ⟨perm173_4_w.1, by decide +kernel⟩
lemma perm173_5 : checkPerm g173 [48,82] = true := perm173_5_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm173_6_w : { _u : Unit // checkPerm g173 [80,32,50] = true } := ⟨perm173_5_w.1, by decide +kernel⟩
lemma perm173_6 : checkPerm g173 [80,32,50] = true := perm173_6_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm173_7_w : { _u : Unit // checkPerm g173 [80,50] = true } := ⟨perm173_6_w.1, by decide +kernel⟩
lemma perm173_7 : checkPerm g173 [80,50] = true := perm173_7_w.2

theorem allPerms173 : g173.plans.all (checkPerm g173) = true := by
 change ([[],[82],[32,83],[32,48,80],[48],[48,82],[80,32,50],[80,50]] : List (List Nat)).all (checkPerm g173) = true
 simp only [List.all_cons,List.all_nil,perm173_0,perm173_1,perm173_2,perm173_3,perm173_4,perm173_5,perm173_6,perm173_7,Bool.and_self]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm182_0_w : { _u : Unit // checkPerm g182 [] = true } := ⟨perm173_7_w.1, by decide +kernel⟩
lemma perm182_0 : checkPerm g182 [] = true := perm182_0_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm182_1_w : { _u : Unit // checkPerm g182 [82] = true } := ⟨perm182_0_w.1, by decide +kernel⟩
lemma perm182_1 : checkPerm g182 [82] = true := perm182_1_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm182_2_w : { _u : Unit // checkPerm g182 [33,84] = true } := ⟨perm182_1_w.1, by decide +kernel⟩
lemma perm182_2 : checkPerm g182 [33,84] = true := perm182_2_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm182_3_w : { _u : Unit // checkPerm g182 [33,65,81] = true } := ⟨perm182_2_w.1, by decide +kernel⟩
lemma perm182_3 : checkPerm g182 [33,65,81] = true := perm182_3_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm182_4_w : { _u : Unit // checkPerm g182 [65] = true } := ⟨perm182_3_w.1, by decide +kernel⟩
lemma perm182_4 : checkPerm g182 [65] = true := perm182_4_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm182_5_w : { _u : Unit // checkPerm g182 [65,82] = true } := ⟨perm182_4_w.1, by decide +kernel⟩
lemma perm182_5 : checkPerm g182 [65,82] = true := perm182_5_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm182_6_w : { _u : Unit // checkPerm g182 [81,33,66] = true } := ⟨perm182_5_w.1, by decide +kernel⟩
lemma perm182_6 : checkPerm g182 [81,33,66] = true := perm182_6_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm182_7_w : { _u : Unit // checkPerm g182 [81,66] = true } := ⟨perm182_6_w.1, by decide +kernel⟩
lemma perm182_7 : checkPerm g182 [81,66] = true := perm182_7_w.2

theorem allPerms182 : g182.plans.all (checkPerm g182) = true := by
 change ([[],[82],[33,84],[33,65,81],[65],[65,82],[81,33,66],[81,66]] : List (List Nat)).all (checkPerm g182) = true
 simp only [List.all_cons,List.all_nil,perm182_0,perm182_1,perm182_2,perm182_3,perm182_4,perm182_5,perm182_6,perm182_7,Bool.and_self]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_0_w : { _u : Unit // checkPerm g191 [] = true } := ⟨perm182_7_w.1, by decide +kernel⟩
lemma perm191_0 : checkPerm g191 [] = true := perm191_0_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_1_w : { _u : Unit // checkPerm g191 [82] = true } := ⟨perm191_0_w.1, by decide +kernel⟩
lemma perm191_1 : checkPerm g191 [82] = true := perm191_1_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_2_w : { _u : Unit // checkPerm g191 [33,84] = true } := ⟨perm191_1_w.1, by decide +kernel⟩
lemma perm191_2 : checkPerm g191 [33,84] = true := perm191_2_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_3_w : { _u : Unit // checkPerm g191 [33,65,81] = true } := ⟨perm191_2_w.1, by decide +kernel⟩
lemma perm191_3 : checkPerm g191 [33,65,81] = true := perm191_3_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_4_w : { _u : Unit // checkPerm g191 [65] = true } := ⟨perm191_3_w.1, by decide +kernel⟩
lemma perm191_4 : checkPerm g191 [65] = true := perm191_4_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_5_w : { _u : Unit // checkPerm g191 [65,82] = true } := ⟨perm191_4_w.1, by decide +kernel⟩
lemma perm191_5 : checkPerm g191 [65,82] = true := perm191_5_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_6_w : { _u : Unit // checkPerm g191 [81,33,66] = true } := ⟨perm191_5_w.1, by decide +kernel⟩
lemma perm191_6 : checkPerm g191 [81,33,66] = true := perm191_6_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_7_w : { _u : Unit // checkPerm g191 [81,66] = true } := ⟨perm191_6_w.1, by decide +kernel⟩
lemma perm191_7 : checkPerm g191 [81,66] = true := perm191_7_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_8_w : { _u : Unit // checkPerm g191 [16,67] = true } := ⟨perm191_7_w.1, by decide +kernel⟩
lemma perm191_8 : checkPerm g191 [16,67] = true := perm191_8_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_9_w : { _u : Unit // checkPerm g191 [16,82,67] = true } := ⟨perm191_8_w.1, by decide +kernel⟩
lemma perm191_9 : checkPerm g191 [16,82,67] = true := perm191_9_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_10_w : { _u : Unit // checkPerm g191 [16,32,67,83] = true } := ⟨perm191_9_w.1, by decide +kernel⟩
lemma perm191_10 : checkPerm g191 [16,32,67,83] = true := perm191_10_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_11_w : { _u : Unit // checkPerm g191 [16,32,48,64,80] = true } := ⟨perm191_10_w.1, by decide +kernel⟩
lemma perm191_11 : checkPerm g191 [16,32,48,64,80] = true := perm191_11_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_12_w : { _u : Unit // checkPerm g191 [16,48,64] = true } := ⟨perm191_11_w.1, by decide +kernel⟩
lemma perm191_12 : checkPerm g191 [16,48,64] = true := perm191_12_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_13_w : { _u : Unit // checkPerm g191 [16,48,82,64] = true } := ⟨perm191_12_w.1, by decide +kernel⟩
lemma perm191_13 : checkPerm g191 [16,48,82,64] = true := perm191_13_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_14_w : { _u : Unit // checkPerm g191 [16,80,32,67,50] = true } := ⟨perm191_13_w.1, by decide +kernel⟩
lemma perm191_14 : checkPerm g191 [16,80,32,67,50] = true := perm191_14_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_15_w : { _u : Unit // checkPerm g191 [16,80,50,66] = true } := ⟨perm191_14_w.1, by decide +kernel⟩
lemma perm191_15 : checkPerm g191 [16,80,50,66] = true := perm191_15_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_16_w : { _u : Unit // checkPerm g191 [32,16,83,67] = true } := ⟨perm191_15_w.1, by decide +kernel⟩
lemma perm191_16 : checkPerm g191 [32,16,83,67] = true := perm191_16_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_17_w : { _u : Unit // checkPerm g191 [32,16,65,83,49] = true } := ⟨perm191_16_w.1, by decide +kernel⟩
lemma perm191_17 : checkPerm g191 [32,16,65,83,49] = true := perm191_17_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_18_w : { _u : Unit // checkPerm g191 [32,83] = true } := ⟨perm191_17_w.1, by decide +kernel⟩
lemma perm191_18 : checkPerm g191 [32,83] = true := perm191_18_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_19_w : { _u : Unit // checkPerm g191 [32,48,80] = true } := ⟨perm191_18_w.1, by decide +kernel⟩
lemma perm191_19 : checkPerm g191 [32,48,80] = true := perm191_19_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_20_w : { _u : Unit // checkPerm g191 [32,49,16,80,64] = true } := ⟨perm191_19_w.1, by decide +kernel⟩
lemma perm191_20 : checkPerm g191 [32,49,16,80,64] = true := perm191_20_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_21_w : { _u : Unit // checkPerm g191 [32,49,64,81] = true } := ⟨perm191_20_w.1, by decide +kernel⟩
lemma perm191_21 : checkPerm g191 [32,49,64,81] = true := perm191_21_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_22_w : { _u : Unit // checkPerm g191 [32,65,83] = true } := ⟨perm191_21_w.1, by decide +kernel⟩
lemma perm191_22 : checkPerm g191 [32,65,83] = true := perm191_22_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_23_w : { _u : Unit // checkPerm g191 [32,65,48,80] = true } := ⟨perm191_22_w.1, by decide +kernel⟩
lemma perm191_23 : checkPerm g191 [32,65,48,80] = true := perm191_23_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_24_w : { _u : Unit // checkPerm g191 [48] = true } := ⟨perm191_23_w.1, by decide +kernel⟩
lemma perm191_24 : checkPerm g191 [48] = true := perm191_24_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_25_w : { _u : Unit // checkPerm g191 [48,82] = true } := ⟨perm191_24_w.1, by decide +kernel⟩
lemma perm191_25 : checkPerm g191 [48,82] = true := perm191_25_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_26_w : { _u : Unit // checkPerm g191 [48,33,84] = true } := ⟨perm191_25_w.1, by decide +kernel⟩
lemma perm191_26 : checkPerm g191 [48,33,84] = true := perm191_26_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_27_w : { _u : Unit // checkPerm g191 [48,33,65,81] = true } := ⟨perm191_26_w.1, by decide +kernel⟩
lemma perm191_27 : checkPerm g191 [48,33,65,81] = true := perm191_27_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_28_w : { _u : Unit // checkPerm g191 [48,65] = true } := ⟨perm191_27_w.1, by decide +kernel⟩
lemma perm191_28 : checkPerm g191 [48,65] = true := perm191_28_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_29_w : { _u : Unit // checkPerm g191 [48,65,82] = true } := ⟨perm191_28_w.1, by decide +kernel⟩
lemma perm191_29 : checkPerm g191 [48,65,82] = true := perm191_29_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_30_w : { _u : Unit // checkPerm g191 [48,81,33,66] = true } := ⟨perm191_29_w.1, by decide +kernel⟩
lemma perm191_30 : checkPerm g191 [48,81,33,66] = true := perm191_30_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_31_w : { _u : Unit // checkPerm g191 [48,81,66] = true } := ⟨perm191_30_w.1, by decide +kernel⟩
lemma perm191_31 : checkPerm g191 [48,81,66] = true := perm191_31_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_32_w : { _u : Unit // checkPerm g191 [64,16,49] = true } := ⟨perm191_31_w.1, by decide +kernel⟩
lemma perm191_32 : checkPerm g191 [64,16,49] = true := perm191_32_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_33_w : { _u : Unit // checkPerm g191 [64,16,82,49] = true } := ⟨perm191_32_w.1, by decide +kernel⟩
lemma perm191_33 : checkPerm g191 [64,16,82,49] = true := perm191_33_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_34_w : { _u : Unit // checkPerm g191 [64,33,16,49,83] = true } := ⟨perm191_33_w.1, by decide +kernel⟩
lemma perm191_34 : checkPerm g191 [64,33,16,49,83] = true := perm191_34_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_35_w : { _u : Unit // checkPerm g191 [64,33,49,80] = true } := ⟨perm191_34_w.1, by decide +kernel⟩
lemma perm191_35 : checkPerm g191 [64,33,49,80] = true := perm191_35_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_36_w : { _u : Unit // checkPerm g191 [64,49] = true } := ⟨perm191_35_w.1, by decide +kernel⟩
lemma perm191_36 : checkPerm g191 [64,49] = true := perm191_36_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_37_w : { _u : Unit // checkPerm g191 [64,49,82] = true } := ⟨perm191_36_w.1, by decide +kernel⟩
lemma perm191_37 : checkPerm g191 [64,49,82] = true := perm191_37_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_38_w : { _u : Unit // checkPerm g191 [64,81,32,49] = true } := ⟨perm191_37_w.1, by decide +kernel⟩
lemma perm191_38 : checkPerm g191 [64,81,32,49] = true := perm191_38_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_39_w : { _u : Unit // checkPerm g191 [64,81,50,33,32] = true } := ⟨perm191_38_w.1, by decide +kernel⟩
lemma perm191_39 : checkPerm g191 [64,81,50,33,32] = true := perm191_39_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_40_w : { _u : Unit // checkPerm g191 [80,16,33,50,67] = true } := ⟨perm191_39_w.1, by decide +kernel⟩
lemma perm191_40 : checkPerm g191 [80,16,33,50,67] = true := perm191_40_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_41_w : { _u : Unit // checkPerm g191 [80,16,66,50] = true } := ⟨perm191_40_w.1, by decide +kernel⟩
lemma perm191_41 : checkPerm g191 [80,16,66,50] = true := perm191_41_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_42_w : { _u : Unit // checkPerm g191 [80,32,50] = true } := ⟨perm191_41_w.1, by decide +kernel⟩
lemma perm191_42 : checkPerm g191 [80,32,50] = true := perm191_42_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_43_w : { _u : Unit // checkPerm g191 [80,50] = true } := ⟨perm191_42_w.1, by decide +kernel⟩
lemma perm191_43 : checkPerm g191 [80,50] = true := perm191_43_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_44_w : { _u : Unit // checkPerm g191 [80,49,33,64] = true } := ⟨perm191_43_w.1, by decide +kernel⟩
lemma perm191_44 : checkPerm g191 [80,49,33,64] = true := perm191_44_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_45_w : { _u : Unit // checkPerm g191 [80,49,66,33,16] = true } := ⟨perm191_44_w.1, by decide +kernel⟩
lemma perm191_45 : checkPerm g191 [80,49,66,33,16] = true := perm191_45_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_46_w : { _u : Unit // checkPerm g191 [80,65,32,50] = true } := ⟨perm191_45_w.1, by decide +kernel⟩
lemma perm191_46 : checkPerm g191 [80,65,32,50] = true := perm191_46_w.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
noncomputable def perm191_47_w : { _u : Unit // checkPerm g191 [80,65,50] = true } := ⟨perm191_46_w.1, by decide +kernel⟩
lemma perm191_47 : checkPerm g191 [80,65,50] = true := perm191_47_w.2

theorem allPerms191 : g191.plans.all (checkPerm g191) = true := by
 change ([[],[82],[33,84],[33,65,81],[65],[65,82],[81,33,66],[81,66],[16,67],[16,82,67],[16,32,67,83],[16,32,48,64,80],[16,48,64],[16,48,82,64],[16,80,32,67,50],[16,80,50,66],[32,16,83,67],[32,16,65,83,49],[32,83],[32,48,80],[32,49,16,80,64],[32,49,64,81],[32,65,83],[32,65,48,80],[48],[48,82],[48,33,84],[48,33,65,81],[48,65],[48,65,82],[48,81,33,66],[48,81,66],[64,16,49],[64,16,82,49],[64,33,16,49,83],[64,33,49,80],[64,49],[64,49,82],[64,81,32,49],[64,81,50,33,32],[80,16,33,50,67],[80,16,66,50],[80,32,50],[80,50],[80,49,33,64],[80,49,66,33,16],[80,65,32,50],[80,65,50]] : List (List Nat)).all (checkPerm g191) = true
 simp only [List.all_cons,List.all_nil,perm191_0,perm191_1,perm191_2,perm191_3,perm191_4,perm191_5,perm191_6,perm191_7,perm191_8,perm191_9,perm191_10,perm191_11,perm191_12,perm191_13,perm191_14,perm191_15,perm191_16,perm191_17,perm191_18,perm191_19,perm191_20,perm191_21,perm191_22,perm191_23,perm191_24,perm191_25,perm191_26,perm191_27,perm191_28,perm191_29,perm191_30,perm191_31,perm191_32,perm191_33,perm191_34,perm191_35,perm191_36,perm191_37,perm191_38,perm191_39,perm191_40,perm191_41,perm191_42,perm191_43,perm191_44,perm191_45,perm191_46,perm191_47,Bool.and_self]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound137 (all : AllChecks) : Lower true (rootsOf 137) (targetOf 137) 4 := by
 have good137 : Good g137 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ ([] : List (Sig × Nat)) at hs
    simp at hs
 have imp137 : Impossible true (targetOf 137) 3 (rootsOf 137).toFinset := by
  have h := forestSound good137 db137 (all 137 (by decide +kernel)) 0 (by decide +kernel)
  change Impossible true (targetOf 137) 3 (stateOf g137 (db137[0]?.getD default)).toFinset at h
  have home : stateOf g137 (db137[0]?.getD default) = rootsOf 137 := by decide +kernel
  simpa only [home] using h
 have low137 : Lower true (rootsOf 137) (targetOf 137) 4 := lowerFrom [(inputs.getD 0 zero,8,9),(inputs.getD 3 zero,1,9),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp137
 exact low137

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound146 (all : AllChecks) : Lower true (rootsOf 146) (targetOf 146) 4 := by
 have good146 : Good g146 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ ([] : List (Sig × Nat)) at hs
    simp at hs
 have imp146 : Impossible true (targetOf 146) 3 (rootsOf 146).toFinset := by
  have h := forestSound good146 db146 (all 146 (by decide +kernel)) 0 (by decide +kernel)
  change Impossible true (targetOf 146) 3 (stateOf g146 (db146[0]?.getD default)).toFinset at h
  have home : stateOf g146 (db146[0]?.getD default) = rootsOf 146 := by decide +kernel
  simpa only [home] using h
 have low146 : Lower true (rootsOf 146) (targetOf 146) 4 := lowerFrom [(inputs.getD 1 zero,16,18),(inputs.getD 4 zero,2,18),(inputs.getD 7 zero,2,130)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp146
 exact low146

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound164 (all : AllChecks) : Lower true (rootsOf 164) (targetOf 164) 4 := by
 have good164 : Good g164 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ ([] : List (Sig × Nat)) at hs
    simp at hs
 have imp164 : Impossible true (targetOf 164) 3 (rootsOf 164).toFinset := by
  have h := forestSound good164 db164 (all 164 (by decide +kernel)) 0 (by decide +kernel)
  change Impossible true (targetOf 164) 3 (stateOf g164 (db164[0]?.getD default)).toFinset at h
  have home : stateOf g164 (db164[0]?.getD default) = rootsOf 164 := by decide +kernel
  simpa only [home] using h
 have low164 : Lower true (rootsOf 164) (targetOf 164) 4 := lowerFrom [(inputs.getD 2 zero,32,36),(inputs.getD 5 zero,4,36),(inputs.getD 7 zero,4,132)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp164
 exact low164

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound139 (all : AllChecks) : Lower true (rootsOf 139) (targetOf 139) 5 := by
 have good139 : Good g139 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 139 118 0,4)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 118 0) (base:=rootsOf 137) (G:=targetOf 137)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound137 all)
 have imp139 : Impossible true (targetOf 139) 4 (rootsOf 139).toFinset := verifiedCut good139 (cap:=4) (cs:=[]) (ch:=rootsOf 139) (code:=1) (by decide +kernel) (by decide +kernel)
 have low139 : Lower true (rootsOf 139) (targetOf 139) 5 := lowerFrom [(inputs.getD 0 zero,8,9),(inputs.getD 1 zero,128,130),(inputs.getD 3 zero,1,9),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp139
 exact low139

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound141 (all : AllChecks) : Lower true (rootsOf 141) (targetOf 141) 5 := by
 have good141 : Good g141 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 141 118 0,4)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 118 0) (base:=rootsOf 137) (G:=targetOf 137)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound137 all)
 have imp141 : Impossible true (targetOf 141) 4 (rootsOf 141).toFinset := verifiedCut good141 (cap:=4) (cs:=[]) (ch:=rootsOf 141) (code:=1) (by decide +kernel) (by decide +kernel)
 have low141 : Lower true (rootsOf 141) (targetOf 141) 5 := lowerFrom [(inputs.getD 0 zero,8,9),(inputs.getD 2 zero,128,132),(inputs.getD 3 zero,1,9),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp141
 exact low141

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound147 (all : AllChecks) : Lower true (rootsOf 147) (targetOf 147) 5 := by
 have good147 : Good g147 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 147 109 0,4)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 109 0) (base:=rootsOf 146) (G:=targetOf 146)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound146 all)
 have imp147 : Impossible true (targetOf 147) 4 (rootsOf 147).toFinset := verifiedCut good147 (cap:=4) (cs:=[]) (ch:=rootsOf 147) (code:=1) (by decide +kernel) (by decide +kernel)
 have low147 : Lower true (rootsOf 147) (targetOf 147) 5 := lowerFrom [(inputs.getD 0 zero,128,129),(inputs.getD 1 zero,16,18),(inputs.getD 4 zero,2,18),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp147
 exact low147

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound150 (all : AllChecks) : Lower true (rootsOf 150) (targetOf 150) 5 := by
 have good150 : Good g150 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 150 109 0,4)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 109 0) (base:=rootsOf 146) (G:=targetOf 146)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound146 all)
 have imp150 : Impossible true (targetOf 150) 4 (rootsOf 150).toFinset := verifiedCut good150 (cap:=4) (cs:=[]) (ch:=rootsOf 150) (code:=1) (by decide +kernel) (by decide +kernel)
 have low150 : Lower true (rootsOf 150) (targetOf 150) 5 := lowerFrom [(inputs.getD 1 zero,16,18),(inputs.getD 2 zero,128,132),(inputs.getD 4 zero,2,18),(inputs.getD 7 zero,2,130)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp150
 exact low150

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound153 (all : AllChecks) : Lower true (rootsOf 153) (targetOf 153) 5 := by
 have good153 : Good g153 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 153 118 0,4)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 118 0) (base:=rootsOf 137) (G:=targetOf 137)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound137 all)
 have imp153 : Impossible true (targetOf 153) 4 (rootsOf 153).toFinset := verifiedCut good153 (cap:=4) (cs:=[]) (ch:=rootsOf 153) (code:=1) (by decide +kernel) (by decide +kernel)
 have low153 : Lower true (rootsOf 153) (targetOf 153) 5 := lowerFrom [(inputs.getD 0 zero,8,9),(inputs.getD 3 zero,1,9),(inputs.getD 4 zero,128,144),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp153
 exact low153

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound154 (all : AllChecks) : Lower true (rootsOf 154) (targetOf 154) 5 := by
 have good154 : Good g154 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 154 109 0,4)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 109 0) (base:=rootsOf 146) (G:=targetOf 146)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound146 all)
 have imp154 : Impossible true (targetOf 154) 4 (rootsOf 154).toFinset := verifiedCut good154 (cap:=4) (cs:=[]) (ch:=rootsOf 154) (code:=1) (by decide +kernel) (by decide +kernel)
 have low154 : Lower true (rootsOf 154) (targetOf 154) 5 := lowerFrom [(inputs.getD 1 zero,16,18),(inputs.getD 3 zero,128,136),(inputs.getD 4 zero,2,18),(inputs.getD 7 zero,2,130)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp154
 exact low154

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound165 (all : AllChecks) : Lower true (rootsOf 165) (targetOf 165) 5 := by
 have good165 : Good g165 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 165 91 0,4)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 91 0) (base:=rootsOf 164) (G:=targetOf 164)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound164 all)
 have imp165 : Impossible true (targetOf 165) 4 (rootsOf 165).toFinset := verifiedCut good165 (cap:=4) (cs:=[]) (ch:=rootsOf 165) (code:=1) (by decide +kernel) (by decide +kernel)
 have low165 : Lower true (rootsOf 165) (targetOf 165) 5 := lowerFrom [(inputs.getD 0 zero,128,129),(inputs.getD 2 zero,32,36),(inputs.getD 5 zero,4,36),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp165
 exact low165

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound166 (all : AllChecks) : Lower true (rootsOf 166) (targetOf 166) 5 := by
 have good166 : Good g166 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 166 91 0,4)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 91 0) (base:=rootsOf 164) (G:=targetOf 164)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound164 all)
 have imp166 : Impossible true (targetOf 166) 4 (rootsOf 166).toFinset := verifiedCut good166 (cap:=4) (cs:=[]) (ch:=rootsOf 166) (code:=1) (by decide +kernel) (by decide +kernel)
 have low166 : Lower true (rootsOf 166) (targetOf 166) 5 := lowerFrom [(inputs.getD 1 zero,128,130),(inputs.getD 2 zero,32,36),(inputs.getD 5 zero,4,36),(inputs.getD 7 zero,2,130)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp166
 exact low166

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound169 (all : AllChecks) : Lower true (rootsOf 169) (targetOf 169) 5 := by
 have good169 : Good g169 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 169 118 0,4)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 118 0) (base:=rootsOf 137) (G:=targetOf 137)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound137 all)
 have imp169 : Impossible true (targetOf 169) 4 (rootsOf 169).toFinset := verifiedCut good169 (cap:=4) (cs:=[]) (ch:=rootsOf 169) (code:=1) (by decide +kernel) (by decide +kernel)
 have low169 : Lower true (rootsOf 169) (targetOf 169) 5 := lowerFrom [(inputs.getD 0 zero,8,9),(inputs.getD 3 zero,1,9),(inputs.getD 5 zero,128,160),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp169
 exact low169

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound172 (all : AllChecks) : Lower true (rootsOf 172) (targetOf 172) 5 := by
 have good172 : Good g172 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 172 91 0,4)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 91 0) (base:=rootsOf 164) (G:=targetOf 164)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound164 all)
 have imp172 : Impossible true (targetOf 172) 4 (rootsOf 172).toFinset := verifiedCut good172 (cap:=4) (cs:=[]) (ch:=rootsOf 172) (code:=1) (by decide +kernel) (by decide +kernel)
 have low172 : Lower true (rootsOf 172) (targetOf 172) 5 := lowerFrom [(inputs.getD 2 zero,32,36),(inputs.getD 3 zero,128,136),(inputs.getD 5 zero,4,36),(inputs.getD 7 zero,4,132)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp172
 exact low172

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound178 (all : AllChecks) : Lower true (rootsOf 178) (targetOf 178) 5 := by
 have good178 : Good g178 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 178 109 0,4)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 109 0) (base:=rootsOf 146) (G:=targetOf 146)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound146 all)
 have imp178 : Impossible true (targetOf 178) 4 (rootsOf 178).toFinset := verifiedCut good178 (cap:=4) (cs:=[]) (ch:=rootsOf 178) (code:=1) (by decide +kernel) (by decide +kernel)
 have low178 : Lower true (rootsOf 178) (targetOf 178) 5 := lowerFrom [(inputs.getD 1 zero,16,18),(inputs.getD 4 zero,2,18),(inputs.getD 5 zero,128,160),(inputs.getD 7 zero,2,130)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp178
 exact low178

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound180 (all : AllChecks) : Lower true (rootsOf 180) (targetOf 180) 5 := by
 have good180 : Good g180 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 180 91 0,4)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 91 0) (base:=rootsOf 164) (G:=targetOf 164)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound164 all)
 have imp180 : Impossible true (targetOf 180) 4 (rootsOf 180).toFinset := verifiedCut good180 (cap:=4) (cs:=[]) (ch:=rootsOf 180) (code:=1) (by decide +kernel) (by decide +kernel)
 have low180 : Lower true (rootsOf 180) (targetOf 180) 5 := lowerFrom [(inputs.getD 2 zero,32,36),(inputs.getD 4 zero,128,144),(inputs.getD 5 zero,4,36),(inputs.getD 7 zero,4,132)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp180
 exact low180

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound155 (all : AllChecks) : Lower true (rootsOf 155) (targetOf 155) 8 := by
 have good155 : Good g155 := by
  refine ⟨?_,?_,checkedPerms allPerms155⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 155 108 0,5),(domainOf 155 102 0,5),(domainOf 155 101 0,5),(domainOf 155 116 0,5),(domainOf 155 118 0,4),(domainOf 155 109 0,4)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact slice_correct (ms:=fixRows 108 0) (base:=rootsOf 147) (G:=targetOf 147)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound147 all)
    · exact slice_correct (ms:=fixRows 102 0) (base:=rootsOf 153) (G:=targetOf 153)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound153 all)
    · exact slice_correct (ms:=fixRows 101 0) (base:=rootsOf 154) (G:=targetOf 154)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound154 all)
    · exact slice_correct (ms:=fixRows 116 0) (base:=rootsOf 139) (G:=targetOf 139)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound139 all)
    · exact slice_correct (ms:=fixRows 118 0) (base:=rootsOf 137) (G:=targetOf 137)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound137 all)
    · exact slice_correct (ms:=fixRows 109 0) (base:=rootsOf 146) (G:=targetOf 146)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound146 all)
 have imp155 : Impossible true (targetOf 155) 7 (rootsOf 155).toFinset := by
  have h := forestSound good155 db155 (all 155 (by decide +kernel)) 16 (by decide +kernel)
  change Impossible true (targetOf 155) 7 (stateOf g155 (db155[16]?.getD default)).toFinset at h
  have home : stateOf g155 (db155[16]?.getD default) = rootsOf 155 := by decide +kernel
  simpa only [home] using h
 have low155 : Lower true (rootsOf 155) (targetOf 155) 8 := lowerFrom [(inputs.getD 0 zero,8,9),(inputs.getD 1 zero,16,18),(inputs.getD 3 zero,1,9),(inputs.getD 4 zero,2,18),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp155
 exact low155

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound171 (all : AllChecks) : Lower true (rootsOf 171) (targetOf 171) 6 := by
 have good171 : Good g171 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 171 116 0,5)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 116 0) (base:=rootsOf 139) (G:=targetOf 139)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound139 all)
 have imp171 : Impossible true (targetOf 171) 5 (rootsOf 171).toFinset := verifiedCut good171 (cap:=5) (cs:=[]) (ch:=rootsOf 171) (code:=1) (by decide +kernel) (by decide +kernel)
 have low171 : Lower true (rootsOf 171) (targetOf 171) 6 := lowerFrom [(inputs.getD 0 zero,8,9),(inputs.getD 1 zero,128,130),(inputs.getD 3 zero,1,9),(inputs.getD 5 zero,128,160),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp171
 exact low171

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound173 (all : AllChecks) : Lower true (rootsOf 173) (targetOf 173) 8 := by
 have good173 : Good g173 := by
  refine ⟨?_,?_,checkedPerms allPerms173⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 173 90 0,5),(domainOf 173 86 0,5),(domainOf 173 83 0,5),(domainOf 173 114 0,5),(domainOf 173 118 0,4),(domainOf 173 91 0,4)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact slice_correct (ms:=fixRows 90 0) (base:=rootsOf 165) (G:=targetOf 165)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound165 all)
    · exact slice_correct (ms:=fixRows 86 0) (base:=rootsOf 169) (G:=targetOf 169)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound169 all)
    · exact slice_correct (ms:=fixRows 83 0) (base:=rootsOf 172) (G:=targetOf 172)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound172 all)
    · exact slice_correct (ms:=fixRows 114 0) (base:=rootsOf 141) (G:=targetOf 141)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound141 all)
    · exact slice_correct (ms:=fixRows 118 0) (base:=rootsOf 137) (G:=targetOf 137)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound137 all)
    · exact slice_correct (ms:=fixRows 91 0) (base:=rootsOf 164) (G:=targetOf 164)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound164 all)
 have imp173 : Impossible true (targetOf 173) 7 (rootsOf 173).toFinset := by
  have h := forestSound good173 db173 (all 173 (by decide +kernel)) 16 (by decide +kernel)
  change Impossible true (targetOf 173) 7 (stateOf g173 (db173[16]?.getD default)).toFinset at h
  have home : stateOf g173 (db173[16]?.getD default) = rootsOf 173 := by decide +kernel
  simpa only [home] using h
 have low173 : Lower true (rootsOf 173) (targetOf 173) 8 := lowerFrom [(inputs.getD 0 zero,8,9),(inputs.getD 2 zero,32,36),(inputs.getD 3 zero,1,9),(inputs.getD 5 zero,4,36),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp173
 exact low173

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound179 (all : AllChecks) : Lower true (rootsOf 179) (targetOf 179) 6 := by
 have good179 : Good g179 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 179 108 0,5)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 108 0) (base:=rootsOf 147) (G:=targetOf 147)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound147 all)
 have imp179 : Impossible true (targetOf 179) 5 (rootsOf 179).toFinset := verifiedCut good179 (cap:=5) (cs:=[]) (ch:=rootsOf 179) (code:=1) (by decide +kernel) (by decide +kernel)
 have low179 : Lower true (rootsOf 179) (targetOf 179) 6 := lowerFrom [(inputs.getD 0 zero,128,129),(inputs.getD 1 zero,16,18),(inputs.getD 4 zero,2,18),(inputs.getD 5 zero,128,160),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp179
 exact low179

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound181 (all : AllChecks) : Lower true (rootsOf 181) (targetOf 181) 6 := by
 have good181 : Good g181 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 181 90 0,5)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 90 0) (base:=rootsOf 165) (G:=targetOf 165)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound165 all)
 have imp181 : Impossible true (targetOf 181) 5 (rootsOf 181).toFinset := verifiedCut good181 (cap:=5) (cs:=[]) (ch:=rootsOf 181) (code:=1) (by decide +kernel) (by decide +kernel)
 have low181 : Lower true (rootsOf 181) (targetOf 181) 6 := lowerFrom [(inputs.getD 0 zero,128,129),(inputs.getD 2 zero,32,36),(inputs.getD 4 zero,128,144),(inputs.getD 5 zero,4,36),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp181
 exact low181

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound182 (all : AllChecks) : Lower true (rootsOf 182) (targetOf 182) 8 := by
 have good182 : Good g182 := by
  refine ⟨?_,?_,checkedPerms allPerms182⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 182 89 0,5),(domainOf 182 77 0,5),(domainOf 182 75 0,5),(domainOf 182 105 0,5),(domainOf 182 109 0,4),(domainOf 182 91 0,4)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact slice_correct (ms:=fixRows 89 0) (base:=rootsOf 166) (G:=targetOf 166)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound166 all)
    · exact slice_correct (ms:=fixRows 77 0) (base:=rootsOf 178) (G:=targetOf 178)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound178 all)
    · exact slice_correct (ms:=fixRows 75 0) (base:=rootsOf 180) (G:=targetOf 180)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound180 all)
    · exact slice_correct (ms:=fixRows 105 0) (base:=rootsOf 150) (G:=targetOf 150)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound150 all)
    · exact slice_correct (ms:=fixRows 109 0) (base:=rootsOf 146) (G:=targetOf 146)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound146 all)
    · exact slice_correct (ms:=fixRows 91 0) (base:=rootsOf 164) (G:=targetOf 164)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound164 all)
 have imp182 : Impossible true (targetOf 182) 7 (rootsOf 182).toFinset := by
  have h := forestSound good182 db182 (all 182 (by decide +kernel)) 16 (by decide +kernel)
  change Impossible true (targetOf 182) 7 (stateOf g182 (db182[16]?.getD default)).toFinset at h
  have home : stateOf g182 (db182[16]?.getD default) = rootsOf 182 := by decide +kernel
  simpa only [home] using h
 have low182 : Lower true (rootsOf 182) (targetOf 182) 8 := lowerFrom [(inputs.getD 1 zero,16,18),(inputs.getD 2 zero,32,36),(inputs.getD 4 zero,2,18),(inputs.getD 5 zero,4,36),(inputs.getD 7 zero,2,130)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp182
 exact low182

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound185 (all : AllChecks) : Lower true (rootsOf 185) (targetOf 185) 6 := by
 have good185 : Good g185 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 185 102 0,5)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 102 0) (base:=rootsOf 153) (G:=targetOf 153)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound153 all)
 have imp185 : Impossible true (targetOf 185) 5 (rootsOf 185).toFinset := verifiedCut good185 (cap:=5) (cs:=[]) (ch:=rootsOf 185) (code:=1) (by decide +kernel) (by decide +kernel)
 have low185 : Lower true (rootsOf 185) (targetOf 185) 6 := lowerFrom [(inputs.getD 0 zero,8,9),(inputs.getD 3 zero,1,9),(inputs.getD 4 zero,128,144),(inputs.getD 5 zero,128,160),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp185
 exact low185

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound186 (all : AllChecks) : Lower true (rootsOf 186) (targetOf 186) 6 := by
 have good186 : Good g186 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 186 101 0,5)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 101 0) (base:=rootsOf 154) (G:=targetOf 154)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound154 all)
 have imp186 : Impossible true (targetOf 186) 5 (rootsOf 186).toFinset := verifiedCut good186 (cap:=5) (cs:=[]) (ch:=rootsOf 186) (code:=1) (by decide +kernel) (by decide +kernel)
 have low186 : Lower true (rootsOf 186) (targetOf 186) 6 := lowerFrom [(inputs.getD 1 zero,16,18),(inputs.getD 3 zero,128,136),(inputs.getD 4 zero,2,18),(inputs.getD 5 zero,128,160),(inputs.getD 7 zero,2,130)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp186
 exact low186

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound188 (all : AllChecks) : Lower true (rootsOf 188) (targetOf 188) 6 := by
 have good188 : Good g188 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 188 83 0,5)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 83 0) (base:=rootsOf 172) (G:=targetOf 172)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound172 all)
 have imp188 : Impossible true (targetOf 188) 5 (rootsOf 188).toFinset := verifiedCut good188 (cap:=5) (cs:=[]) (ch:=rootsOf 188) (code:=1) (by decide +kernel) (by decide +kernel)
 have low188 : Lower true (rootsOf 188) (targetOf 188) 6 := lowerFrom [(inputs.getD 2 zero,32,36),(inputs.getD 3 zero,128,136),(inputs.getD 4 zero,128,144),(inputs.getD 5 zero,4,36),(inputs.getD 7 zero,4,132)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp188
 exact low188

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound159 (all : AllChecks) : Lower true (rootsOf 159) (targetOf 159) 9 := by
 have good159 : Good g159 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 159 100 0,8)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 100 0) (base:=rootsOf 155) (G:=targetOf 155)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound155 all)
 have imp159 : Impossible true (targetOf 159) 8 (rootsOf 159).toFinset := verifiedCut good159 (cap:=8) (cs:=[]) (ch:=rootsOf 159) (code:=1) (by decide +kernel) (by decide +kernel)
 have low159 : Lower true (rootsOf 159) (targetOf 159) 9 := lowerFrom [(inputs.getD 0 zero,8,9),(inputs.getD 1 zero,16,18),(inputs.getD 2 zero,128,132),(inputs.getD 3 zero,1,9),(inputs.getD 4 zero,2,18),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp159
 exact low159

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound175 (all : AllChecks) : Lower true (rootsOf 175) (targetOf 175) 9 := by
 have good175 : Good g175 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 175 82 0,8)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 82 0) (base:=rootsOf 173) (G:=targetOf 173)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound173 all)
 have imp175 : Impossible true (targetOf 175) 8 (rootsOf 175).toFinset := verifiedCut good175 (cap:=8) (cs:=[]) (ch:=rootsOf 175) (code:=1) (by decide +kernel) (by decide +kernel)
 have low175 : Lower true (rootsOf 175) (targetOf 175) 9 := lowerFrom [(inputs.getD 0 zero,8,9),(inputs.getD 1 zero,128,130),(inputs.getD 2 zero,32,36),(inputs.getD 3 zero,1,9),(inputs.getD 5 zero,4,36),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp175
 exact low175

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound183 (all : AllChecks) : Lower true (rootsOf 183) (targetOf 183) 9 := by
 have good183 : Good g183 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 183 73 0,8)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 73 0) (base:=rootsOf 182) (G:=targetOf 182)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound182 all)
 have imp183 : Impossible true (targetOf 183) 8 (rootsOf 183).toFinset := verifiedCut good183 (cap:=8) (cs:=[]) (ch:=rootsOf 183) (code:=1) (by decide +kernel) (by decide +kernel)
 have low183 : Lower true (rootsOf 183) (targetOf 183) 9 := lowerFrom [(inputs.getD 0 zero,128,129),(inputs.getD 1 zero,16,18),(inputs.getD 2 zero,32,36),(inputs.getD 4 zero,2,18),(inputs.getD 5 zero,4,36),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp183
 exact low183

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound187 (all : AllChecks) : Lower true (rootsOf 187) (targetOf 187) 9 := by
 have good187 : Good g187 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 187 100 0,8)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 100 0) (base:=rootsOf 155) (G:=targetOf 155)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound155 all)
 have imp187 : Impossible true (targetOf 187) 8 (rootsOf 187).toFinset := verifiedCut good187 (cap:=8) (cs:=[]) (ch:=rootsOf 187) (code:=1) (by decide +kernel) (by decide +kernel)
 have low187 : Lower true (rootsOf 187) (targetOf 187) 9 := lowerFrom [(inputs.getD 0 zero,8,9),(inputs.getD 1 zero,16,18),(inputs.getD 3 zero,1,9),(inputs.getD 4 zero,2,18),(inputs.getD 5 zero,128,160),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp187
 exact low187

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound189 (all : AllChecks) : Lower true (rootsOf 189) (targetOf 189) 9 := by
 have good189 : Good g189 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 189 82 0,8)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 82 0) (base:=rootsOf 173) (G:=targetOf 173)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound173 all)
 have imp189 : Impossible true (targetOf 189) 8 (rootsOf 189).toFinset := verifiedCut good189 (cap:=8) (cs:=[]) (ch:=rootsOf 189) (code:=1) (by decide +kernel) (by decide +kernel)
 have low189 : Lower true (rootsOf 189) (targetOf 189) 9 := lowerFrom [(inputs.getD 0 zero,8,9),(inputs.getD 2 zero,32,36),(inputs.getD 3 zero,1,9),(inputs.getD 4 zero,128,144),(inputs.getD 5 zero,4,36),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp189
 exact low189

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound190 (all : AllChecks) : Lower true (rootsOf 190) (targetOf 190) 9 := by
 have good190 : Good g190 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 190 73 0,8)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 73 0) (base:=rootsOf 182) (G:=targetOf 182)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound182 all)
 have imp190 : Impossible true (targetOf 190) 8 (rootsOf 190).toFinset := verifiedCut good190 (cap:=8) (cs:=[]) (ch:=rootsOf 190) (code:=1) (by decide +kernel) (by decide +kernel)
 have low190 : Lower true (rootsOf 190) (targetOf 190) 9 := lowerFrom [(inputs.getD 1 zero,16,18),(inputs.getD 2 zero,32,36),(inputs.getD 3 zero,128,136),(inputs.getD 4 zero,2,18),(inputs.getD 5 zero,4,36),(inputs.getD 7 zero,2,130)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp190
 exact low190

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound191 (all : AllChecks) : Lower true (rootsOf 191) (targetOf 191) 12 := by
 have good191 : Good g191 := by
  refine ⟨?_,?_,checkedPerms allPerms191⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 191 80 0,9),(domainOf 191 72 0,9),(domainOf 191 68 0,9),(domainOf 191 66 0,9),(domainOf 191 65 0,9),(domainOf 191 96 0,9),(domainOf 191 100 0,8),(domainOf 191 82 0,8),(domainOf 191 73 0,8),(domainOf 191 70 0,6),(domainOf 191 67 0,6),(domainOf 191 69 0,6),(domainOf 191 74 0,6),(domainOf 191 76 0,6),(domainOf 191 84 0,6),(domainOf 191 102 0,5),(domainOf 191 75 0,5),(domainOf 191 83 0,5),(domainOf 191 101 0,5)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact slice_correct (ms:=fixRows 80 0) (base:=rootsOf 175) (G:=targetOf 175)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound175 all)
    · exact slice_correct (ms:=fixRows 72 0) (base:=rootsOf 183) (G:=targetOf 183)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound183 all)
    · exact slice_correct (ms:=fixRows 68 0) (base:=rootsOf 187) (G:=targetOf 187)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound187 all)
    · exact slice_correct (ms:=fixRows 66 0) (base:=rootsOf 189) (G:=targetOf 189)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound189 all)
    · exact slice_correct (ms:=fixRows 65 0) (base:=rootsOf 190) (G:=targetOf 190)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound190 all)
    · exact slice_correct (ms:=fixRows 96 0) (base:=rootsOf 159) (G:=targetOf 159)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound159 all)
    · exact slice_correct (ms:=fixRows 100 0) (base:=rootsOf 155) (G:=targetOf 155)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound155 all)
    · exact slice_correct (ms:=fixRows 82 0) (base:=rootsOf 173) (G:=targetOf 173)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound173 all)
    · exact slice_correct (ms:=fixRows 73 0) (base:=rootsOf 182) (G:=targetOf 182)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound182 all)
    · exact slice_correct (ms:=fixRows 70 0) (base:=rootsOf 185) (G:=targetOf 185)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound185 all)
    · exact slice_correct (ms:=fixRows 67 0) (base:=rootsOf 188) (G:=targetOf 188)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound188 all)
    · exact slice_correct (ms:=fixRows 69 0) (base:=rootsOf 186) (G:=targetOf 186)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound186 all)
    · exact slice_correct (ms:=fixRows 74 0) (base:=rootsOf 181) (G:=targetOf 181)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound181 all)
    · exact slice_correct (ms:=fixRows 76 0) (base:=rootsOf 179) (G:=targetOf 179)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound179 all)
    · exact slice_correct (ms:=fixRows 84 0) (base:=rootsOf 171) (G:=targetOf 171)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound171 all)
    · exact slice_correct (ms:=fixRows 102 0) (base:=rootsOf 153) (G:=targetOf 153)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound153 all)
    · exact slice_correct (ms:=fixRows 75 0) (base:=rootsOf 180) (G:=targetOf 180)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound180 all)
    · exact slice_correct (ms:=fixRows 83 0) (base:=rootsOf 172) (G:=targetOf 172)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound172 all)
    · exact slice_correct (ms:=fixRows 101 0) (base:=rootsOf 154) (G:=targetOf 154)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound154 all)
 have imp191 : Impossible true (targetOf 191) 11 (rootsOf 191).toFinset := by
  have h := forestSound good191 db191 (all 191 (by decide +kernel)) 475 (by decide +kernel)
  change Impossible true (targetOf 191) 11 (stateOf g191 (db191[475]?.getD default)).toFinset at h
  have home : stateOf g191 (db191[475]?.getD default) = rootsOf 191 := by decide +kernel
  simpa only [home] using h
 have low191 : Lower true (rootsOf 191) (targetOf 191) 12 := lowerFrom [(inputs.getD 0 zero,8,9),(inputs.getD 1 zero,16,18),(inputs.getD 2 zero,32,36),(inputs.getD 3 zero,1,9),(inputs.getD 4 zero,2,18),(inputs.getD 5 zero,4,36),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp191
 exact low191

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem bound255 (all : AllChecks) : Lower true (rootsOf 255) (targetOf 255) 13 := by
 have good255 : Good g255 := by
  refine ⟨?_,?_,checkedPerms (by decide +kernel)⟩
  · decide +kernel
  · intro s hs
    change s ∈ [(domainOf 255 64 0,12)] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact slice_correct (ms:=fixRows 64 0) (base:=rootsOf 191) (G:=targetOf 191)
       (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) (bound191 all)
 have imp255 : Impossible true (targetOf 255) 12 (rootsOf 255).toFinset := verifiedCut good255 (cap:=12) (cs:=[]) (ch:=rootsOf 255) (code:=1) (by decide +kernel) (by decide +kernel)
 have low255 : Lower true (rootsOf 255) (targetOf 255) 13 := lowerFrom [(inputs.getD 0 zero,8,9),(inputs.getD 1 zero,16,18),(inputs.getD 2 zero,32,36),(inputs.getD 3 zero,1,9),(inputs.getD 4 zero,2,18),(inputs.getD 5 zero,4,36),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)] (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) imp255
 exact low255

theorem assembledLower (all : AllChecks) : Lower true (rootsOf 255) (targetOf 255) 13 := bound255 all

end PEqualNP.Outside.L_meta_55231.Certificate

namespace PEqualNP.Outside.L_meta_55231.ExplicitCircuit
open PEqualNP.CircuitLowerBounds
def upper : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [17, 20]⟩], 21⟩
def target (x : Fin 8 → Bool) : Bool := (x 0 && x 3) || (x 1 && x 4) || (x 2 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem upperComputes : ∀ x : Fin 8 → Bool, upper.eval (List.ofFn x) = target x := by decide +kernel
theorem upperLegal : PEqualNP.MetaComplexity.Monotone2 upper := by
 intro g hg
 simp only [upper,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_55231.ExplicitCircuit
namespace PEqualNP.Outside.L_meta_55231.GraphTarget
open PEqualNP.Outside.L_meta_55231.LiveCircuits
def cols7 : List Sig := inputs.take 8
def full : Sig := PEqualNP.Outside.L_meta_55231.Certificate.targetOf 255
end PEqualNP.Outside.L_meta_55231.GraphTarget
namespace PEqualNP.Outside.L_meta_55231.GraphTarget
open PEqualNP.Outside.L_meta_55231.LiveCircuits PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def sample7 (r : Row) (j : Fin 8) := bit r (cols7.getD j.val zero)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem sevenTable : ∀ r : Row, bit r full = PEqualNP.Outside.L_meta_55231.ExplicitCircuit.target (sample7 r) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem sevenList : List.ofFn (fun i : Fin 8 => cols7.getD i.val zero) = cols7 := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem sevenSampled (r : Row) : List.ofFn (sample7 r) = cols7.map (bit r) := by
  rw [←sevenList,List.map_ofFn]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem eval7 (C : Circuit) (h : FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates cols7).getD i zero) =
      (C.wires (List.ofFn (sample7 r))).getD i false := by
  rw [← b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sevenSampled]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem binaryLower (low : Lower true cols7 full 13) (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = PEqualNP.Outside.L_meta_55231.ExplicitCircuit.target x) :
    13 ≤ C.gates.countP (fun g => !isNot g) := by
  classical
  have goalEq : (execute C.gates cols7).getD C.output zero = full := by
    apply bit_ext
    intro r
    exact (eval7 C legal C.output r).trans ((computes (sample7 r)).trans (sevenTable r).symm)
  have rep := get_rep (u:=true) (execute C.gates cols7) C.output
  rw [goalEq] at rep
  unfold PEqualNP.Outside.L_meta_55231.LiveCircuits.Repr at rep
  have pg : bit 0 full = false := by decide +kernel
  have pfull : proper full := by unfold proper; decide +kernel
  rw [nrm_id pg] at rep
  obtain ⟨k,S,hk,run,sub⟩ := extract C.gates cols7 legal (by simp) pfull (rep.resolve_right (fun h => h pfull))
  have plain : cols7.all plainWord = true := by decide +kernel
  rw [nrm_map plain] at sub
  have rs := list_run run S.toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  have hs : supply true (cols7.map observe) ((S.toList.map observe).map (restrictRows (id : Row → Row))) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact Or.inl (List.mem_map_of_mem (sub _ (Finset.mem_toList.mp ha)))
  have b := projected_bound (id : Row → Row) rs (observe_proper pfull) Reach.start hs (L:=13) low
  omega
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem gateLower (low : Lower true cols7 full 13) (C : Circuit) (legal : FanInTwo C)
    (negUsed : ∃ g ∈ C.gates, g.op = GateOp.not)
    (computes : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = PEqualNP.Outside.L_meta_55231.ExplicitCircuit.target x) :
    14 ≤ C.gates.length := by
  obtain ⟨g,hg,ng⟩ := negUsed
  have hc := binaryLower low C legal computes
  by_contra! h
  have all := (List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length (by omega : C.gates.length ≤ C.gates.countP (fun g => !isNot g)))) g hg
  simp [isNot,ng] at all

theorem solve (low : Lower true cols7 full 13) : ∀ s : ℕ,
 HasCircuitSize 8 PEqualNP.Outside.L_meta_55231.ExplicitCircuit.target s →
 ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 8 → Bool,
 C.eval (List.ofFn x) = PEqualNP.Outside.L_meta_55231.ExplicitCircuit.target x := by
 intro s hs
 obtain ⟨C,legal,size,computes⟩ := hs
 by_cases hn : ∃ g ∈ C.gates, g.op = GateOp.not
 · have bound := gateLower low C legal hn computes
   refine ⟨PEqualNP.Outside.L_meta_55231.ExplicitCircuit.upper,
    PEqualNP.Outside.L_meta_55231.ExplicitCircuit.upperLegal,?_,
    PEqualNP.Outside.L_meta_55231.ExplicitCircuit.upperComputes⟩
   change 14 ≤ s
   exact bound.trans size
 · refine ⟨C,?_,size,computes⟩
   intro g hg
   obtain ⟨ht,hw⟩ := legal g hg
   change g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not at ht
   rcases ht with ha | ho | hnot
   · exact ⟨Or.inl ha,hw⟩
   · exact ⟨Or.inr ho,hw⟩
   · exact (hn ⟨g,hg,hnot⟩).elim
end PEqualNP.Outside.L_meta_55231.GraphTarget

namespace PEqualNP.Outside.L_meta_55231
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem postedCorrect : ∀ x : Fin 8 → Bool, ExplicitCircuit.target x = decide (∃ i < ([0, 3, 1, 4, 2, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2*i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2*i+1) 0) false = true) := by decide +kernel
end PEqualNP.Outside.L_meta_55231
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem PEqualNP.Outside.L_meta_55231 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
 have low := PEqualNP.Outside.L_meta_55231.Certificate.assembledLower PEqualNP.Outside.L_meta_55231.Certificate.allChecked
 have same : PEqualNP.Outside.L_meta_55231.Certificate.rootsOf 255 = PEqualNP.Outside.L_meta_55231.GraphTarget.cols7 := by decide +kernel
 rw [same] at low
 intro gates o hfit hone hev
 have hf : ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates,o⟩ (List.ofFn x) = PEqualNP.Outside.L_meta_55231.ExplicitCircuit.target x := fun x => (hev x).trans (PEqualNP.Outside.L_meta_55231.postedCorrect x).symm
 obtain ⟨C,hm,hlen,hC⟩ := PEqualNP.Outside.L_meta_55231.GraphTarget.solve low gates.length ⟨⟨gates,o⟩,hfit,le_rfl,hf⟩
 exact ⟨C.gates,C.output,hm,hlen,fun x => (hC x).trans (PEqualNP.Outside.L_meta_55231.postedCorrect x)⟩
