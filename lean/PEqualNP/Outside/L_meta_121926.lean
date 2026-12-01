import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_121926.SmallBody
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
def graph : Sig := ((((((((((13407 * 1000000000000000 + 807929942597098) * 1000000000000000 + 847175183061568) * 1000000000000000 + 592047082994288) * 1000000000000000 + 197967257616300) * 1000000000000000 + 797193468405478) * 1000000000000000 + 205727962889408) * 1000000000000000 + 458670121630410) * 1000000000000000 + 683833172735940) * 1000000000000000 + 636412993154631) * 1000000000000000 + 852564445850784)
theorem graph_proper : proper graph := by unfold proper; decide +kernel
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
def typeWord (t : Nat) : Sig := bin (t/81) (inputs.getD (t/9 % 9) zero) (inputs.getD (t % 9) zero)
def varsX (m : Nat) : List Sig := if m<512 then vars m else vars m ++ [typeWord (m/512-1)]
def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else zero
def graphGoal (m : Nat) : Sig :=
  let x := vertex m
  (x 0 &&& x 2) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 6)
def cube0 : Nat → Nat
  | 0 => 0xff
  | 1 => 0x55
  | 2 => 0x33
  | 3 => 0x11
  | 4 => 0xf
  | 5 => 0x5
  | 6 => 0x3
  | _ => 0x1
def cube3 : Nat → Nat
  | 0 => 0x101010101010101
  | 1 => 0x1000100010001
  | 2 => 0x10100000101
  | 3 => 0x100000001
  | 4 => 0x1010101
  | 5 => 0x10001
  | 6 => 0x101
  | _ => 0x1
def cube6 : Nat → Nat
  | 0 => ((((((((726838724295606 * 1000000000000000 + 890588725814084) * 1000000000000000 + 399013568056387) * 1000000000000000 + 823382584169080) * 1000000000000000 + 752246511603091) * 1000000000000000 + 378769339537499) * 1000000000000000 + 843825263836454) * 1000000000000000 + 776755850775885) * 1000000000000000 + 168074347773953)
  | 1 => (((((((39402006196 * 1000000000000000 + 394479212279040) * 1000000000000000 + 100143613805195) * 1000000000000000 + 531359702762863) * 1000000000000000 + 371864389254409) * 1000000000000000 + 679350820878446) * 1000000000000000 + 827757387836599) * 1000000000000000 + 421972888158209)
  | 2 => ((((((2135987 * 1000000000000000 + 35920910082510) * 1000000000000000 + 813795406868310) * 1000000000000000 + 26275507365340) * 1000000000000000 + 677800311592487) * 1000000000000000 + 860289820116580) * 1000000000000000 + 774948926128129)
  | 3 => (((((115 * 1000000000000000 + 792089237316195) * 1000000000000000 + 423570985008687) * 1000000000000000 + 907853269984665) * 1000000000000000 + 640564039457584) * 1000000000000000 + 7913129639937)
  | 4 => (((6277101735386 * 1000000000000000 + 680764176071790) * 1000000000000000 + 128604879584176) * 1000000000000000 + 795969512275969)
  | 5 => ((340282366 * 1000000000000000 + 920938463463374) * 1000000000000000 + 607431768211457)
  | 6 => 0x10000000000000001
  | _ => 0x1
def subcube (z o : Nat) : Sig :=
  let fixed := z ||| o
  if z &&& o != 0 then zero else
    BitVec.ofNat 512 ((cube0 (fixed &&& 7)*cube3 ((fixed >>> 3) &&& 7)*cube6 ((fixed >>> 6) &&& 7)) <<< o)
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

def supportPairs (t : Nat) (mask : Nat) : List (Sig × Row × Row) :=
  (selected mask).map fun (i,a) =>
    let r := if t/81==2 && i==t/9 % 9 then 1 <<< (t % 9) else if t/81==2 && i==t % 9 then 1 <<< (t/9 % 9) else 0
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    let r := 1 <<< ((hints >>> (4*i)) &&& 15)
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
def colFree (m z o : Nat) := m ^^^ (m &&& (z ||| o))
def chartGoal (m : Nat) : Sig := graphGoal m
def rawMask (m : Nat) (c : ColumnInfo) : Nat := m % 512+512*(c.1/512)
def colCheck (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  let (z,o,q,s,L) := c
  let ms := fixRows z o
  let raw := rawMask m c
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G &&
    (movedWord ms (subcube z o)==one) &&
    (if q=0 then checkEssential G (varsX free) xs && decide (L ≤ count-1)
     else properB (graphGoal q) &&
       checkLift (fixRows (colFree free q 0) 0) G (varsX free) (varsX q) (graphGoal q) xs &&
       decide (L ≤ prior q+count))

theorem col_sound {u} {m : Nat} (c : ColumnInfo) (prior : Nat → Nat)
    (valid : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (ok : colCheck m c prior = true) : Slice u (varsX (rawMask m c)) (chartGoal m) (subcube c.1 c.2.1) c.2.2.2.2 := by
  revert ok
  obtain ⟨z,o,q,s,L⟩ := c
  intro ok
  let ms := fixRows z o
  let raw := rawMask m (z,o,q,s,L)
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  change (((properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G) &&
    (movedWord ms (subcube z o)==one)) && _) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  apply slice_correct ok.1.1.2 ok.1.2 (proper_of _ ok.1.1.1)
  intro p bank hr ha
  have hh := ok.2
  by_cases hq : q=0
  · simp only [colCheck,hq,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lower_count (proper_of _ ok.1.1.1) xs hh.1 p bank hr ha)
  · simp only [colCheck,hq,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lift_ok hh.1.2 (proper_of _ ok.1.1.1) (proper_of _ hh.1.1) (valid q) p bank hr ha)

def carryOK (old rep : Nat) (swaps : List Nat) :=
  (properB (graphGoal old) && plainWord (graphGoal old) && (varsX old).all plainWord) && properB (graphGoal rep) &&
    checkMap (swaps.map swapRows) (varsX old) (graphGoal old) (varsX rep) (graphGoal rep)
theorem carry_of {u old rep L swaps} (ok : carryOK old rep swaps = true)
    (h : Lower u (varsX rep) (graphGoal rep) L) : Lower u (varsX old) (graphGoal old) L := by
  simp only [carryOK,Bool.and_eq_true] at ok
  exact lower_map ok.2 (proper_of _ ok.1.1.1.1) ok.1.1.1.2 ok.1.1.2 (proper_of _ ok.1.2) h

def boundsBefore (entries : List (Nat × Nat)) (q : Nat) :=
  ((entries.find? (fun a => a.1 == q)).map Prod.snd).getD 0
theorem before_sound {u} (entries : List (Nat × Nat))
    (sound : ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2) (q : Nat) :
    Lower u (varsX q) (graphGoal q) (boundsBefore entries q) := by
  unfold boundsBefore
  cases h : entries.find? (fun a => a.1 == q) with
  | none => exact fun _ _ _ _ => Nat.zero_le _
  | some e =>
    have he := List.mem_of_find?_eq_some h
    have hit : (fun a : Nat × Nat => a.1 == q) e = true := List.find?_some (p:=fun a : Nat × Nat => a.1 == q) (a:=e) h
    have eq : e.1=q := beq_iff_eq.mp hit
    simpa only [Option.map_some,Option.getD_some,eq] using sound e he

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

abbrev Bits := BitVec 583
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 583 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 583 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 583 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 583 → Row) (x : Decor) := x.2 = pairSig r s x.1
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

def asRow (cols : Nat → Bits) (i : Fin 583) : Row :=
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
theorem asRow_bit (cols : Nat → Bits) (i : Fin 583) (j : Fin 9) :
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

def liftGoal (m : Nat) (v : Nat → Bits) : Bits :=
  let x := fun j => if m.testBit j then v j else 0
  (x 0 &&& x 2) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 6)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 583) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 583) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  simp only [bit,graphGoal,liftGoal,BitVec.getLsbD_and,BitVec.getLsbD_or]
  simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide),pos 6 (by decide)]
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
  let n := v.toNat % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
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
    if (rs ||| column d z.2) != BitVec.allOnes 583 then true else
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
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 583) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 583 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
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

abbrev Packing := Nat × Nat × Nat × Nat × Nat × Nat × Nat × (Nat → Nat)
def emptyPacking : Packing := (0,0,0,0,0,0,0,fun _ => 0)
def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)

def lookupWord (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 16 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none

def lookupShort (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 4 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none

abbrev Forest := Nat × Nat × (Nat → Bits × Bits) × List ColumnInfo × List (List Nat) ×
  (Nat → Packing) × (Nat → Nat → Option (Nat × Nat))
def Forest.mask (g : Forest) : Nat := g.1
def Forest.mode (g : Forest) : Bool := !(g.1.testBit 10)
def Forest.cap (g : Forest) : Nat := g.2.1
def Forest.samples (g : Forest) : Nat → Bits × Bits := g.2.2.1
def Forest.cols (g : Forest) : List ColumnInfo := g.2.2.2.1
def Forest.autos (g : Forest) : List (List Nat) := g.2.2.2.2.1
def Forest.levels (g : Forest) : Nat → Packing := g.2.2.2.2.2.1
def Forest.index (g : Forest) : Nat → Nat → Option (Nat × Nat) := g.2.2.2.2.2.2

def wiresOf (g : Forest) :=
  let ws := rawDecor g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)
  ws
theorem wires_faithful (g : Forest) : ∀ a ∈ wiresOf g,
    faithful (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2) a := by
  exact raw_faithful g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)

def targetOf (g : Forest) := chartGoal g.mask
def chartSamples (m : Nat) (v : Nat → Bits) :=
  liftGoal m v
theorem chart_bit (m : Nat) (v : Nat → Bits) (i : Fin 583) :
    bit (asRow v i) (chartGoal m) = (chartSamples m v).getLsbD i.val := by
  exact bit_liftGoal m v i
theorem chart_pairs {m : Nat} {p q : Nat → Bits}
    (hp : chartSamples m p = BitVec.allOnes 583) (hq : chartSamples m q = 0) :
    properPairs (chartGoal m) (asRow p) (asRow q) := by
  intro i
  simp only [chart_bit,hp,hq,BitVec.getLsbD_allOnes,i.isLt,decide_true,BitVec.getLsbD_zero]
  simp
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

def prefixWidth (d : Nat) := 10*(d-1)
def denseRowWidth (d flags : Nat) := flags % 16 + (if d=0 then 0 else 10) + flags/16
def denseRowStart (d raw dict : Nat) :=
  (dict % 65536)*prefixWidth d + (dict/65536)*(raw+d)

def forestRecord (tab : Packing) (raw i : Nat) : Nat :=
  let (_,d,_,dict,flags,_,marker,word) := tab
  let width := 10*d+raw+d
  if marker<1024 then packedAt word (i*width) width else
    let off := denseRowStart d raw dict+i*denseRowWidth d flags
    let pre := packedAt word off (flags % 16)
    let lastBits := if d=0 then 0 else 10
    let last := packedAt word (off+flags % 16) lastBits
    let mask := packedAt word (off+flags % 16+lastBits) (flags/16)
    let base := (dict % 65536)*prefixWidth d
    packedAt word (pre*prefixWidth d) (prefixWidth d) |||
      (last <<< prefixWidth d) ||| (packedAt word (base+mask*(raw+d)) (raw+d) <<< (10*d))

def storedDepth (_g : Forest) (depth : Nat) := depth
def readNode (g : Forest) (k i : Nat) : Nat × List Decor × List Decor :=
  let raw := wiresOf g
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*storedDepth g depth
  let width := len+raw.length+depth
  let recp := forestRecord (g.levels k) raw.length i
  let stored := recp &&& ((1 <<< len)-1)
  let ops := stored
  let bank := decodeBank depth ops raw
  (ops,bank,selectLive (recp >>> len) bank)

def getFieldV (x pos width : Nat) := (x >>> pos) &&& ((1 <<< width)-1)
def chosenSteps (bank : List Decor) (ops paid : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let more := chosenSteps bank (ops >>> 10) (paid >>> 1) n
    if paid &&& 1 == 0 then more else
      (getFieldV ops 8 2,(bank.getD (ops &&& 15) defaultDecor).1,
        (bank.getD (getFieldV ops 4 4) defaultDecor).1) :: more

def buildRule (g : Forest) (ops d : Nat) (bank : List Decor) (idx paid : Nat) : Option BoundPool :=
  (g.cols[idx]?).bind fun ci =>
    materialize g.mode (varsX (rawMask g.mask ci)) (chosenSteps bank ops paid d) (subcube ci.1 ci.2.1) ci.2.2.2.2

theorem buildRule_sound (g : Forest)
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    {i ops depth bank paid c} (h : buildRule g ops depth bank i paid = some c) :
    ValidPool g.mode (vars g.mask) (targetOf g) c := by
  unfold buildRule at h
  cases e : g.cols[i]? with
  | none => simp [e] at h
  | some ci =>
    simp only [e,Option.bind_some] at h
    apply materialize_sound _ h
    exact cols ci (List.mem_of_getElem? e)

def getPairs (data : Nat → Nat) (w v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | n+1,pos =>
    let x := packedAt data pos (w+v)
    (x &&& ((1 <<< w)-1),x >>> w) :: getPairs data w v n (pos+w+v)

def forceDatum {α : Type} : Nat → (Nat → α) → α
  | 0, next => next 0
  | n+1, next => next (n+1)

def readSortedHints (data : Nat → Nat) (dict cw d gapBits : Nat) :
    Nat → Nat → Nat → List (Nat × Nat)
  | 0,_,_ => []
  | left+1,st,first =>
    forceDatum st fun pos => forceDatum first fun base =>
    forceDatum (packedAt data pos 32) fun head =>
    forceDatum (Nat.log2 (head ^^^ (head+1))) fun ones =>
    forceDatum (base+(ones <<< gapBits)+packedAt data (pos+ones+1) gapBits) fun key =>
    forceDatum (packedAt data (dict+key*(cw+d)) (cw+d)) fun pair =>
      (pair &&& ((1 <<< cw)-1),pair >>> cw) ::
        readSortedHints data dict cw d gapBits left (pos+ones+1+gapBits) (key+1)

def promoteHints {α : Type} (a b : Nat) (xs : List α) : List α :=
  let rec collect : List α → Nat → List α → List α → List α → List α
    | [],_,first,second,other => first ++ second ++ other.reverse
    | x::tail,i,first,second,other =>
      if i=a then collect tail (i+1) [x] second other
      else if i=b then collect tail (i+1) first [x] other
      else collect tail (i+1) first second (x::other)
  collect xs 0 [] [] []

def forestHints (tab : Packing) (raw i : Nat) : List (Nat × Nat) :=
  let (num,d,cw,dict,flags,ow,marker,data) := tab
  if marker<1024 then
    let start := num*(10*d+raw+d)
    let pos := start+num*ow+packedAt data (start+i*ow) ow
    getPairs data cw d (packedAt data pos 6) (pos+6+marker)
  else
    let off := denseRowStart d raw dict + num*denseRowWidth d flags
    let pairs := off+num*ow
    let priority := decide (4096≤marker)
    let pos := pairs+(marker-(if priority then 4096 else 1024))*(cw+d)+packedAt data (off+i*ow) ow
    let n := packedAt data pos 5
    let gap := packedAt data (pos+5) 3
    if !priority || decide (n≤1) then readSortedHints data pairs cw d gap n (pos+8) 0 else
      let width := (n-1).log2+1
      let a := packedAt data (pos+8) width
      let b := if n=2 then 1-a else packedAt data (pos+8+width) width
      let extra := if n=2 then width else 2*width
      let xs := readSortedHints data pairs cw d gap n (pos+8+extra) 0
      promoteHints a b xs

def stateSet (g : Forest) (k i : Nat) := (readNode g k i).2.2.map Prod.fst
def linkedSet (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Sig) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).map fun perm => (stateSet g k pair.1).map (movedWord (perm.map swapRows).reverse)

theorem linkedSet_sound (g : Forest) (k : Nat)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (earlier : ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset)
    {pair out} (h : linkedSet g k pair = some out) :
    Impossible g.mode (targetOf g) k out.toFinset := by
  unfold linkedSet at h
  split at h
  · contradiction
  next valid =>
    cases e : g.autos[pair.2]? with
    | none => simp [e] at h
    | some perm =>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst out
      exact rotate_excluded (earlier _ (by omega)) _ (names _ (List.mem_of_getElem? e))

def nodeVerified (g : Forest) (k i : Nat) :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let values := ws.map Prod.fst
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  decide values.Nodup && !(values.contains (targetOf g)) &&
    (if k=0 then true else testAll (k,ws.length,ws,preCov g.mode ws,rules,ls) ws)

theorem nodeVerified_sound (g : Forest) (k i : Nat)
    (samples : properPairs (targetOf g) (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2))
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (prior : k>0 → ∀ j < (g.levels (k-1)).1, Impossible g.mode (targetOf g) (k-1) (stateSet g (k-1) j).toFinset)
    (checked : nodeVerified g k i = true) : Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [nodeVerified,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem] at checked
  have hN := checked.1.1
  have hT : targetOf g ∉ stateSet g k i := by simpa [stateSet] using checked.1.2
  by_cases h0 : k=0
  · subst k
    intro t lo h
    have ht : t=0 := by omega
    subst t
    generalize he : (stateSet g 0 i).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact hT (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  apply node_sound (raw:=vars g.mask) samples _ hN hT _ _ (by simpa only [h0,if_false] using checked.2)
  · intro v hv
    apply decode_faithful _ _ _ _ _ (wires_faithful g) v
    exact (selectLive_sub _ _).subset hv
  · intro p hp
    obtain ⟨⟨a,b⟩,_,h⟩ := List.mem_filterMap.mp hp
    exact buildRule_sound g cols h
  · intro tag xs hx
    have e : ((g.index k tag).bind (linkedSet g (k-1)))=some xs := by simpa using hx
    obtain ⟨pair,_,h⟩ := Option.bind_eq_some_iff.mp e
    exact linkedSet_sound g _ names (prior (by omega)) h

def block (g : Forest) (k start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => nodeVerified g k (start+n) && block g k start n
theorem block_at {g k start n} (h : block g k start n=true) (j : Nat) (lo : start≤j) (hi : j<start+n) :
    nodeVerified g k j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block,Bool.and_eq_true] at h
    by_cases eq : j=start+n
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)
theorem block_merge {g k start a b} (h : block g k start a=true)
    (h' : block g k (start+a) b=true) : block g k start (a+b)=true := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    simp only [block,Bool.and_eq_true] at h'
    simp only [Nat.add_succ,block,Bool.and_eq_true]
    exact ⟨by simpa [Nat.add_assoc] using h'.1,ih h'.2⟩

def checkedTables (g : Forest) (top : Nat) :=
  ∀ k ≤ top, block g k 0 (g.levels k).1 = true
def graphValid (g : Forest) (prior : Nat → Nat) :=
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 583) &&
  (chartSamples g.mask (fun j => (g.samples j).2) == 0) &&
  g.cols.all (fun c => colCheck g.mask c prior) &&
  g.autos.all (fun p => autoOK (targetOf g) (p.map swapRows))

theorem forest_all (g : Forest) (top : Nat) (prior : Nat → Nat)
    (lower : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geometry : graphValid g prior = true) (rows : checkedTables g top) :
    ∀ k ≤ top, ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [graphValid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at geometry
  intro k
  induction k with
  | zero =>
    intro hk i hi
    apply nodeVerified_sound g 0 i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2 (by omega)
    exact block_at (rows 0 hk) i (by omega) (by omega)
  | succ k ih =>
    intro hk i hi
    apply nodeVerified_sound g _ i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2
      (fun _ => by simpa using ih (by omega))
    exact block_at (rows _ hk) i (by omega) (by omega)

def indexedRoot (g : Forest) (k i : Nat) (ws : List Sig) :=
  decide (i < (g.levels k).1) && sameWords (stateSet g k i) ws
theorem root_index {g top prior k i ws} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g top) (le : k ≤ top)
    (idx : indexedRoot g k i ws = true) : Impossible g.mode (targetOf g) k ws.toFinset := by
  simp only [indexedRoot,Bool.and_eq_true,decide_eq_true_eq] at idx
  rw [←sameWords_sound idx.2]
  exact forest_all g top prior low geom blocks _ le i idx.1

theorem lower_forest {g prior i hints} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g g.cap)
    (idx : indexedRoot g g.cap i (vars g.mask) = true) (hp : properB (targetOf g) = true)
    (ess : checkEssential (targetOf g) (vars g.mask) (graphPairs g.mask hints) = true)
    (all : (graphPairs g.mask hints).map Prod.fst = vars g.mask) :
    Lower g.mode (vars g.mask) (targetOf g) (g.cap+1) := by
  apply lower_impossible (proper_of _ hp) (essential_plain ess).1 (essential_plain ess).2 _ (root_index low geom blocks (Nat.le_refl _) idx)
  intro a ha
  apply essential_ok ess a
  rw [all]
  exact List.mem_toFinset.mpr ha

def Known (u : Bool) (entries : List (Nat × Nat)) := ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2
def extendKnown (old : List (Nat × Nat)) (L : Nat) (carries : List (Nat × List Nat)) :=
  carries.map (fun v => (v.1,L)) ++ old
theorem extend_ok {u old L m carries} (previous : Known u old)
    (main : Lower u (varsX m) (graphGoal m) L)
    (ok : carries.all (fun v => carryOK v.1 m v.2) = true) :
    Known u (extendKnown old L carries) := by
  intro e he
  rcases List.mem_append.mp he with hx | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact carry_of (List.all_eq_true.mp ok _ hv) main
  · exact previous e h
theorem baseKnown : Known true [] := by simp [Known]
def g37Y : Array (Bits × Bits) := #[((((((((((((14773869314 * 1000000000000000 + 660110834547350) * 1000000000000000 + 588906925484765) * 1000000000000000 + 179252979053904) * 1000000000000000 + 200033217282394) * 1000000000000000 + 246363503532306) * 1000000000000000 + 899690058251220) * 1000000000000000 + 711967573180697) * 1000000000000000 + 389870588204715) * 1000000000000000 + 923272275394756) * 1000000000000000 + 998086418563551) * 1000000000000000 + 977856348961723), (((((((((((27701910729 * 1000000000000000 + 790539051339561) * 1000000000000000 + 832418913838533) * 1000000000000000 + 146004711239778) * 1000000000000000 + 188892680412611) * 1000000000000000 + 518088974595694) * 1000000000000000 + 966573795586314) * 1000000000000000 + 348748667038782) * 1000000000000000 + 716611479599759) * 1000000000000000 + 167512952702885) * 1000000000000000 + 264861709856027) * 1000000000000000 + 471803692613872)),
    (0x0, 0x0),
    ((((((((((((23216080351 * 1000000000000000 + 608745597145836) * 1000000000000000 + 639710882904630) * 1000000000000000 + 995968967084706) * 1000000000000000 + 600052198586619) * 1000000000000000 + 529999791265053) * 1000000000000000 + 699512948680489) * 1000000000000000 + 690234757855381) * 1000000000000000 + 612653781464553) * 1000000000000000 + 593713575620332) * 1000000000000000 + 425564372028438) * 1000000000000000 + 822345691225565), (((((((((((14492236 * 1000000000000000 + 845299785012471) * 1000000000000000 + 651494856873574) * 1000000000000000 + 958486008219325) * 1000000000000000 + 21286368129956) * 1000000000000000 + 898518487561912) * 1000000000000000 + 474478981844408) * 1000000000000000 + 220951477199601) * 1000000000000000 + 769666027454668) * 1000000000000000 + 982038981403454) * 1000000000000000 + 295194800789880) * 1000000000000000 + 213168612970240)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((27437185870 * 1000000000000000 + 83062978445079) * 1000000000000000 + 665112861614563) * 1000000000000000 + 904326961100107) * 1000000000000000 + 800061689238732) * 1000000000000000 + 171817935131427) * 1000000000000000 + 99424393895124) * 1000000000000000 + 179368350192723) * 1000000000000000 + 724045378094472) * 1000000000000000 + 428934225733120) * 1000000000000000 + 139303348760882) * 1000000000000000 + 244590362357486), (((((((((((231875789 * 1000000000000000 + 524796560199546) * 1000000000000000 + 423917709977199) * 1000000000000000 + 335776131509200) * 1000000000000000 + 340581890079310) * 1000000000000000 + 376295800990599) * 1000000000000000 + 591663709510531) * 1000000000000000 + 535223635193628) * 1000000000000000 + 314656439274703) * 1000000000000000 + 712623702455268) * 1000000000000000 + 723116812638083) * 1000000000000000 + 410697807523840)),
    (0x0, 0x0)]
def g37C : List ColumnInfo := []
def g37D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g37L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g37D3)
  | _ => emptyPacking
def g37I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g37 : Forest := ⟨37, 3, fun i => (g37Y[i]?).getD (0,0), g37C, [[], [82], [32], [32, 82], [80, 82], [80]], g37L, g37I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g37P3n0 : block g37 3 0 1 = true := by decide +kernel
theorem g37B3 : block g37 3 0 1 = true := g37P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g37T : checkedTables g37 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g37 0 0 0 = true)
  · exact (rfl : block g37 1 0 0 = true)
  · exact (rfl : block g37 2 0 0 = true)
  · exact g37B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g37G : graphValid g37 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low37 : Lower true (varsX 37) (graphGoal 37) 4 := lower_forest (g:=g37) (i:=0) (hints:=2) (before_sound [] baseKnown) g37G g37T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K37 := extendKnown [] 4 [(37,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V37 : Known true K37 := extend_ok (m:=37) baseKnown low37 (by decide +kernel)

def g42Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((((((((((((14773869314 * 1000000000000000 + 660110834547350) * 1000000000000000 + 588906925484765) * 1000000000000000 + 179252979053904) * 1000000000000000 + 200033217282394) * 1000000000000000 + 246363503532306) * 1000000000000000 + 899690058251220) * 1000000000000000 + 711967573180697) * 1000000000000000 + 389870588204715) * 1000000000000000 + 923272275394756) * 1000000000000000 + 998086418563551) * 1000000000000000 + 977856348961723), (((((((((((27701910729 * 1000000000000000 + 790539051339561) * 1000000000000000 + 832418913838533) * 1000000000000000 + 146004711239778) * 1000000000000000 + 188892680412611) * 1000000000000000 + 518088974595694) * 1000000000000000 + 966573795586314) * 1000000000000000 + 348748667038782) * 1000000000000000 + 716611479599759) * 1000000000000000 + 167512952702885) * 1000000000000000 + 264861709856027) * 1000000000000000 + 471803692613872)),
    (0x0, 0x0),
    ((((((((((((23216080351 * 1000000000000000 + 608745597145836) * 1000000000000000 + 639710882904630) * 1000000000000000 + 995968967084706) * 1000000000000000 + 600052198586619) * 1000000000000000 + 529999791265053) * 1000000000000000 + 699512948680489) * 1000000000000000 + 690234757855381) * 1000000000000000 + 612653781464553) * 1000000000000000 + 593713575620332) * 1000000000000000 + 425564372028438) * 1000000000000000 + 822345691225565), (((((((((((14492236 * 1000000000000000 + 845299785012471) * 1000000000000000 + 651494856873574) * 1000000000000000 + 958486008219325) * 1000000000000000 + 21286368129956) * 1000000000000000 + 898518487561912) * 1000000000000000 + 474478981844408) * 1000000000000000 + 220951477199601) * 1000000000000000 + 769666027454668) * 1000000000000000 + 982038981403454) * 1000000000000000 + 295194800789880) * 1000000000000000 + 213168612970240)),
    (0x0, 0x0),
    ((((((((((((27437185870 * 1000000000000000 + 83062978445079) * 1000000000000000 + 665112861614563) * 1000000000000000 + 904326961100107) * 1000000000000000 + 800061689238732) * 1000000000000000 + 171817935131427) * 1000000000000000 + 99424393895124) * 1000000000000000 + 179368350192723) * 1000000000000000 + 724045378094472) * 1000000000000000 + 428934225733120) * 1000000000000000 + 139303348760882) * 1000000000000000 + 244590362357486), (((((((((((231875789 * 1000000000000000 + 524796560199546) * 1000000000000000 + 423917709977199) * 1000000000000000 + 335776131509200) * 1000000000000000 + 340581890079310) * 1000000000000000 + 376295800990599) * 1000000000000000 + 591663709510531) * 1000000000000000 + 535223635193628) * 1000000000000000 + 314656439274703) * 1000000000000000 + 712623702455268) * 1000000000000000 + 723116812638083) * 1000000000000000 + 410697807523840)),
    (0x0, 0x0)]
def g42C : List ColumnInfo := []
def g42D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g42L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g42D3)
  | _ => emptyPacking
def g42I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g42 : Forest := ⟨42, 3, fun i => (g42Y[i]?).getD (0,0), g42C, [[], [83], [49], [49, 83], [81, 83], [81]], g42L, g42I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g42P3n0 : block g42 3 0 1 = true := by decide +kernel
theorem g42B3 : block g42 3 0 1 = true := g42P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g42T : checkedTables g42 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g42 0 0 0 = true)
  · exact (rfl : block g42 1 0 0 = true)
  · exact (rfl : block g42 2 0 0 = true)
  · exact g42B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g42G : graphValid g42 (boundsBefore K37) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low42 : Lower true (varsX 42) (graphGoal 42) 4 := lower_forest (g:=g42) (i:=0) (hints:=1052720) (before_sound K37 V37) g42G g42T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K42 := extendKnown K37 4 [(42,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V42 : Known true K42 := extend_ok (m:=42) V37 low42 (by decide +kernel)

def g69Y : Array (Bits × Bits) := #[((((((((((((14773869314 * 1000000000000000 + 660110834547350) * 1000000000000000 + 588906925484765) * 1000000000000000 + 179252979053904) * 1000000000000000 + 200033217282394) * 1000000000000000 + 246363503532306) * 1000000000000000 + 899690058251220) * 1000000000000000 + 711967573180697) * 1000000000000000 + 389870588204715) * 1000000000000000 + 923272275394756) * 1000000000000000 + 998086418563551) * 1000000000000000 + 977856348961723), (((((((((((27701910729 * 1000000000000000 + 790539051339561) * 1000000000000000 + 832418913838533) * 1000000000000000 + 146004711239778) * 1000000000000000 + 188892680412611) * 1000000000000000 + 518088974595694) * 1000000000000000 + 966573795586314) * 1000000000000000 + 348748667038782) * 1000000000000000 + 716611479599759) * 1000000000000000 + 167512952702885) * 1000000000000000 + 264861709856027) * 1000000000000000 + 471803692613872)),
    (0x0, 0x0),
    ((((((((((((23216080351 * 1000000000000000 + 608745597145836) * 1000000000000000 + 639710882904630) * 1000000000000000 + 995968967084706) * 1000000000000000 + 600052198586619) * 1000000000000000 + 529999791265053) * 1000000000000000 + 699512948680489) * 1000000000000000 + 690234757855381) * 1000000000000000 + 612653781464553) * 1000000000000000 + 593713575620332) * 1000000000000000 + 425564372028438) * 1000000000000000 + 822345691225565), (((((((((((14492236 * 1000000000000000 + 845299785012471) * 1000000000000000 + 651494856873574) * 1000000000000000 + 958486008219325) * 1000000000000000 + 21286368129956) * 1000000000000000 + 898518487561912) * 1000000000000000 + 474478981844408) * 1000000000000000 + 220951477199601) * 1000000000000000 + 769666027454668) * 1000000000000000 + 982038981403454) * 1000000000000000 + 295194800789880) * 1000000000000000 + 213168612970240)),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((27437185870 * 1000000000000000 + 83062978445079) * 1000000000000000 + 665112861614563) * 1000000000000000 + 904326961100107) * 1000000000000000 + 800061689238732) * 1000000000000000 + 171817935131427) * 1000000000000000 + 99424393895124) * 1000000000000000 + 179368350192723) * 1000000000000000 + 724045378094472) * 1000000000000000 + 428934225733120) * 1000000000000000 + 139303348760882) * 1000000000000000 + 244590362357486), (((((((((((231875789 * 1000000000000000 + 524796560199546) * 1000000000000000 + 423917709977199) * 1000000000000000 + 335776131509200) * 1000000000000000 + 340581890079310) * 1000000000000000 + 376295800990599) * 1000000000000000 + 591663709510531) * 1000000000000000 + 535223635193628) * 1000000000000000 + 314656439274703) * 1000000000000000 + 712623702455268) * 1000000000000000 + 723116812638083) * 1000000000000000 + 410697807523840))]
def g69C : List ColumnInfo := []
def g69D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g69L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g69D3)
  | _ => emptyPacking
def g69I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g69 : Forest := ⟨69, 3, fun i => (g69Y[i]?).getD (0,0), g69C, [[], [98], [32], [32, 98], [96, 98], [96]], g69L, g69I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g69P3n0 : block g69 3 0 1 = true := by decide +kernel
theorem g69B3 : block g69 3 0 1 = true := g69P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g69T : checkedTables g69 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g69 0 0 0 = true)
  · exact (rfl : block g69 1 0 0 = true)
  · exact (rfl : block g69 2 0 0 = true)
  · exact g69B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g69G : graphValid g69 (boundsBefore K42) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low69 : Lower true (varsX 69) (graphGoal 69) 4 := lower_forest (g:=g69) (i:=0) (hints:=2) (before_sound K42 V42) g69G g69T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K69 := extendKnown K42 4 [(69,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V69 : Known true K69 := extend_ok (m:=69) V42 low69 (by decide +kernel)

def g74Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((((((((((((14773869314 * 1000000000000000 + 660110834547350) * 1000000000000000 + 588906925484765) * 1000000000000000 + 179252979053904) * 1000000000000000 + 200033217282394) * 1000000000000000 + 246363503532306) * 1000000000000000 + 899690058251220) * 1000000000000000 + 711967573180697) * 1000000000000000 + 389870588204715) * 1000000000000000 + 923272275394756) * 1000000000000000 + 998086418563551) * 1000000000000000 + 977856348961723), (((((((((((27701910729 * 1000000000000000 + 790539051339561) * 1000000000000000 + 832418913838533) * 1000000000000000 + 146004711239778) * 1000000000000000 + 188892680412611) * 1000000000000000 + 518088974595694) * 1000000000000000 + 966573795586314) * 1000000000000000 + 348748667038782) * 1000000000000000 + 716611479599759) * 1000000000000000 + 167512952702885) * 1000000000000000 + 264861709856027) * 1000000000000000 + 471803692613872)),
    (0x0, 0x0),
    ((((((((((((23216080351 * 1000000000000000 + 608745597145836) * 1000000000000000 + 639710882904630) * 1000000000000000 + 995968967084706) * 1000000000000000 + 600052198586619) * 1000000000000000 + 529999791265053) * 1000000000000000 + 699512948680489) * 1000000000000000 + 690234757855381) * 1000000000000000 + 612653781464553) * 1000000000000000 + 593713575620332) * 1000000000000000 + 425564372028438) * 1000000000000000 + 822345691225565), (((((((((((14492236 * 1000000000000000 + 845299785012471) * 1000000000000000 + 651494856873574) * 1000000000000000 + 958486008219325) * 1000000000000000 + 21286368129956) * 1000000000000000 + 898518487561912) * 1000000000000000 + 474478981844408) * 1000000000000000 + 220951477199601) * 1000000000000000 + 769666027454668) * 1000000000000000 + 982038981403454) * 1000000000000000 + 295194800789880) * 1000000000000000 + 213168612970240)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((27437185870 * 1000000000000000 + 83062978445079) * 1000000000000000 + 665112861614563) * 1000000000000000 + 904326961100107) * 1000000000000000 + 800061689238732) * 1000000000000000 + 171817935131427) * 1000000000000000 + 99424393895124) * 1000000000000000 + 179368350192723) * 1000000000000000 + 724045378094472) * 1000000000000000 + 428934225733120) * 1000000000000000 + 139303348760882) * 1000000000000000 + 244590362357486), (((((((((((231875789 * 1000000000000000 + 524796560199546) * 1000000000000000 + 423917709977199) * 1000000000000000 + 335776131509200) * 1000000000000000 + 340581890079310) * 1000000000000000 + 376295800990599) * 1000000000000000 + 591663709510531) * 1000000000000000 + 535223635193628) * 1000000000000000 + 314656439274703) * 1000000000000000 + 712623702455268) * 1000000000000000 + 723116812638083) * 1000000000000000 + 410697807523840))]
def g74C : List ColumnInfo := []
def g74D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g74L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g74D3)
  | _ => emptyPacking
def g74I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g74 : Forest := ⟨74, 3, fun i => (g74Y[i]?).getD (0,0), g74C, [[], [99], [49], [49, 99], [97, 99], [97]], g74L, g74I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g74P3n0 : block g74 3 0 1 = true := by decide +kernel
theorem g74B3 : block g74 3 0 1 = true := g74P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g74T : checkedTables g74 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g74 0 0 0 = true)
  · exact (rfl : block g74 1 0 0 = true)
  · exact (rfl : block g74 2 0 0 = true)
  · exact g74B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g74G : graphValid g74 (boundsBefore K69) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low74 : Lower true (varsX 74) (graphGoal 74) 4 := lower_forest (g:=g74) (i:=0) (hints:=16781360) (before_sound K69 V69) g74G g74T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K74 := extendKnown K69 4 [(74,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V74 : Known true K74 := extend_ok (m:=74) V69 low74 (by decide +kernel)

def g97Y : Array (Bits × Bits) := #[((((((((((((14773869314 * 1000000000000000 + 660110834547350) * 1000000000000000 + 588906925484765) * 1000000000000000 + 179252979053904) * 1000000000000000 + 200033217282394) * 1000000000000000 + 246363503532306) * 1000000000000000 + 899690058251220) * 1000000000000000 + 711967573180697) * 1000000000000000 + 389870588204715) * 1000000000000000 + 923272275394756) * 1000000000000000 + 998086418563551) * 1000000000000000 + 977856348961723), (((((((((((27701910729 * 1000000000000000 + 790539051339561) * 1000000000000000 + 832418913838533) * 1000000000000000 + 146004711239778) * 1000000000000000 + 188892680412611) * 1000000000000000 + 518088974595694) * 1000000000000000 + 966573795586314) * 1000000000000000 + 348748667038782) * 1000000000000000 + 716611479599759) * 1000000000000000 + 167512952702885) * 1000000000000000 + 264861709856027) * 1000000000000000 + 471803692613872)),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((23216080351 * 1000000000000000 + 608745597145836) * 1000000000000000 + 639710882904630) * 1000000000000000 + 995968967084706) * 1000000000000000 + 600052198586619) * 1000000000000000 + 529999791265053) * 1000000000000000 + 699512948680489) * 1000000000000000 + 690234757855381) * 1000000000000000 + 612653781464553) * 1000000000000000 + 593713575620332) * 1000000000000000 + 425564372028438) * 1000000000000000 + 822345691225565), (((((((((((14492236 * 1000000000000000 + 845299785012471) * 1000000000000000 + 651494856873574) * 1000000000000000 + 958486008219325) * 1000000000000000 + 21286368129956) * 1000000000000000 + 898518487561912) * 1000000000000000 + 474478981844408) * 1000000000000000 + 220951477199601) * 1000000000000000 + 769666027454668) * 1000000000000000 + 982038981403454) * 1000000000000000 + 295194800789880) * 1000000000000000 + 213168612970240)),
    ((((((((((((27437185870 * 1000000000000000 + 83062978445079) * 1000000000000000 + 665112861614563) * 1000000000000000 + 904326961100107) * 1000000000000000 + 800061689238732) * 1000000000000000 + 171817935131427) * 1000000000000000 + 99424393895124) * 1000000000000000 + 179368350192723) * 1000000000000000 + 724045378094472) * 1000000000000000 + 428934225733120) * 1000000000000000 + 139303348760882) * 1000000000000000 + 244590362357486), (((((((((((231875789 * 1000000000000000 + 524796560199546) * 1000000000000000 + 423917709977199) * 1000000000000000 + 335776131509200) * 1000000000000000 + 340581890079310) * 1000000000000000 + 376295800990599) * 1000000000000000 + 591663709510531) * 1000000000000000 + 535223635193628) * 1000000000000000 + 314656439274703) * 1000000000000000 + 712623702455268) * 1000000000000000 + 723116812638083) * 1000000000000000 + 410697807523840))]
def g97C : List ColumnInfo := []
def g97D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g97L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g97D3)
  | _ => emptyPacking
def g97I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g97 : Forest := ⟨97, 3, fun i => (g97Y[i]?).getD (0,0), g97C, [[], [101], [80], [80, 101], [96, 101], [96]], g97L, g97I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g97P3n0 : block g97 3 0 1 = true := by decide +kernel
theorem g97B3 : block g97 3 0 1 = true := g97P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g97T : checkedTables g97 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g97 0 0 0 = true)
  · exact (rfl : block g97 1 0 0 = true)
  · exact (rfl : block g97 2 0 0 = true)
  · exact g97B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g97G : graphValid g97 (boundsBefore K74) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low97 : Lower true (varsX 97) (graphGoal 97) 4 := lower_forest (g:=g97) (i:=0) (hints:=5) (before_sound K74 V74) g97G g97T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K97 := extendKnown K74 4 [(97,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V97 : Known true K97 := extend_ok (m:=97) V74 low97 (by decide +kernel)

def g98Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((((((((((((14773869314 * 1000000000000000 + 660110834547350) * 1000000000000000 + 588906925484765) * 1000000000000000 + 179252979053904) * 1000000000000000 + 200033217282394) * 1000000000000000 + 246363503532306) * 1000000000000000 + 899690058251220) * 1000000000000000 + 711967573180697) * 1000000000000000 + 389870588204715) * 1000000000000000 + 923272275394756) * 1000000000000000 + 998086418563551) * 1000000000000000 + 977856348961723), (((((((((((27701910729 * 1000000000000000 + 790539051339561) * 1000000000000000 + 832418913838533) * 1000000000000000 + 146004711239778) * 1000000000000000 + 188892680412611) * 1000000000000000 + 518088974595694) * 1000000000000000 + 966573795586314) * 1000000000000000 + 348748667038782) * 1000000000000000 + 716611479599759) * 1000000000000000 + 167512952702885) * 1000000000000000 + 264861709856027) * 1000000000000000 + 471803692613872)),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((23216080351 * 1000000000000000 + 608745597145836) * 1000000000000000 + 639710882904630) * 1000000000000000 + 995968967084706) * 1000000000000000 + 600052198586619) * 1000000000000000 + 529999791265053) * 1000000000000000 + 699512948680489) * 1000000000000000 + 690234757855381) * 1000000000000000 + 612653781464553) * 1000000000000000 + 593713575620332) * 1000000000000000 + 425564372028438) * 1000000000000000 + 822345691225565), (((((((((((14492236 * 1000000000000000 + 845299785012471) * 1000000000000000 + 651494856873574) * 1000000000000000 + 958486008219325) * 1000000000000000 + 21286368129956) * 1000000000000000 + 898518487561912) * 1000000000000000 + 474478981844408) * 1000000000000000 + 220951477199601) * 1000000000000000 + 769666027454668) * 1000000000000000 + 982038981403454) * 1000000000000000 + 295194800789880) * 1000000000000000 + 213168612970240)),
    ((((((((((((27437185870 * 1000000000000000 + 83062978445079) * 1000000000000000 + 665112861614563) * 1000000000000000 + 904326961100107) * 1000000000000000 + 800061689238732) * 1000000000000000 + 171817935131427) * 1000000000000000 + 99424393895124) * 1000000000000000 + 179368350192723) * 1000000000000000 + 724045378094472) * 1000000000000000 + 428934225733120) * 1000000000000000 + 139303348760882) * 1000000000000000 + 244590362357486), (((((((((((231875789 * 1000000000000000 + 524796560199546) * 1000000000000000 + 423917709977199) * 1000000000000000 + 335776131509200) * 1000000000000000 + 340581890079310) * 1000000000000000 + 376295800990599) * 1000000000000000 + 591663709510531) * 1000000000000000 + 535223635193628) * 1000000000000000 + 314656439274703) * 1000000000000000 + 712623702455268) * 1000000000000000 + 723116812638083) * 1000000000000000 + 410697807523840))]
def g98C : List ColumnInfo := []
def g98D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g98L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g98D3)
  | _ => emptyPacking
def g98I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g98 : Forest := ⟨98, 3, fun i => (g98Y[i]?).getD (0,0), g98C, [[], [101], [81], [81, 101], [97, 101], [97]], g98L, g98I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g98P3n0 : block g98 3 0 1 = true := by decide +kernel
theorem g98B3 : block g98 3 0 1 = true := g98P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g98T : checkedTables g98 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g98 0 0 0 = true)
  · exact (rfl : block g98 1 0 0 = true)
  · exact (rfl : block g98 2 0 0 = true)
  · exact g98B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g98G : graphValid g98 (boundsBefore K97) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low98 : Lower true (varsX 98) (graphGoal 98) 4 := lower_forest (g:=g98) (i:=0) (hints:=17825872) (before_sound K97 V97) g98G g98T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K98 := extendKnown K97 4 [(98,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V98 : Known true K98 := extend_ok (m:=98) V97 low98 (by decide +kernel)

def g100Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((14773869314 * 1000000000000000 + 660110834547350) * 1000000000000000 + 588906925484765) * 1000000000000000 + 179252979053904) * 1000000000000000 + 200033217282394) * 1000000000000000 + 246363503532306) * 1000000000000000 + 899690058251220) * 1000000000000000 + 711967573180697) * 1000000000000000 + 389870588204715) * 1000000000000000 + 923272275394756) * 1000000000000000 + 998086418563551) * 1000000000000000 + 977856348961723), (((((((((((27701910729 * 1000000000000000 + 790539051339561) * 1000000000000000 + 832418913838533) * 1000000000000000 + 146004711239778) * 1000000000000000 + 188892680412611) * 1000000000000000 + 518088974595694) * 1000000000000000 + 966573795586314) * 1000000000000000 + 348748667038782) * 1000000000000000 + 716611479599759) * 1000000000000000 + 167512952702885) * 1000000000000000 + 264861709856027) * 1000000000000000 + 471803692613872)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((23216080351 * 1000000000000000 + 608745597145836) * 1000000000000000 + 639710882904630) * 1000000000000000 + 995968967084706) * 1000000000000000 + 600052198586619) * 1000000000000000 + 529999791265053) * 1000000000000000 + 699512948680489) * 1000000000000000 + 690234757855381) * 1000000000000000 + 612653781464553) * 1000000000000000 + 593713575620332) * 1000000000000000 + 425564372028438) * 1000000000000000 + 822345691225565), (((((((((((14492236 * 1000000000000000 + 845299785012471) * 1000000000000000 + 651494856873574) * 1000000000000000 + 958486008219325) * 1000000000000000 + 21286368129956) * 1000000000000000 + 898518487561912) * 1000000000000000 + 474478981844408) * 1000000000000000 + 220951477199601) * 1000000000000000 + 769666027454668) * 1000000000000000 + 982038981403454) * 1000000000000000 + 295194800789880) * 1000000000000000 + 213168612970240)),
    ((((((((((((27437185870 * 1000000000000000 + 83062978445079) * 1000000000000000 + 665112861614563) * 1000000000000000 + 904326961100107) * 1000000000000000 + 800061689238732) * 1000000000000000 + 171817935131427) * 1000000000000000 + 99424393895124) * 1000000000000000 + 179368350192723) * 1000000000000000 + 724045378094472) * 1000000000000000 + 428934225733120) * 1000000000000000 + 139303348760882) * 1000000000000000 + 244590362357486), (((((((((((231875789 * 1000000000000000 + 524796560199546) * 1000000000000000 + 423917709977199) * 1000000000000000 + 335776131509200) * 1000000000000000 + 340581890079310) * 1000000000000000 + 376295800990599) * 1000000000000000 + 591663709510531) * 1000000000000000 + 535223635193628) * 1000000000000000 + 314656439274703) * 1000000000000000 + 712623702455268) * 1000000000000000 + 723116812638083) * 1000000000000000 + 410697807523840))]
def g100C : List ColumnInfo := []
def g100D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g100L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g100D3)
  | _ => emptyPacking
def g100I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g100 : Forest := ⟨100, 3, fun i => (g100Y[i]?).getD (0,0), g100C, [[], [101], [82], [82, 101], [98, 101], [98]], g100L, g100I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g100P3n0 : block g100 3 0 1 = true := by decide +kernel
theorem g100B3 : block g100 3 0 1 = true := g100P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g100T : checkedTables g100 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g100 0 0 0 = true)
  · exact (rfl : block g100 1 0 0 = true)
  · exact (rfl : block g100 2 0 0 = true)
  · exact g100B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g100G : graphValid g100 (boundsBefore K98) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low100 : Lower true (varsX 100) (graphGoal 100) 4 := lower_forest (g:=g100) (i:=0) (hints:=35652864) (before_sound K98 V98) g100G g100T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K100 := extendKnown K98 4 [(100,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V100 : Known true K100 := extend_ok (m:=100) V98 low100 (by decide +kernel)

def g104Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((14773869314 * 1000000000000000 + 660110834547350) * 1000000000000000 + 588906925484765) * 1000000000000000 + 179252979053904) * 1000000000000000 + 200033217282394) * 1000000000000000 + 246363503532306) * 1000000000000000 + 899690058251220) * 1000000000000000 + 711967573180697) * 1000000000000000 + 389870588204715) * 1000000000000000 + 923272275394756) * 1000000000000000 + 998086418563551) * 1000000000000000 + 977856348961723), (((((((((((27701910729 * 1000000000000000 + 790539051339561) * 1000000000000000 + 832418913838533) * 1000000000000000 + 146004711239778) * 1000000000000000 + 188892680412611) * 1000000000000000 + 518088974595694) * 1000000000000000 + 966573795586314) * 1000000000000000 + 348748667038782) * 1000000000000000 + 716611479599759) * 1000000000000000 + 167512952702885) * 1000000000000000 + 264861709856027) * 1000000000000000 + 471803692613872)),
    (0x0, 0x0),
    ((((((((((((23216080351 * 1000000000000000 + 608745597145836) * 1000000000000000 + 639710882904630) * 1000000000000000 + 995968967084706) * 1000000000000000 + 600052198586619) * 1000000000000000 + 529999791265053) * 1000000000000000 + 699512948680489) * 1000000000000000 + 690234757855381) * 1000000000000000 + 612653781464553) * 1000000000000000 + 593713575620332) * 1000000000000000 + 425564372028438) * 1000000000000000 + 822345691225565), (((((((((((14492236 * 1000000000000000 + 845299785012471) * 1000000000000000 + 651494856873574) * 1000000000000000 + 958486008219325) * 1000000000000000 + 21286368129956) * 1000000000000000 + 898518487561912) * 1000000000000000 + 474478981844408) * 1000000000000000 + 220951477199601) * 1000000000000000 + 769666027454668) * 1000000000000000 + 982038981403454) * 1000000000000000 + 295194800789880) * 1000000000000000 + 213168612970240)),
    ((((((((((((27437185870 * 1000000000000000 + 83062978445079) * 1000000000000000 + 665112861614563) * 1000000000000000 + 904326961100107) * 1000000000000000 + 800061689238732) * 1000000000000000 + 171817935131427) * 1000000000000000 + 99424393895124) * 1000000000000000 + 179368350192723) * 1000000000000000 + 724045378094472) * 1000000000000000 + 428934225733120) * 1000000000000000 + 139303348760882) * 1000000000000000 + 244590362357486), (((((((((((231875789 * 1000000000000000 + 524796560199546) * 1000000000000000 + 423917709977199) * 1000000000000000 + 335776131509200) * 1000000000000000 + 340581890079310) * 1000000000000000 + 376295800990599) * 1000000000000000 + 591663709510531) * 1000000000000000 + 535223635193628) * 1000000000000000 + 314656439274703) * 1000000000000000 + 712623702455268) * 1000000000000000 + 723116812638083) * 1000000000000000 + 410697807523840))]
def g104C : List ColumnInfo := []
def g104D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g104L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g104D3)
  | _ => emptyPacking
def g104I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g104 : Forest := ⟨104, 3, fun i => (g104Y[i]?).getD (0,0), g104C, [[], [101], [83], [83, 101], [99, 101], [99]], g104L, g104I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g104P3n0 : block g104 3 0 1 = true := by decide +kernel
theorem g104B3 : block g104 3 0 1 = true := g104P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g104T : checkedTables g104 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g104 0 0 0 = true)
  · exact (rfl : block g104 1 0 0 = true)
  · exact (rfl : block g104 2 0 0 = true)
  · exact g104B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g104G : graphValid g104 (boundsBefore K100) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low104 : Lower true (varsX 104) (graphGoal 104) 4 := lower_forest (g:=g104) (i:=0) (hints:=53497856) (before_sound K100 V100) g104G g104T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K104 := extendKnown K100 4 [(104,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V104 : Known true K104 := extend_ok (m:=104) V100 low104 (by decide +kernel)

def g39Y : Array (Bits × Bits) := #[((((((((((((21683761225 * 1000000000000000 + 39301616263234) * 1000000000000000 + 719530712551025) * 1000000000000000 + 214167777476376) * 1000000000000000 + 27446013623866) * 1000000000000000 + 310709643149178) * 1000000000000000 + 424202629527231) * 1000000000000000 + 964727357897305) * 1000000000000000 + 366737653920815) * 1000000000000000 + 934352654688977) * 1000000000000000 + 981535839378990) * 1000000000000000 + 182763721568087), (((((((((((31410960987 * 1000000000000000 + 87867940869430) * 1000000000000000 + 457258817117474) * 1000000000000000 + 871094659614229) * 1000000000000000 + 562676886604295) * 1000000000000000 + 496339180979372) * 1000000000000000 + 708665904710518) * 1000000000000000 + 460065441816468) * 1000000000000000 + 774060158386079) * 1000000000000000 + 721337880035237) * 1000000000000000 + 792298914621754) * 1000000000000000 + 699316650573312)),
    ((((((((((((6629035574 * 1000000000000000 + 512015065543331) * 1000000000000000 + 757113674979884) * 1000000000000000 + 851188434828492) * 1000000000000000 + 99819209879296) * 1000000000000000 + 272131233762748) * 1000000000000000 + 832541946741182) * 1000000000000000 + 343502363700033) * 1000000000000000 + 354974082770078) * 1000000000000000 + 14216383004916) * 1000000000000000 + 125783813753005) * 1000000000000000 + 570159194879386), (((((((((((941 * 1000000000000000 + 651450232446484) * 1000000000000000 + 160928532481775) * 1000000000000000 + 825485005921680) * 1000000000000000 + 492385356542325) * 1000000000000000 + 668922285484427) * 1000000000000000 + 133422223426161) * 1000000000000000 + 548923332743388) * 1000000000000000 + 103291598390560) * 1000000000000000 + 159962970272975) * 1000000000000000 + 451390755185273) * 1000000000000000 + 319841939062784)),
    ((((((((((((24719487796 * 1000000000000000 + 544803842540087) * 1000000000000000 + 580265012308168) * 1000000000000000 + 744151266323068) * 1000000000000000 + 671288455531207) * 1000000000000000 + 594208993190063) * 1000000000000000 + 403590997661044) * 1000000000000000 + 439789188002928) * 1000000000000000 + 118080925469730) * 1000000000000000 + 165162026345434) * 1000000000000000 + 898950856892048) * 1000000000000000 + 808350642587619), (((((((((((943 * 1000000000000000 + 487007074349703) * 1000000000000000 + 605575463094446) * 1000000000000000 + 717893717101141) * 1000000000000000 + 525471785332712) * 1000000000000000 + 850401484026997) * 1000000000000000 + 633622299731268) * 1000000000000000 + 319561210202004) * 1000000000000000 + 70199198410281) * 1000000000000000 + 180187123500221) * 1000000000000000 + 879395446549615) * 1000000000000000 + 356211969916928)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((30914848146 * 1000000000000000 + 556032875758154) * 1000000000000000 + 642988073037033) * 1000000000000000 + 91056345602033) * 1000000000000000 + 250558745138026) * 1000000000000000 + 540126034089828) * 1000000000000000 + 667648891811682) * 1000000000000000 + 143997004545015) * 1000000000000000 + 365720255161391) * 1000000000000000 + 860691356256571) * 1000000000000000 + 465103953857474) * 1000000000000000 + 574854563035644), (((((((((((482123 * 1000000000000000 + 699770951907801) * 1000000000000000 + 130553991092866) * 1000000000000000 + 307077145734198) * 1000000000000000 + 934260612590014) * 1000000000000000 + 533424227628202) * 1000000000000000 + 82425225640550) * 1000000000000000 + 415309721626033) * 1000000000000000 + 96098768157406) * 1000000000000000 + 820610726787844) * 1000000000000000 + 741208460628397) * 1000000000000000 + 541580198641664)),
    (0x0, 0x0)]
def g39C : List ColumnInfo := [(2,0,37,0,4)]
def g39D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g39L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g39D4)
  | _ => emptyPacking
def g39I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g39 : Forest := ⟨39, 4, fun i => (g39Y[i]?).getD (0,0), g39C, [[], [32]], g39L, g39I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39P4n0 : block g39 4 0 1 = true := by decide +kernel
theorem g39B4 : block g39 4 0 1 = true := g39P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39T : checkedTables g39 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g39 0 0 0 = true)
  · exact (rfl : block g39 1 0 0 = true)
  · exact (rfl : block g39 2 0 0 = true)
  · exact (rfl : block g39 3 0 0 = true)
  · exact g39B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39G : graphValid g39 (boundsBefore K104) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low39 : Lower true (varsX 39) (graphGoal 39) 5 := lower_forest (g:=g39) (i:=0) (hints:=82) (before_sound K104 V104) g39G g39T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K39 := extendKnown K104 5 [(39,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V39 : Known true K39 := extend_ok (m:=39) V104 low39 (by decide +kernel)

def g43Y : Array (Bits × Bits) := #[((((((((((((21435946811 * 1000000000000000 + 38852454934512) * 1000000000000000 + 37021790121870) * 1000000000000000 + 640291574305217) * 1000000000000000 + 444275202039593) * 1000000000000000 + 552872961513187) * 1000000000000000 + 813640313761206) * 1000000000000000 + 456559045235621) * 1000000000000000 + 876832080733149) * 1000000000000000 + 466531481492532) * 1000000000000000 + 518889715500373) * 1000000000000000 + 152103564750166), (((((((((((31410961928 * 1000000000000000 + 735719056009875) * 1000000000000000 + 381341930381328) * 1000000000000000 + 125600669664491) * 1000000000000000 + 669970364363260) * 1000000000000000 + 368474775173959) * 1000000000000000 + 40858141479347) * 1000000000000000 + 660095343616519) * 1000000000000000 + 619950976292637) * 1000000000000000 + 156534385360995) * 1000000000000000 + 301559087396419) * 1000000000000000 + 538265049398784)),
    ((((((((((((6876849988 * 1000000000000000 + 512464226872054) * 1000000000000000 + 439622597409039) * 1000000000000000 + 425064637999650) * 1000000000000000 + 682990021463569) * 1000000000000000 + 29967915398739) * 1000000000000000 + 443104262507207) * 1000000000000000 + 851670676361716) * 1000000000000000 + 844879655957744) * 1000000000000000 + 482037556201361) * 1000000000000000 + 588429937631622) * 1000000000000000 + 600819351697307), ((((((((((3599117306039 * 1000000000000000 + 236845419217922) * 1000000000000000 + 570978995871418) * 1000000000000000 + 385091878783360) * 1000000000000000 + 796786691289840) * 1000000000000000 + 801229986657332) * 1000000000000000 + 348893430943337) * 1000000000000000 + 257400780484002) * 1000000000000000 + 724766464947217) * 1000000000000000 + 942130582410608) * 1000000000000000 + 480893540237312)),
    (0x0, 0x0),
    ((((((((((((24719487796 * 1000000000000000 + 544803842540087) * 1000000000000000 + 580265012308168) * 1000000000000000 + 744151266323068) * 1000000000000000 + 671288455531207) * 1000000000000000 + 594208993190063) * 1000000000000000 + 403590997661044) * 1000000000000000 + 439789188002928) * 1000000000000000 + 118080925469730) * 1000000000000000 + 165162026345434) * 1000000000000000 + 898950856892048) * 1000000000000000 + 808350642587619), (((((((((((943 * 1000000000000000 + 487007074349703) * 1000000000000000 + 605575463094446) * 1000000000000000 + 717893717101141) * 1000000000000000 + 525471785332712) * 1000000000000000 + 850401484026997) * 1000000000000000 + 633622299731268) * 1000000000000000 + 319561210202004) * 1000000000000000 + 70199198410281) * 1000000000000000 + 180187123500221) * 1000000000000000 + 879395446549615) * 1000000000000000 + 356211969916928)),
    (0x0, 0x0),
    ((((((((((((30914848146 * 1000000000000000 + 556032875758154) * 1000000000000000 + 642988073037033) * 1000000000000000 + 91056345602033) * 1000000000000000 + 250558745138026) * 1000000000000000 + 540126034089828) * 1000000000000000 + 667648891811682) * 1000000000000000 + 143997004545015) * 1000000000000000 + 365720255161391) * 1000000000000000 + 860691356256571) * 1000000000000000 + 465103953857474) * 1000000000000000 + 574854563035644), (((((((((((482123 * 1000000000000000 + 699770951907801) * 1000000000000000 + 130553991092866) * 1000000000000000 + 307077145734198) * 1000000000000000 + 934260612590014) * 1000000000000000 + 533424227628202) * 1000000000000000 + 82425225640550) * 1000000000000000 + 415309721626033) * 1000000000000000 + 96098768157406) * 1000000000000000 + 820610726787844) * 1000000000000000 + 741208460628397) * 1000000000000000 + 541580198641664)),
    (0x0, 0x0)]
def g43C : List ColumnInfo := [(1,0,42,0,4)]
def g43D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g43L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g43D4)
  | _ => emptyPacking
def g43I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g43 : Forest := ⟨43, 4, fun i => (g43Y[i]?).getD (0,0), g43C, [[], [49]], g43L, g43I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43P4n0 : block g43 4 0 1 = true := by decide +kernel
theorem g43B4 : block g43 4 0 1 = true := g43P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43T : checkedTables g43 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g43 0 0 0 = true)
  · exact (rfl : block g43 1 0 0 = true)
  · exact (rfl : block g43 2 0 0 = true)
  · exact (rfl : block g43 3 0 0 = true)
  · exact g43B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43G : graphValid g43 (boundsBefore K39) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low43 : Lower true (varsX 43) (graphGoal 43) 5 := lower_forest (g:=g43) (i:=0) (hints:=4149) (before_sound K39 V39) g43G g43T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K43 := extendKnown K39 5 [(43,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V43 : Known true K43 := extend_ok (m:=43) V39 low43 (by decide +kernel)

def g45Y : Array (Bits × Bits) := #[((((((((((((21683761225 * 1000000000000000 + 39301616263234) * 1000000000000000 + 719530712551025) * 1000000000000000 + 214167777476376) * 1000000000000000 + 27446013623866) * 1000000000000000 + 310709643149178) * 1000000000000000 + 424202629527231) * 1000000000000000 + 964727357897305) * 1000000000000000 + 366737653920815) * 1000000000000000 + 934352654688977) * 1000000000000000 + 981535839378990) * 1000000000000000 + 182763721568087), (((((((((((31410960988 * 1000000000000000 + 923431798595858) * 1000000000000000 + 555388877202305) * 1000000000000000 + 456624187549775) * 1000000000000000 + 231991564671063) * 1000000000000000 + 498085020245705) * 1000000000000000 + 81772862081234) * 1000000000000000 + 65691415631699) * 1000000000000000 + 433477311584132) * 1000000000000000 + 130889063408580) * 1000000000000000 + 161711267940113) * 1000000000000000 + 516351191252480)),
    (0x0, 0x0),
    ((((((((((((6876849988 * 1000000000000000 + 512464226872054) * 1000000000000000 + 439622597409039) * 1000000000000000 + 425064637999650) * 1000000000000000 + 682990021463569) * 1000000000000000 + 29967915398739) * 1000000000000000 + 443104262507207) * 1000000000000000 + 851670676361716) * 1000000000000000 + 844879655957744) * 1000000000000000 + 482037556201361) * 1000000000000000 + 588429937631622) * 1000000000000000 + 600819351697307), (((((((((((941 * 1000000000000000 + 647858130963653) * 1000000000000000 + 577566242736012) * 1000000000000000 + 947626826806346) * 1000000000000000 + 743521727035345) * 1000000000000000 + 692402234918348) * 1000000000000000 + 205099117834438) * 1000000000000000 + 35017998156665) * 1000000000000000 + 538400371084888) * 1000000000000000 + 824523535471853) * 1000000000000000 + 450667834728681) * 1000000000000000 + 619612908650496)),
    ((((((((((((24471673382 * 1000000000000000 + 544354681211364) * 1000000000000000 + 897756089879014) * 1000000000000000 + 170275063151910) * 1000000000000000 + 88117643946934) * 1000000000000000 + 836372311554072) * 1000000000000000 + 793028681895018) * 1000000000000000 + 931620875341244) * 1000000000000000 + 628175352282063) * 1000000000000000 + 697340853148989) * 1000000000000000 + 436304733013431) * 1000000000000000 + 777690485769698), (((((((((((943 * 1000000000000000 + 490599175832534) * 1000000000000000 + 188937752840209) * 1000000000000000 + 595751896216475) * 1000000000000000 + 274335414839692) * 1000000000000000 + 826921534593076) * 1000000000000000 + 561945405322991) * 1000000000000000 + 833466544788726) * 1000000000000000 + 635090425715952) * 1000000000000000 + 515626558301343) * 1000000000000000 + 880118367006207) * 1000000000000000 + 56441000329216)),
    (0x0, 0x0),
    ((((((((((((30914848146 * 1000000000000000 + 556032875758154) * 1000000000000000 + 642988073037033) * 1000000000000000 + 91056345602033) * 1000000000000000 + 250558745138026) * 1000000000000000 + 540126034089828) * 1000000000000000 + 667648891811682) * 1000000000000000 + 143997004545015) * 1000000000000000 + 365720255161391) * 1000000000000000 + 860691356256571) * 1000000000000000 + 465103953857474) * 1000000000000000 + 574854563035644), (((((((((((482123 * 1000000000000000 + 699770951907801) * 1000000000000000 + 130553991092866) * 1000000000000000 + 307077145734198) * 1000000000000000 + 934260612590014) * 1000000000000000 + 533424227628202) * 1000000000000000 + 82425225640550) * 1000000000000000 + 415309721626033) * 1000000000000000 + 96098768157406) * 1000000000000000 + 820610726787844) * 1000000000000000 + 741208460628397) * 1000000000000000 + 541580198641664)),
    (0x0, 0x0)]
def g45C : List ColumnInfo := [(8,0,37,0,4)]
def g45D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g45L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g45D4)
  | _ => emptyPacking
def g45I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g45 : Forest := ⟨45, 4, fun i => (g45Y[i]?).getD (0,0), g45C, [[], [32]], g45L, g45I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45P4n0 : block g45 4 0 1 = true := by decide +kernel
theorem g45B4 : block g45 4 0 1 = true := g45P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45T : checkedTables g45 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g45 0 0 0 = true)
  · exact (rfl : block g45 1 0 0 = true)
  · exact (rfl : block g45 2 0 0 = true)
  · exact (rfl : block g45 3 0 0 = true)
  · exact g45B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45G : graphValid g45 (boundsBefore K43) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low45 : Lower true (varsX 45) (graphGoal 45) 5 := lower_forest (g:=g45) (i:=0) (hints:=20482) (before_sound K43 V43) g45G g45T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K45 := extendKnown K43 5 [(45,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V45 : Known true K45 := extend_ok (m:=45) V43 low45 (by decide +kernel)

def g46Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((((((((((((21683761225 * 1000000000000000 + 39301616263234) * 1000000000000000 + 719530712551025) * 1000000000000000 + 214167777476376) * 1000000000000000 + 27446013623866) * 1000000000000000 + 310709643149178) * 1000000000000000 + 424202629527231) * 1000000000000000 + 964727357897305) * 1000000000000000 + 366737653920815) * 1000000000000000 + 934352654688977) * 1000000000000000 + 981535839378990) * 1000000000000000 + 182763721568087), (((((((((((31410960987 * 1000000000000000 + 87867940869430) * 1000000000000000 + 457258817117474) * 1000000000000000 + 871094659614229) * 1000000000000000 + 562676886604295) * 1000000000000000 + 496339180979372) * 1000000000000000 + 708665904710518) * 1000000000000000 + 460065441816468) * 1000000000000000 + 774060158386079) * 1000000000000000 + 721337880035237) * 1000000000000000 + 792298914621754) * 1000000000000000 + 699316650573312)),
    ((((((((((((6629035574 * 1000000000000000 + 512015065543331) * 1000000000000000 + 757113674979884) * 1000000000000000 + 851188434828492) * 1000000000000000 + 99819209879296) * 1000000000000000 + 272131233762748) * 1000000000000000 + 832541946741182) * 1000000000000000 + 343502363700033) * 1000000000000000 + 354974082770078) * 1000000000000000 + 14216383004916) * 1000000000000000 + 125783813753005) * 1000000000000000 + 570159194879386), (((((((((((941 * 1000000000000000 + 651450232446484) * 1000000000000000 + 160928532481775) * 1000000000000000 + 825485005921680) * 1000000000000000 + 492385356542325) * 1000000000000000 + 668922285484427) * 1000000000000000 + 133422223426161) * 1000000000000000 + 548923332743388) * 1000000000000000 + 103291598390560) * 1000000000000000 + 159962970272975) * 1000000000000000 + 451390755185273) * 1000000000000000 + 319841939062784)),
    ((((((((((((24719487796 * 1000000000000000 + 544803842540087) * 1000000000000000 + 580265012308168) * 1000000000000000 + 744151266323068) * 1000000000000000 + 671288455531207) * 1000000000000000 + 594208993190063) * 1000000000000000 + 403590997661044) * 1000000000000000 + 439789188002928) * 1000000000000000 + 118080925469730) * 1000000000000000 + 165162026345434) * 1000000000000000 + 898950856892048) * 1000000000000000 + 808350642587619), (((((((((((943 * 1000000000000000 + 487007074349703) * 1000000000000000 + 605575463094446) * 1000000000000000 + 717893717101141) * 1000000000000000 + 525471785332712) * 1000000000000000 + 850401484026997) * 1000000000000000 + 633622299731268) * 1000000000000000 + 319561210202004) * 1000000000000000 + 70199198410281) * 1000000000000000 + 180187123500221) * 1000000000000000 + 879395446549615) * 1000000000000000 + 356211969916928)),
    (0x0, 0x0),
    ((((((((((((30914848146 * 1000000000000000 + 556032875758154) * 1000000000000000 + 642988073037033) * 1000000000000000 + 91056345602033) * 1000000000000000 + 250558745138026) * 1000000000000000 + 540126034089828) * 1000000000000000 + 667648891811682) * 1000000000000000 + 143997004545015) * 1000000000000000 + 365720255161391) * 1000000000000000 + 860691356256571) * 1000000000000000 + 465103953857474) * 1000000000000000 + 574854563035644), (((((((((((482123 * 1000000000000000 + 699770951907801) * 1000000000000000 + 130553991092866) * 1000000000000000 + 307077145734198) * 1000000000000000 + 934260612590014) * 1000000000000000 + 533424227628202) * 1000000000000000 + 82425225640550) * 1000000000000000 + 415309721626033) * 1000000000000000 + 96098768157406) * 1000000000000000 + 820610726787844) * 1000000000000000 + 741208460628397) * 1000000000000000 + 541580198641664)),
    (0x0, 0x0)]
def g46C : List ColumnInfo := [(4,0,42,0,4)]
def g46D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g46L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g46D4)
  | _ => emptyPacking
def g46I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g46 : Forest := ⟨46, 4, fun i => (g46Y[i]?).getD (0,0), g46C, [[], [49]], g46L, g46I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g46P4n0 : block g46 4 0 1 = true := by decide +kernel
theorem g46B4 : block g46 4 0 1 = true := g46P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g46T : checkedTables g46 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g46 0 0 0 = true)
  · exact (rfl : block g46 1 0 0 = true)
  · exact (rfl : block g46 2 0 0 = true)
  · exact (rfl : block g46 3 0 0 = true)
  · exact g46B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g46G : graphValid g46 (boundsBefore K45) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low46 : Lower true (varsX 46) (graphGoal 46) 5 := lower_forest (g:=g46) (i:=0) (hints:=1054000) (before_sound K45 V45) g46G g46T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K46 := extendKnown K45 5 [(46,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V46 : Known true K46 := extend_ok (m:=46) V45 low46 (by decide +kernel)

def g71Y : Array (Bits × Bits) := #[((((((((((((21683761225 * 1000000000000000 + 39301616263234) * 1000000000000000 + 719530712551025) * 1000000000000000 + 214167777476376) * 1000000000000000 + 27446013623866) * 1000000000000000 + 310709643149178) * 1000000000000000 + 424202629527231) * 1000000000000000 + 964727357897305) * 1000000000000000 + 366737653920815) * 1000000000000000 + 934352654688977) * 1000000000000000 + 981535839378990) * 1000000000000000 + 182763721568087), (((((((((((31410960987 * 1000000000000000 + 87867940869430) * 1000000000000000 + 457258817117474) * 1000000000000000 + 871094659614229) * 1000000000000000 + 562676886604295) * 1000000000000000 + 496339180979372) * 1000000000000000 + 708665904710518) * 1000000000000000 + 460065441816468) * 1000000000000000 + 774060158386079) * 1000000000000000 + 721337880035237) * 1000000000000000 + 792298914621754) * 1000000000000000 + 699316650573312)),
    ((((((((((((6629035574 * 1000000000000000 + 512015065543331) * 1000000000000000 + 757113674979884) * 1000000000000000 + 851188434828492) * 1000000000000000 + 99819209879296) * 1000000000000000 + 272131233762748) * 1000000000000000 + 832541946741182) * 1000000000000000 + 343502363700033) * 1000000000000000 + 354974082770078) * 1000000000000000 + 14216383004916) * 1000000000000000 + 125783813753005) * 1000000000000000 + 570159194879386), (((((((((((941 * 1000000000000000 + 651450232446484) * 1000000000000000 + 160928532481775) * 1000000000000000 + 825485005921680) * 1000000000000000 + 492385356542325) * 1000000000000000 + 668922285484427) * 1000000000000000 + 133422223426161) * 1000000000000000 + 548923332743388) * 1000000000000000 + 103291598390560) * 1000000000000000 + 159962970272975) * 1000000000000000 + 451390755185273) * 1000000000000000 + 319841939062784)),
    ((((((((((((24719487796 * 1000000000000000 + 544803842540087) * 1000000000000000 + 580265012308168) * 1000000000000000 + 744151266323068) * 1000000000000000 + 671288455531207) * 1000000000000000 + 594208993190063) * 1000000000000000 + 403590997661044) * 1000000000000000 + 439789188002928) * 1000000000000000 + 118080925469730) * 1000000000000000 + 165162026345434) * 1000000000000000 + 898950856892048) * 1000000000000000 + 808350642587619), (((((((((((943 * 1000000000000000 + 487007074349703) * 1000000000000000 + 605575463094446) * 1000000000000000 + 717893717101141) * 1000000000000000 + 525471785332712) * 1000000000000000 + 850401484026997) * 1000000000000000 + 633622299731268) * 1000000000000000 + 319561210202004) * 1000000000000000 + 70199198410281) * 1000000000000000 + 180187123500221) * 1000000000000000 + 879395446549615) * 1000000000000000 + 356211969916928)),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((30914848146 * 1000000000000000 + 556032875758154) * 1000000000000000 + 642988073037033) * 1000000000000000 + 91056345602033) * 1000000000000000 + 250558745138026) * 1000000000000000 + 540126034089828) * 1000000000000000 + 667648891811682) * 1000000000000000 + 143997004545015) * 1000000000000000 + 365720255161391) * 1000000000000000 + 860691356256571) * 1000000000000000 + 465103953857474) * 1000000000000000 + 574854563035644), (((((((((((482123 * 1000000000000000 + 699770951907801) * 1000000000000000 + 130553991092866) * 1000000000000000 + 307077145734198) * 1000000000000000 + 934260612590014) * 1000000000000000 + 533424227628202) * 1000000000000000 + 82425225640550) * 1000000000000000 + 415309721626033) * 1000000000000000 + 96098768157406) * 1000000000000000 + 820610726787844) * 1000000000000000 + 741208460628397) * 1000000000000000 + 541580198641664))]
def g71C : List ColumnInfo := [(2,0,69,0,4)]
def g71D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g71L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g71D4)
  | _ => emptyPacking
def g71I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g71 : Forest := ⟨71, 4, fun i => (g71Y[i]?).getD (0,0), g71C, [[], [32]], g71L, g71I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g71P4n0 : block g71 4 0 1 = true := by decide +kernel
theorem g71B4 : block g71 4 0 1 = true := g71P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g71T : checkedTables g71 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g71 0 0 0 = true)
  · exact (rfl : block g71 1 0 0 = true)
  · exact (rfl : block g71 2 0 0 = true)
  · exact (rfl : block g71 3 0 0 = true)
  · exact g71B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g71G : graphValid g71 (boundsBefore K46) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low71 : Lower true (varsX 71) (graphGoal 71) 5 := lower_forest (g:=g71) (i:=0) (hints:=98) (before_sound K46 V46) g71G g71T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K71 := extendKnown K46 5 [(71,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V71 : Known true K71 := extend_ok (m:=71) V46 low71 (by decide +kernel)

def g75Y : Array (Bits × Bits) := #[((((((((((((21435946811 * 1000000000000000 + 38852454934512) * 1000000000000000 + 37021790121870) * 1000000000000000 + 640291574305217) * 1000000000000000 + 444275202039593) * 1000000000000000 + 552872961513187) * 1000000000000000 + 813640313761206) * 1000000000000000 + 456559045235621) * 1000000000000000 + 876832080733149) * 1000000000000000 + 466531481492532) * 1000000000000000 + 518889715500373) * 1000000000000000 + 152103564750166), (((((((((((31410961928 * 1000000000000000 + 735719056009875) * 1000000000000000 + 381341930381328) * 1000000000000000 + 125600669664491) * 1000000000000000 + 669970364363260) * 1000000000000000 + 368474775173959) * 1000000000000000 + 40858141479347) * 1000000000000000 + 660095343616519) * 1000000000000000 + 619950976292637) * 1000000000000000 + 156534385360995) * 1000000000000000 + 301559087396419) * 1000000000000000 + 538265049398784)),
    ((((((((((((6876849988 * 1000000000000000 + 512464226872054) * 1000000000000000 + 439622597409039) * 1000000000000000 + 425064637999650) * 1000000000000000 + 682990021463569) * 1000000000000000 + 29967915398739) * 1000000000000000 + 443104262507207) * 1000000000000000 + 851670676361716) * 1000000000000000 + 844879655957744) * 1000000000000000 + 482037556201361) * 1000000000000000 + 588429937631622) * 1000000000000000 + 600819351697307), ((((((((((3599117306039 * 1000000000000000 + 236845419217922) * 1000000000000000 + 570978995871418) * 1000000000000000 + 385091878783360) * 1000000000000000 + 796786691289840) * 1000000000000000 + 801229986657332) * 1000000000000000 + 348893430943337) * 1000000000000000 + 257400780484002) * 1000000000000000 + 724766464947217) * 1000000000000000 + 942130582410608) * 1000000000000000 + 480893540237312)),
    (0x0, 0x0),
    ((((((((((((24719487796 * 1000000000000000 + 544803842540087) * 1000000000000000 + 580265012308168) * 1000000000000000 + 744151266323068) * 1000000000000000 + 671288455531207) * 1000000000000000 + 594208993190063) * 1000000000000000 + 403590997661044) * 1000000000000000 + 439789188002928) * 1000000000000000 + 118080925469730) * 1000000000000000 + 165162026345434) * 1000000000000000 + 898950856892048) * 1000000000000000 + 808350642587619), (((((((((((943 * 1000000000000000 + 487007074349703) * 1000000000000000 + 605575463094446) * 1000000000000000 + 717893717101141) * 1000000000000000 + 525471785332712) * 1000000000000000 + 850401484026997) * 1000000000000000 + 633622299731268) * 1000000000000000 + 319561210202004) * 1000000000000000 + 70199198410281) * 1000000000000000 + 180187123500221) * 1000000000000000 + 879395446549615) * 1000000000000000 + 356211969916928)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((30914848146 * 1000000000000000 + 556032875758154) * 1000000000000000 + 642988073037033) * 1000000000000000 + 91056345602033) * 1000000000000000 + 250558745138026) * 1000000000000000 + 540126034089828) * 1000000000000000 + 667648891811682) * 1000000000000000 + 143997004545015) * 1000000000000000 + 365720255161391) * 1000000000000000 + 860691356256571) * 1000000000000000 + 465103953857474) * 1000000000000000 + 574854563035644), (((((((((((482123 * 1000000000000000 + 699770951907801) * 1000000000000000 + 130553991092866) * 1000000000000000 + 307077145734198) * 1000000000000000 + 934260612590014) * 1000000000000000 + 533424227628202) * 1000000000000000 + 82425225640550) * 1000000000000000 + 415309721626033) * 1000000000000000 + 96098768157406) * 1000000000000000 + 820610726787844) * 1000000000000000 + 741208460628397) * 1000000000000000 + 541580198641664))]
def g75C : List ColumnInfo := [(1,0,74,0,4)]
def g75D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g75L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g75D4)
  | _ => emptyPacking
def g75I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g75 : Forest := ⟨75, 4, fun i => (g75Y[i]?).getD (0,0), g75C, [[], [49]], g75L, g75I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g75P4n0 : block g75 4 0 1 = true := by decide +kernel
theorem g75B4 : block g75 4 0 1 = true := g75P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g75T : checkedTables g75 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g75 0 0 0 = true)
  · exact (rfl : block g75 1 0 0 = true)
  · exact (rfl : block g75 2 0 0 = true)
  · exact (rfl : block g75 3 0 0 = true)
  · exact g75B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g75G : graphValid g75 (boundsBefore K71) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low75 : Lower true (varsX 75) (graphGoal 75) 5 := lower_forest (g:=g75) (i:=0) (hints:=4150) (before_sound K71 V71) g75G g75T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K75 := extendKnown K71 5 [(75,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V75 : Known true K75 := extend_ok (m:=75) V71 low75 (by decide +kernel)

def g77Y : Array (Bits × Bits) := #[((((((((((((21683761225 * 1000000000000000 + 39301616263234) * 1000000000000000 + 719530712551025) * 1000000000000000 + 214167777476376) * 1000000000000000 + 27446013623866) * 1000000000000000 + 310709643149178) * 1000000000000000 + 424202629527231) * 1000000000000000 + 964727357897305) * 1000000000000000 + 366737653920815) * 1000000000000000 + 934352654688977) * 1000000000000000 + 981535839378990) * 1000000000000000 + 182763721568087), (((((((((((31410960988 * 1000000000000000 + 923431798595858) * 1000000000000000 + 555388877202305) * 1000000000000000 + 456624187549775) * 1000000000000000 + 231991564671063) * 1000000000000000 + 498085020245705) * 1000000000000000 + 81772862081234) * 1000000000000000 + 65691415631699) * 1000000000000000 + 433477311584132) * 1000000000000000 + 130889063408580) * 1000000000000000 + 161711267940113) * 1000000000000000 + 516351191252480)),
    (0x0, 0x0),
    ((((((((((((6876849988 * 1000000000000000 + 512464226872054) * 1000000000000000 + 439622597409039) * 1000000000000000 + 425064637999650) * 1000000000000000 + 682990021463569) * 1000000000000000 + 29967915398739) * 1000000000000000 + 443104262507207) * 1000000000000000 + 851670676361716) * 1000000000000000 + 844879655957744) * 1000000000000000 + 482037556201361) * 1000000000000000 + 588429937631622) * 1000000000000000 + 600819351697307), (((((((((((941 * 1000000000000000 + 647858130963653) * 1000000000000000 + 577566242736012) * 1000000000000000 + 947626826806346) * 1000000000000000 + 743521727035345) * 1000000000000000 + 692402234918348) * 1000000000000000 + 205099117834438) * 1000000000000000 + 35017998156665) * 1000000000000000 + 538400371084888) * 1000000000000000 + 824523535471853) * 1000000000000000 + 450667834728681) * 1000000000000000 + 619612908650496)),
    ((((((((((((24471673382 * 1000000000000000 + 544354681211364) * 1000000000000000 + 897756089879014) * 1000000000000000 + 170275063151910) * 1000000000000000 + 88117643946934) * 1000000000000000 + 836372311554072) * 1000000000000000 + 793028681895018) * 1000000000000000 + 931620875341244) * 1000000000000000 + 628175352282063) * 1000000000000000 + 697340853148989) * 1000000000000000 + 436304733013431) * 1000000000000000 + 777690485769698), (((((((((((943 * 1000000000000000 + 490599175832534) * 1000000000000000 + 188937752840209) * 1000000000000000 + 595751896216475) * 1000000000000000 + 274335414839692) * 1000000000000000 + 826921534593076) * 1000000000000000 + 561945405322991) * 1000000000000000 + 833466544788726) * 1000000000000000 + 635090425715952) * 1000000000000000 + 515626558301343) * 1000000000000000 + 880118367006207) * 1000000000000000 + 56441000329216)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((30914848146 * 1000000000000000 + 556032875758154) * 1000000000000000 + 642988073037033) * 1000000000000000 + 91056345602033) * 1000000000000000 + 250558745138026) * 1000000000000000 + 540126034089828) * 1000000000000000 + 667648891811682) * 1000000000000000 + 143997004545015) * 1000000000000000 + 365720255161391) * 1000000000000000 + 860691356256571) * 1000000000000000 + 465103953857474) * 1000000000000000 + 574854563035644), (((((((((((482123 * 1000000000000000 + 699770951907801) * 1000000000000000 + 130553991092866) * 1000000000000000 + 307077145734198) * 1000000000000000 + 934260612590014) * 1000000000000000 + 533424227628202) * 1000000000000000 + 82425225640550) * 1000000000000000 + 415309721626033) * 1000000000000000 + 96098768157406) * 1000000000000000 + 820610726787844) * 1000000000000000 + 741208460628397) * 1000000000000000 + 541580198641664))]
def g77C : List ColumnInfo := [(8,0,69,0,4)]
def g77D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g77L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g77D4)
  | _ => emptyPacking
def g77I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g77 : Forest := ⟨77, 4, fun i => (g77Y[i]?).getD (0,0), g77C, [[], [32]], g77L, g77I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g77P4n0 : block g77 4 0 1 = true := by decide +kernel
theorem g77B4 : block g77 4 0 1 = true := g77P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g77T : checkedTables g77 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g77 0 0 0 = true)
  · exact (rfl : block g77 1 0 0 = true)
  · exact (rfl : block g77 2 0 0 = true)
  · exact (rfl : block g77 3 0 0 = true)
  · exact g77B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g77G : graphValid g77 (boundsBefore K75) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low77 : Lower true (varsX 77) (graphGoal 77) 5 := lower_forest (g:=g77) (i:=0) (hints:=24578) (before_sound K75 V75) g77G g77T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K77 := extendKnown K75 5 [(77,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V77 : Known true K77 := extend_ok (m:=77) V75 low77 (by decide +kernel)

def g78Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((((((((((((21683761225 * 1000000000000000 + 39301616263234) * 1000000000000000 + 719530712551025) * 1000000000000000 + 214167777476376) * 1000000000000000 + 27446013623866) * 1000000000000000 + 310709643149178) * 1000000000000000 + 424202629527231) * 1000000000000000 + 964727357897305) * 1000000000000000 + 366737653920815) * 1000000000000000 + 934352654688977) * 1000000000000000 + 981535839378990) * 1000000000000000 + 182763721568087), (((((((((((31410960987 * 1000000000000000 + 87867940869430) * 1000000000000000 + 457258817117474) * 1000000000000000 + 871094659614229) * 1000000000000000 + 562676886604295) * 1000000000000000 + 496339180979372) * 1000000000000000 + 708665904710518) * 1000000000000000 + 460065441816468) * 1000000000000000 + 774060158386079) * 1000000000000000 + 721337880035237) * 1000000000000000 + 792298914621754) * 1000000000000000 + 699316650573312)),
    ((((((((((((6629035574 * 1000000000000000 + 512015065543331) * 1000000000000000 + 757113674979884) * 1000000000000000 + 851188434828492) * 1000000000000000 + 99819209879296) * 1000000000000000 + 272131233762748) * 1000000000000000 + 832541946741182) * 1000000000000000 + 343502363700033) * 1000000000000000 + 354974082770078) * 1000000000000000 + 14216383004916) * 1000000000000000 + 125783813753005) * 1000000000000000 + 570159194879386), (((((((((((941 * 1000000000000000 + 651450232446484) * 1000000000000000 + 160928532481775) * 1000000000000000 + 825485005921680) * 1000000000000000 + 492385356542325) * 1000000000000000 + 668922285484427) * 1000000000000000 + 133422223426161) * 1000000000000000 + 548923332743388) * 1000000000000000 + 103291598390560) * 1000000000000000 + 159962970272975) * 1000000000000000 + 451390755185273) * 1000000000000000 + 319841939062784)),
    ((((((((((((24719487796 * 1000000000000000 + 544803842540087) * 1000000000000000 + 580265012308168) * 1000000000000000 + 744151266323068) * 1000000000000000 + 671288455531207) * 1000000000000000 + 594208993190063) * 1000000000000000 + 403590997661044) * 1000000000000000 + 439789188002928) * 1000000000000000 + 118080925469730) * 1000000000000000 + 165162026345434) * 1000000000000000 + 898950856892048) * 1000000000000000 + 808350642587619), (((((((((((943 * 1000000000000000 + 487007074349703) * 1000000000000000 + 605575463094446) * 1000000000000000 + 717893717101141) * 1000000000000000 + 525471785332712) * 1000000000000000 + 850401484026997) * 1000000000000000 + 633622299731268) * 1000000000000000 + 319561210202004) * 1000000000000000 + 70199198410281) * 1000000000000000 + 180187123500221) * 1000000000000000 + 879395446549615) * 1000000000000000 + 356211969916928)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((30914848146 * 1000000000000000 + 556032875758154) * 1000000000000000 + 642988073037033) * 1000000000000000 + 91056345602033) * 1000000000000000 + 250558745138026) * 1000000000000000 + 540126034089828) * 1000000000000000 + 667648891811682) * 1000000000000000 + 143997004545015) * 1000000000000000 + 365720255161391) * 1000000000000000 + 860691356256571) * 1000000000000000 + 465103953857474) * 1000000000000000 + 574854563035644), (((((((((((482123 * 1000000000000000 + 699770951907801) * 1000000000000000 + 130553991092866) * 1000000000000000 + 307077145734198) * 1000000000000000 + 934260612590014) * 1000000000000000 + 533424227628202) * 1000000000000000 + 82425225640550) * 1000000000000000 + 415309721626033) * 1000000000000000 + 96098768157406) * 1000000000000000 + 820610726787844) * 1000000000000000 + 741208460628397) * 1000000000000000 + 541580198641664))]
def g78C : List ColumnInfo := [(4,0,74,0,4)]
def g78D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g78L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g78D4)
  | _ => emptyPacking
def g78I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g78 : Forest := ⟨78, 4, fun i => (g78Y[i]?).getD (0,0), g78C, [[], [49]], g78L, g78I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g78P4n0 : block g78 4 0 1 = true := by decide +kernel
theorem g78B4 : block g78 4 0 1 = true := g78P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g78T : checkedTables g78 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g78 0 0 0 = true)
  · exact (rfl : block g78 1 0 0 = true)
  · exact (rfl : block g78 2 0 0 = true)
  · exact (rfl : block g78 3 0 0 = true)
  · exact g78B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g78G : graphValid g78 (boundsBefore K77) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low78 : Lower true (varsX 78) (graphGoal 78) 5 := lower_forest (g:=g78) (i:=0) (hints:=16782896) (before_sound K77 V77) g78G g78T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K78 := extendKnown K77 5 [(78,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V78 : Known true K78 := extend_ok (m:=78) V77 low78 (by decide +kernel)

def g101Y : Array (Bits × Bits) := #[((((((((((((21203477036 * 1000000000000000 + 498372483248395) * 1000000000000000 + 900681898429352) * 1000000000000000 + 774885722258604) * 1000000000000000 + 220370096546335) * 1000000000000000 + 241570622523685) * 1000000000000000 + 629989953795544) * 1000000000000000 + 276754354278808) * 1000000000000000 + 138927255665432) * 1000000000000000 + 546730012107835) * 1000000000000000 + 694441147167244) * 1000000000000000 + 498891466005851), (((((((((((15450602 * 1000000000000000 + 167219390724917) * 1000000000000000 + 281213823738848) * 1000000000000000 + 812780343233786) * 1000000000000000 + 849690485479054) * 1000000000000000 + 530455824959633) * 1000000000000000 + 523653773608666) * 1000000000000000 + 483455958968388) * 1000000000000000 + 775262473221630) * 1000000000000000 + 990874704097596) * 1000000000000000 + 540827728414769) * 1000000000000000 + 343123901380608)),
    (0x0, 0x0),
    ((((((((((((25441079303 * 1000000000000000 + 457201119579585) * 1000000000000000 + 161649688487443) * 1000000000000000 + 701449316641432) * 1000000000000000 + 489065506067630) * 1000000000000000 + 541490644822365) * 1000000000000000 + 325553226837104) * 1000000000000000 + 547965654842187) * 1000000000000000 + 737808413982229) * 1000000000000000 + 423319379954332) * 1000000000000000 + 397779494595271) * 1000000000000000 + 481164450459245), (((((((((((31642833238 * 1000000000000000 + 465312204630591) * 1000000000000000 + 925911017162368) * 1000000000000000 + 574142942795468) * 1000000000000000 + 166114261103678) * 1000000000000000 + 373529517329456) * 1000000000000000 + 442928350548958) * 1000000000000000 + 117803967260211) * 1000000000000000 + 737545157900269) * 1000000000000000 + 311393991877715) * 1000000000000000 + 615187793447614) * 1000000000000000 + 717750027485184)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((29910667095 * 1000000000000000 + 979469279797518) * 1000000000000000 + 360261700629006) * 1000000000000000 + 759029166191203) * 1000000000000000 + 911156649686806) * 1000000000000000 + 970968332575352) * 1000000000000000 + 303720328694808) * 1000000000000000 + 629644727334219) * 1000000000000000 + 504511533520748) * 1000000000000000 + 756656340931111) * 1000000000000000 + 767358992429942) * 1000000000000000 + 276335590995854), ((((((((((1798686823716 * 1000000000000000 + 781885004285864) * 1000000000000000 + 278643723671881) * 1000000000000000 + 56301503773975) * 1000000000000000 + 475397782229172) * 1000000000000000 + 976799266590230) * 1000000000000000 + 839048589868873) * 1000000000000000 + 352996118922632) * 1000000000000000 + 9864508988204) * 1000000000000000 + 726960695877301) * 1000000000000000 + 940742736838656)),
    ((((((((((((31426305862 * 1000000000000000 + 993940835857578) * 1000000000000000 + 752870618241024) * 1000000000000000 + 681668699948565) * 1000000000000000 + 846675445792963) * 1000000000000000 + 684078413543493) * 1000000000000000 + 216732010293614) * 1000000000000000 + 858034170601413) * 1000000000000000 + 667615013502668) * 1000000000000000 + 807407282715625) * 1000000000000000 + 186801175086681) * 1000000000000000 + 853936877406192), (((((((((((3 * 1000000000000000 + 683710614971969) * 1000000000000000 + 300488777450042) * 1000000000000000 + 662346080012403) * 1000000000000000 + 305479729101773) * 1000000000000000 + 614658005346256) * 1000000000000000 + 484897976792758) * 1000000000000000 + 371512051452626) * 1000000000000000 + 936051553550356) * 1000000000000000 + 202514407843280) * 1000000000000000 + 815505156714374) * 1000000000000000 + 641125045567488))]
def g101C : List ColumnInfo := [(1,0,100,0,4), (4,0,97,0,4), (32,0,69,0,4), (64,0,37,0,4)]
def g101D3 (j : Nat) : Nat := if j = 0 then (39662448890354 * 1000000000000000 + 765805536938241) else 0
def g101D4 (j : Nat) : Nat := if j = 0 then ((31336 * 1000000000000000 + 984033248299526) * 1000000000000000 + 492588897208577) else 0
def g101D5 (j : Nat) : Nat := if j = 0 then 0x1a2047d01 else 0
def g101D6 (j : Nat) : Nat := if j = 0 then 0x7208f else 0
def g101L : Nat → Packing
  | 3 => (2, 3, 2, 0, 0, 5, 0, g101D3)
  | 4 => (3, 2, 2, 0, 0, 5, 0, g101D4)
  | 5 => (1, 1, 2, 0, 0, 1, 0, g101D5)
  | 6 => (1, 0, 2, 0, 0, 1, 0, g101D6)
  | _ => emptyPacking
def g101I : Nat → Nat → Option (Nat × Nat)
  | 4, tag => lookupShort 1 3 1 3 1 0 (fun j => if j=0 then 0x206 else 0) tag
  | 5, tag => lookupShort 4 13 1 7 2 3 (fun j => if j=0 then 0x3cca13100c1600c68 else 0) tag
  | 6, tag => lookupShort 3 13 2 8 1 5 (fun j => if j=0 then ((973 * 1000000000000000 + 573052008353642) * 1000000000000000 + 528387350136322) else 0) tag
  | _, _ => none
def g101 : Forest := ⟨101, 6, fun i => (g101Y[i]?).getD (0,0), g101C, [[], [101], [82], [82, 101], [98, 101], [98], [32], [32, 101], [32, 82], [32, 82, 101], [32, 98, 101], [32, 98], [80, 82], [80, 82, 101], [80], [80, 101], [80, 98], [80, 98, 101], [96, 98, 101], [96, 98], [96, 101], [96], [96, 82, 101], [96, 82]], g101L, g101I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g101P3n0 : block g101 3 0 2 = true := by decide +kernel
theorem g101B3 : block g101 3 0 2 = true := g101P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g101P4n0 : block g101 4 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g101P4n2 : block g101 4 2 1 = true := by decide +kernel
theorem g101B4 : block g101 4 0 3 = true := (@block_merge g101 4 0 2 1 g101P4n0 g101P4n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g101P5n0 : block g101 5 0 1 = true := by decide +kernel
theorem g101B5 : block g101 5 0 1 = true := g101P5n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g101P6n0 : block g101 6 0 1 = true := by decide +kernel
theorem g101B6 : block g101 6 0 1 = true := g101P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g101T : checkedTables g101 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g101 0 0 0 = true)
  · exact (rfl : block g101 1 0 0 = true)
  · exact (rfl : block g101 2 0 0 = true)
  · exact g101B3
  · exact g101B4
  · exact g101B5
  · exact g101B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g101G : graphValid g101 (boundsBefore K78) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low101 : Lower true (varsX 101) (graphGoal 101) 7 := lower_forest (g:=g101) (i:=0) (hints:=2) (before_sound K78 V78) g101G g101T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K101 := extendKnown K78 7 [(101,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V101 : Known true K101 := extend_ok (m:=101) V78 low101 (by decide +kernel)

def g105Y : Array (Bits × Bits) := #[((((((((((((22436228012 * 1000000000000000 + 418475817023102) * 1000000000000000 + 591029578920097) * 1000000000000000 + 936653560565732) * 1000000000000000 + 184801178319513) * 1000000000000000 + 675353037412908) * 1000000000000000 + 467271244725879) * 1000000000000000 + 799280457804787) * 1000000000000000 + 615534512878967) * 1000000000000000 + 415945537622955) * 1000000000000000 + 223319341136521) * 1000000000000000 + 122634798905005), (((((((((((3953425656 * 1000000000000000 + 323569931103960) * 1000000000000000 + 897456367487798) * 1000000000000000 + 914994229654436) * 1000000000000000 + 448812641283295) * 1000000000000000 + 462499592768686) * 1000000000000000 + 274670902787940) * 1000000000000000 + 236946532644560) * 1000000000000000 + 832904347647789) * 1000000000000000 + 291676476130198) * 1000000000000000 + 687356089430385) * 1000000000000000 + 587226818903040)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((26923473614 * 1000000000000000 + 902170980427723) * 1000000000000000 + 109235494704117) * 1000000000000000 + 523984272678878) * 1000000000000000 + 621761413983416) * 1000000000000000 + 410423644895490) * 1000000000000000 + 160725493671055) * 1000000000000000 + 759136549365745) * 1000000000000000 + 138641415454760) * 1000000000000000 + 899134645147546) * 1000000000000000 + 267983209363825) * 1000000000000000 + 347161758686006), (((((((((((3957282649 * 1000000000000000 + 607247726859083) * 1000000000000000 + 651434471016619) * 1000000000000000 + 419630550207849) * 1000000000000000 + 778007478984325) * 1000000000000000 + 345148303434095) * 1000000000000000 + 77323438875945) * 1000000000000000 + 278886606003880) * 1000000000000000 + 544982775028557) * 1000000000000000 + 407366010647054) * 1000000000000000 + 572290782142019) * 1000000000000000 + 815762952192000)),
    (0x0, 0x0),
    ((((((((((((31441665738 * 1000000000000000 + 782305420821341) * 1000000000000000 + 10325589217682) * 1000000000000000 + 73986231082460) * 1000000000000000 + 551390340927759) * 1000000000000000 + 854011980705537) * 1000000000000000 + 934824254677922) * 1000000000000000 + 587681303627123) * 1000000000000000 + 58459400117283) * 1000000000000000 + 992552643068858) * 1000000000000000 + 630196483578904) * 1000000000000000 + 83582007844807), (((((((((((27701004964 * 1000000000000000 + 987711326120285) * 1000000000000000 + 511007357542782) * 1000000000000000 + 407082714716980) * 1000000000000000 + 233857991392399) * 1000000000000000 + 511366671386341) * 1000000000000000 + 266789645532060) * 1000000000000000 + 567376983681684) * 1000000000000000 + 105219632777540) * 1000000000000000 + 658400992199844) * 1000000000000000 + 316677516348196) * 1000000000000000 + 734832071409664)),
    ((((((((((((3930208217 * 1000000000000000 + 347788177602667) * 1000000000000000 + 626290698652210) * 1000000000000000 + 259248278885307) * 1000000000000000 + 568923792615969) * 1000000000000000 + 981751497588192) * 1000000000000000 + 241853031834740) * 1000000000000000 + 323460162953390) * 1000000000000000 + 382307425014660) * 1000000000000000 + 499069080383607) * 1000000000000000 + 328774560447363) * 1000000000000000 + 10447750980600), ((((((((((3595616259232 * 1000000000000000 + 570237193060040) * 1000000000000000 + 686980086691695) * 1000000000000000 + 406806003620146) * 1000000000000000 + 621544717584209) * 1000000000000000 + 787685182486254) * 1000000000000000 + 16290783105535) * 1000000000000000 + 193374611147061) * 1000000000000000 + 519847254707143) * 1000000000000000 + 951853098533658) * 1000000000000000 + 983851116986368))]
def g105C : List ColumnInfo := [(1,0,104,0,4)]
def g105D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g105L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g105D4)
  | _ => emptyPacking
def g105I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g105 : Forest := ⟨105, 4, fun i => (g105Y[i]?).getD (0,0), g105C, [[], [101], [48], [48, 101]], g105L, g105I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g105P4n0 : block g105 4 0 1 = true := by decide +kernel
theorem g105B4 : block g105 4 0 1 = true := g105P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g105T : checkedTables g105 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g105 0 0 0 = true)
  · exact (rfl : block g105 1 0 0 = true)
  · exact (rfl : block g105 2 0 0 = true)
  · exact (rfl : block g105 3 0 0 = true)
  · exact g105B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g105G : graphValid g105 (boundsBefore K101) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low105 : Lower true (varsX 105) (graphGoal 105) 5 := lower_forest (g:=g105) (i:=0) (hints:=20485) (before_sound K101 V101) g105G g105T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K105 := extendKnown K101 5 [(105,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V105 : Known true K105 := extend_ok (m:=105) V101 low105 (by decide +kernel)

def g106Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((((((((((((21203477036 * 1000000000000000 + 498372483248395) * 1000000000000000 + 900681898429352) * 1000000000000000 + 774885722258604) * 1000000000000000 + 220370096546335) * 1000000000000000 + 241570622523685) * 1000000000000000 + 629989953795544) * 1000000000000000 + 276754354278808) * 1000000000000000 + 138927255665432) * 1000000000000000 + 546730012107835) * 1000000000000000 + 694441147167244) * 1000000000000000 + 498891466005851), (((((((((((15450602 * 1000000000000000 + 167219390724917) * 1000000000000000 + 281213823738848) * 1000000000000000 + 812780343233786) * 1000000000000000 + 849690485479054) * 1000000000000000 + 530455824959633) * 1000000000000000 + 523653773608666) * 1000000000000000 + 483455958968388) * 1000000000000000 + 775262473221630) * 1000000000000000 + 990874704097596) * 1000000000000000 + 540827728414769) * 1000000000000000 + 343123901380608)),
    (0x0, 0x0),
    ((((((((((((25441079303 * 1000000000000000 + 457201119579585) * 1000000000000000 + 161649688487443) * 1000000000000000 + 701449316641432) * 1000000000000000 + 489065506067630) * 1000000000000000 + 541490644822365) * 1000000000000000 + 325553226837104) * 1000000000000000 + 547965654842187) * 1000000000000000 + 737808413982229) * 1000000000000000 + 423319379954332) * 1000000000000000 + 397779494595271) * 1000000000000000 + 481164450459245), (((((((((((31642833238 * 1000000000000000 + 465312204630591) * 1000000000000000 + 925911017162368) * 1000000000000000 + 574142942795468) * 1000000000000000 + 166114261103678) * 1000000000000000 + 373529517329456) * 1000000000000000 + 442928350548958) * 1000000000000000 + 117803967260211) * 1000000000000000 + 737545157900269) * 1000000000000000 + 311393991877715) * 1000000000000000 + 615187793447614) * 1000000000000000 + 717750027485184)),
    (0x0, 0x0),
    ((((((((((((29910667095 * 1000000000000000 + 979469279797518) * 1000000000000000 + 360261700629006) * 1000000000000000 + 759029166191203) * 1000000000000000 + 911156649686806) * 1000000000000000 + 970968332575352) * 1000000000000000 + 303720328694808) * 1000000000000000 + 629644727334219) * 1000000000000000 + 504511533520748) * 1000000000000000 + 756656340931111) * 1000000000000000 + 767358992429942) * 1000000000000000 + 276335590995854), ((((((((((1798686823716 * 1000000000000000 + 781885004285864) * 1000000000000000 + 278643723671881) * 1000000000000000 + 56301503773975) * 1000000000000000 + 475397782229172) * 1000000000000000 + 976799266590230) * 1000000000000000 + 839048589868873) * 1000000000000000 + 352996118922632) * 1000000000000000 + 9864508988204) * 1000000000000000 + 726960695877301) * 1000000000000000 + 940742736838656)),
    ((((((((((((31426305862 * 1000000000000000 + 993940835857578) * 1000000000000000 + 752870618241024) * 1000000000000000 + 681668699948565) * 1000000000000000 + 846675445792963) * 1000000000000000 + 684078413543493) * 1000000000000000 + 216732010293614) * 1000000000000000 + 858034170601413) * 1000000000000000 + 667615013502668) * 1000000000000000 + 807407282715625) * 1000000000000000 + 186801175086681) * 1000000000000000 + 853936877406192), (((((((((((3 * 1000000000000000 + 683710614971969) * 1000000000000000 + 300488777450042) * 1000000000000000 + 662346080012403) * 1000000000000000 + 305479729101773) * 1000000000000000 + 614658005346256) * 1000000000000000 + 484897976792758) * 1000000000000000 + 371512051452626) * 1000000000000000 + 936051553550356) * 1000000000000000 + 202514407843280) * 1000000000000000 + 815505156714374) * 1000000000000000 + 641125045567488))]
def g106C : List ColumnInfo := [(2,0,104,0,4), (8,0,98,0,4), (32,0,74,0,4), (64,0,42,0,4)]
def g106D3 (j : Nat) : Nat := if j = 0 then (39662448890354 * 1000000000000000 + 765805536938241) else 0
def g106D4 (j : Nat) : Nat := if j = 0 then ((31336 * 1000000000000000 + 984033248299526) * 1000000000000000 + 492588897208577) else 0
def g106D5 (j : Nat) : Nat := if j = 0 then 0x1a2047d01 else 0
def g106D6 (j : Nat) : Nat := if j = 0 then 0x7208f else 0
def g106L : Nat → Packing
  | 3 => (2, 3, 2, 0, 0, 5, 0, g106D3)
  | 4 => (3, 2, 2, 0, 0, 5, 0, g106D4)
  | 5 => (1, 1, 2, 0, 0, 1, 0, g106D5)
  | 6 => (1, 0, 2, 0, 0, 1, 0, g106D6)
  | _ => emptyPacking
def g106I : Nat → Nat → Option (Nat × Nat)
  | 4, tag => lookupShort 1 3 1 3 1 0 (fun j => if j=0 then 0x180 else 0) tag
  | 5, tag => lookupShort 4 16 3 7 2 3 (fun j => if j=0 then ((1083161 * 1000000000000000 + 863001911744370) * 1000000000000000 + 637837709609472) else 0) tag
  | 6, tag => lookupShort 3 9 1 8 1 5 (fun j => if j=0 then 0x70600c00432d00621 else 0) tag
  | _, _ => none
def g106 : Forest := ⟨106, 6, fun i => (g106Y[i]?).getD (0,0), g106C, [[], [101], [83], [83, 101], [99, 101], [99], [49], [49, 101], [49, 83], [49, 83, 101], [49, 99, 101], [49, 99], [81, 83], [81, 83, 101], [81], [81, 101], [81, 99], [81, 99, 101], [97, 99, 101], [97, 99], [97, 101], [97], [97, 83, 101], [97, 83]], g106L, g106I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g106P3n0 : block g106 3 0 2 = true := by decide +kernel
theorem g106B3 : block g106 3 0 2 = true := g106P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g106P4n0 : block g106 4 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g106P4n2 : block g106 4 2 1 = true := by decide +kernel
theorem g106B4 : block g106 4 0 3 = true := (@block_merge g106 4 0 2 1 g106P4n0 g106P4n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g106P5n0 : block g106 5 0 1 = true := by decide +kernel
theorem g106B5 : block g106 5 0 1 = true := g106P5n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g106P6n0 : block g106 6 0 1 = true := by decide +kernel
theorem g106B6 : block g106 6 0 1 = true := g106P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g106T : checkedTables g106 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g106 0 0 0 = true)
  · exact (rfl : block g106 1 0 0 = true)
  · exact (rfl : block g106 2 0 0 = true)
  · exact g106B3
  · exact g106B4
  · exact g106B5
  · exact g106B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g106G : graphValid g106 (boundsBefore K105) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low106 : Lower true (varsX 106) (graphGoal 106) 7 := lower_forest (g:=g106) (i:=0) (hints:=17829936) (before_sound K105 V105) g106G g106T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K106 := extendKnown K105 7 [(106,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V106 : Known true K106 := extend_ok (m:=106) V105 low106 (by decide +kernel)

def g108Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((22436228012 * 1000000000000000 + 418475817023102) * 1000000000000000 + 591029578920097) * 1000000000000000 + 936653560565732) * 1000000000000000 + 184801178319513) * 1000000000000000 + 675353037412908) * 1000000000000000 + 467271244725879) * 1000000000000000 + 799280457804787) * 1000000000000000 + 615534512878967) * 1000000000000000 + 415945537622955) * 1000000000000000 + 223319341136521) * 1000000000000000 + 122634798905005), (((((((((((3953425656 * 1000000000000000 + 323569931103960) * 1000000000000000 + 897456367487798) * 1000000000000000 + 914994229654436) * 1000000000000000 + 448812641283295) * 1000000000000000 + 462499592768686) * 1000000000000000 + 274670902787940) * 1000000000000000 + 236946532644560) * 1000000000000000 + 832904347647789) * 1000000000000000 + 291676476130198) * 1000000000000000 + 687356089430385) * 1000000000000000 + 587226818903040)),
    ((((((((((((26923473614 * 1000000000000000 + 902170980427723) * 1000000000000000 + 109235494704117) * 1000000000000000 + 523984272678878) * 1000000000000000 + 621761413983416) * 1000000000000000 + 410423644895490) * 1000000000000000 + 160725493671055) * 1000000000000000 + 759136549365745) * 1000000000000000 + 138641415454760) * 1000000000000000 + 899134645147546) * 1000000000000000 + 267983209363825) * 1000000000000000 + 347161758686006), (((((((((((3957282649 * 1000000000000000 + 607247726859083) * 1000000000000000 + 651434471016619) * 1000000000000000 + 419630550207849) * 1000000000000000 + 778007478984325) * 1000000000000000 + 345148303434095) * 1000000000000000 + 77323438875945) * 1000000000000000 + 278886606003880) * 1000000000000000 + 544982775028557) * 1000000000000000 + 407366010647054) * 1000000000000000 + 572290782142019) * 1000000000000000 + 815762952192000)),
    (0x0, 0x0),
    ((((((((((((31441665738 * 1000000000000000 + 782305420821341) * 1000000000000000 + 10325589217682) * 1000000000000000 + 73986231082460) * 1000000000000000 + 551390340927759) * 1000000000000000 + 854011980705537) * 1000000000000000 + 934824254677922) * 1000000000000000 + 587681303627123) * 1000000000000000 + 58459400117283) * 1000000000000000 + 992552643068858) * 1000000000000000 + 630196483578904) * 1000000000000000 + 83582007844807), (((((((((((27701004964 * 1000000000000000 + 987711326120285) * 1000000000000000 + 511007357542782) * 1000000000000000 + 407082714716980) * 1000000000000000 + 233857991392399) * 1000000000000000 + 511366671386341) * 1000000000000000 + 266789645532060) * 1000000000000000 + 567376983681684) * 1000000000000000 + 105219632777540) * 1000000000000000 + 658400992199844) * 1000000000000000 + 316677516348196) * 1000000000000000 + 734832071409664)),
    ((((((((((((3930208217 * 1000000000000000 + 347788177602667) * 1000000000000000 + 626290698652210) * 1000000000000000 + 259248278885307) * 1000000000000000 + 568923792615969) * 1000000000000000 + 981751497588192) * 1000000000000000 + 241853031834740) * 1000000000000000 + 323460162953390) * 1000000000000000 + 382307425014660) * 1000000000000000 + 499069080383607) * 1000000000000000 + 328774560447363) * 1000000000000000 + 10447750980600), ((((((((((3595616259232 * 1000000000000000 + 570237193060040) * 1000000000000000 + 686980086691695) * 1000000000000000 + 406806003620146) * 1000000000000000 + 621544717584209) * 1000000000000000 + 787685182486254) * 1000000000000000 + 16290783105535) * 1000000000000000 + 193374611147061) * 1000000000000000 + 519847254707143) * 1000000000000000 + 951853098533658) * 1000000000000000 + 983851116986368))]
def g108C : List ColumnInfo := [(4,0,104,0,4)]
def g108D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g108L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g108D4)
  | _ => emptyPacking
def g108I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g108 : Forest := ⟨108, 4, fun i => (g108Y[i]?).getD (0,0), g108C, [[], [101], [50], [50, 101]], g108L, g108I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g108P4n0 : block g108 4 0 1 = true := by decide +kernel
theorem g108B4 : block g108 4 0 1 = true := g108P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g108T : checkedTables g108 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g108 0 0 0 = true)
  · exact (rfl : block g108 1 0 0 = true)
  · exact (rfl : block g108 2 0 0 = true)
  · exact (rfl : block g108 3 0 0 = true)
  · exact g108B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g108G : graphValid g108 (boundsBefore K106) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low108 : Lower true (varsX 108) (graphGoal 108) 5 := lower_forest (g:=g108) (i:=0) (hints:=35673344) (before_sound K106 V106) g108G g108T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K108 := extendKnown K106 5 [(108,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V108 : Known true K108 := extend_ok (m:=108) V106 low108 (by decide +kernel)

def g47Y : Array (Bits × Bits) := #[((((((((((((11310213331 * 1000000000000000 + 287217988829123) * 1000000000000000 + 591826826537988) * 1000000000000000 + 128768524602943) * 1000000000000000 + 518311304576940) * 1000000000000000 + 693966893541666) * 1000000000000000 + 196178789687234) * 1000000000000000 + 137851447854388) * 1000000000000000 + 379024605777572) * 1000000000000000 + 164659221371447) * 1000000000000000 + 928324403783525) * 1000000000000000 + 16062491536091), ((((((((((878693890 * 1000000000000000 + 999769086129500) * 1000000000000000 + 151655120617105) * 1000000000000000 + 219936524608967) * 1000000000000000 + 36464386673045) * 1000000000000000 + 115963999033030) * 1000000000000000 + 896126139164444) * 1000000000000000 + 618593997795512) * 1000000000000000 + 709443693126424) * 1000000000000000 + 807530623128229) * 1000000000000000 + 605476417929216)),
    ((((((((((((13584622520 * 1000000000000000 + 566725660645250) * 1000000000000000 + 612695406209065) * 1000000000000000 + 850160981189890) * 1000000000000000 + 434517036152682) * 1000000000000000 + 450546746272460) * 1000000000000000 + 377396591325099) * 1000000000000000 + 706891410356058) * 1000000000000000 + 431981292062927) * 1000000000000000 + 823331597826790) * 1000000000000000 + 226544010449657) * 1000000000000000 + 226792554148718), (((((((((((15458146 * 1000000000000000 + 406559731583095) * 1000000000000000 + 427433430344759) * 1000000000000000 + 85777248996115) * 1000000000000000 + 492726592620791) * 1000000000000000 + 117686500843030) * 1000000000000000 + 587516547745785) * 1000000000000000 + 552583127212544) * 1000000000000000 + 816913256552193) * 1000000000000000 + 705583828022523) * 1000000000000000 + 978332015551242) * 1000000000000000 + 66499192487936)),
    ((((((((((((17621382007 * 1000000000000000 + 316751229102603) * 1000000000000000 + 223694915628825) * 1000000000000000 + 560384522417124) * 1000000000000000 + 417586706659482) * 1000000000000000 + 257497843239314) * 1000000000000000 + 386192163668147) * 1000000000000000 + 837131930270356) * 1000000000000000 + 998372632057004) * 1000000000000000 + 255749932466724) * 1000000000000000 + 656708101454375) * 1000000000000000 + 758848943996019), (((((((((((15458150 * 1000000000000000 + 92068154684680) * 1000000000000000 + 910845684431693) * 1000000000000000 + 893426901170850) * 1000000000000000 + 657561119847617) * 1000000000000000 + 822494230035007) * 1000000000000000 + 778577758054600) * 1000000000000000 + 803977950639544) * 1000000000000000 + 18990951434000) * 1000000000000000 + 309402696191899) * 1000000000000000 + 783309113215631) * 1000000000000000 + 734393574260736)),
    ((((((((((((1932208838 * 1000000000000000 + 784317898123161) * 1000000000000000 + 24415802817380) * 1000000000000000 + 763400461776349) * 1000000000000000 + 820207605764919) * 1000000000000000 + 21237217991834) * 1000000000000000 + 387126056492672) * 1000000000000000 + 403750313048951) * 1000000000000000 + 545309240184518) * 1000000000000000 + 469098092097196) * 1000000000000000 + 40227902225396) * 1000000000000000 + 549582715863164), (((((((((((31642833238 * 1000000000000000 + 465311326365541) * 1000000000000000 + 282951112375119) * 1000000000000000 + 616975636966690) * 1000000000000000 + 317483453450356) * 1000000000000000 + 324347882353361) * 1000000000000000 + 92403884556283) * 1000000000000000 + 977436382172344) * 1000000000000000 + 546868507361286) * 1000000000000000 + 956309031214065) * 1000000000000000 + 286435325633986) * 1000000000000000 + 789117848977408)),
    (0x0, 0x0),
    ((((((((((((29695105858 * 1000000000000000 + 804708604258832) * 1000000000000000 + 168129560122031) * 1000000000000000 + 630033128081142) * 1000000000000000 + 758795212559707) * 1000000000000000 + 990033327932125) * 1000000000000000 + 959686401668283) * 1000000000000000 + 460191364766775) * 1000000000000000 + 962594260362096) * 1000000000000000 + 677845392103789) * 1000000000000000 + 734979587371756) * 1000000000000000 + 473421700005760), ((((((((2839213089858 * 1000000000000000 + 402374993730797) * 1000000000000000 + 801242286761366) * 1000000000000000 + 780898440817550) * 1000000000000000 + 602543070690854) * 1000000000000000 + 466392815932534) * 1000000000000000 + 786414335641535) * 1000000000000000 + 88586986934181) * 1000000000000000 + 263321400868864)),
    (0x0, 0x0)]
def g47C : List ColumnInfo := [(1,0,46,0,5), (2,0,45,0,5), (4,0,43,0,5), (5,0,42,0,4), (8,0,39,0,5), (10,0,37,0,4)]
def g47D4 (j : Nat) : Nat := if j = 0 then ((65809105 * 1000000000000000 + 83683987026533) * 1000000000000000 + 883042840269057) else 0
def g47D5 (j : Nat) : Nat := if j = 0 then (((((((((373 * 1000000000000000 + 686669029402544) * 1000000000000000 + 995937498945096) * 1000000000000000 + 506206597639327) * 1000000000000000 + 292346361552447) * 1000000000000000 + 972615125921495) * 1000000000000000 + 298084777548528) * 1000000000000000 + 102992029384176) * 1000000000000000 + 587329030009421) * 1000000000000000 + 133978202804481) else 0
def g47D6 (j : Nat) : Nat := if j = 0 then (((3088 * 1000000000000000 + 932037501036144) * 1000000000000000 + 933386670863245) * 1000000000000000 + 853294309211393) else 0
def g47D7 (j : Nat) : Nat := if j = 0 then 0x2c68819f else 0
def g47L : Nat → Packing
  | 4 => (3, 3, 3, 0, 0, 4, 0, g47D4)
  | 5 => (10, 2, 3, 0, 0, 7, 0, g47D5)
  | 6 => (3, 1, 3, 0, 0, 7, 0, g47D6)
  | 7 => (1, 0, 3, 0, 0, 1, 0, g47D7)
  | _ => emptyPacking
def g47I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => lookupShort 3 11 1 6 2 2 (fun j => if j=0 then 0x1800001c0003208010 else 0) tag
  | 6, tag => lookupShort 8 27 2 8 4 2 (fun j => if j=0 then ((((1779437247 * 1000000000000000 + 957022965990572) * 1000000000000000 + 502845739416042) * 1000000000000000 + 578865574707485) * 1000000000000000 + 995551287739524) else 0) tag
  | 7, tag => lookupShort 6 21 3 7 2 3 (fun j => if j=0 then ((385385112649453 * 1000000000000000 + 698470123986444) * 1000000000000000 + 381135996730880) else 0) tag
  | _, _ => none
def g47 : Forest := ⟨47, 7, fun i => (g47Y[i]?).getD (0,0), g47C, [[], [49], [16, 50], [16, 33, 50], [32], [32, 49], [48, 49, 50], [48, 33]], g47L, g47I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P4n0 : block g47 4 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P4n2 : block g47 4 2 1 = true := by decide +kernel
theorem g47B4 : block g47 4 0 3 = true := (@block_merge g47 4 0 2 1 g47P4n0 g47P4n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5n0 : block g47 5 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5n2 : block g47 5 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5n4 : block g47 5 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5n6 : block g47 5 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5n8 : block g47 5 8 2 = true := by decide +kernel
theorem g47B5 : block g47 5 0 10 = true := (@block_merge g47 5 0 4 6 (@block_merge g47 5 0 2 2 g47P5n0 g47P5n2) (@block_merge g47 5 4 2 4 g47P5n4 (@block_merge g47 5 6 2 2 g47P5n6 g47P5n8)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6n0 : block g47 6 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6n2 : block g47 6 2 1 = true := by decide +kernel
theorem g47B6 : block g47 6 0 3 = true := (@block_merge g47 6 0 2 1 g47P6n0 g47P6n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P7n0 : block g47 7 0 1 = true := by decide +kernel
theorem g47B7 : block g47 7 0 1 = true := g47P7n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47T : checkedTables g47 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g47 0 0 0 = true)
  · exact (rfl : block g47 1 0 0 = true)
  · exact (rfl : block g47 2 0 0 = true)
  · exact (rfl : block g47 3 0 0 = true)
  · exact g47B4
  · exact g47B5
  · exact g47B6
  · exact g47B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47G : graphValid g47 (boundsBefore K108) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low47 : Lower true (varsX 47) (graphGoal 47) 8 := lower_forest (g:=g47) (i:=0) (hints:=4146) (before_sound K108 V108) g47G g47T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K47 := extendKnown K108 8 [(47,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V47 : Known true K47 := extend_ok (m:=47) V108 low47 (by decide +kernel)

def g79Y : Array (Bits × Bits) := #[((((((((((((11310213331 * 1000000000000000 + 287217988829123) * 1000000000000000 + 591826826537988) * 1000000000000000 + 128768524602943) * 1000000000000000 + 518311304576940) * 1000000000000000 + 693966893541666) * 1000000000000000 + 196178789687234) * 1000000000000000 + 137851447854388) * 1000000000000000 + 379024605777572) * 1000000000000000 + 164659221371447) * 1000000000000000 + 928324403783525) * 1000000000000000 + 16062491536091), ((((((((((878693890 * 1000000000000000 + 999769086129500) * 1000000000000000 + 151655120617105) * 1000000000000000 + 219936524608967) * 1000000000000000 + 36464386673045) * 1000000000000000 + 115963999033030) * 1000000000000000 + 896126139164444) * 1000000000000000 + 618593997795512) * 1000000000000000 + 709443693126424) * 1000000000000000 + 807530623128229) * 1000000000000000 + 605476417929216)),
    ((((((((((((13584622520 * 1000000000000000 + 566725660645250) * 1000000000000000 + 612695406209065) * 1000000000000000 + 850160981189890) * 1000000000000000 + 434517036152682) * 1000000000000000 + 450546746272460) * 1000000000000000 + 377396591325099) * 1000000000000000 + 706891410356058) * 1000000000000000 + 431981292062927) * 1000000000000000 + 823331597826790) * 1000000000000000 + 226544010449657) * 1000000000000000 + 226792554148718), (((((((((((15458146 * 1000000000000000 + 406559731583095) * 1000000000000000 + 427433430344759) * 1000000000000000 + 85777248996115) * 1000000000000000 + 492726592620791) * 1000000000000000 + 117686500843030) * 1000000000000000 + 587516547745785) * 1000000000000000 + 552583127212544) * 1000000000000000 + 816913256552193) * 1000000000000000 + 705583828022523) * 1000000000000000 + 978332015551242) * 1000000000000000 + 66499192487936)),
    ((((((((((((17621382007 * 1000000000000000 + 316751229102603) * 1000000000000000 + 223694915628825) * 1000000000000000 + 560384522417124) * 1000000000000000 + 417586706659482) * 1000000000000000 + 257497843239314) * 1000000000000000 + 386192163668147) * 1000000000000000 + 837131930270356) * 1000000000000000 + 998372632057004) * 1000000000000000 + 255749932466724) * 1000000000000000 + 656708101454375) * 1000000000000000 + 758848943996019), (((((((((((15458150 * 1000000000000000 + 92068154684680) * 1000000000000000 + 910845684431693) * 1000000000000000 + 893426901170850) * 1000000000000000 + 657561119847617) * 1000000000000000 + 822494230035007) * 1000000000000000 + 778577758054600) * 1000000000000000 + 803977950639544) * 1000000000000000 + 18990951434000) * 1000000000000000 + 309402696191899) * 1000000000000000 + 783309113215631) * 1000000000000000 + 734393574260736)),
    ((((((((((((1932208838 * 1000000000000000 + 784317898123161) * 1000000000000000 + 24415802817380) * 1000000000000000 + 763400461776349) * 1000000000000000 + 820207605764919) * 1000000000000000 + 21237217991834) * 1000000000000000 + 387126056492672) * 1000000000000000 + 403750313048951) * 1000000000000000 + 545309240184518) * 1000000000000000 + 469098092097196) * 1000000000000000 + 40227902225396) * 1000000000000000 + 549582715863164), (((((((((((31642833238 * 1000000000000000 + 465311326365541) * 1000000000000000 + 282951112375119) * 1000000000000000 + 616975636966690) * 1000000000000000 + 317483453450356) * 1000000000000000 + 324347882353361) * 1000000000000000 + 92403884556283) * 1000000000000000 + 977436382172344) * 1000000000000000 + 546868507361286) * 1000000000000000 + 956309031214065) * 1000000000000000 + 286435325633986) * 1000000000000000 + 789117848977408)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((29695105858 * 1000000000000000 + 804708604258832) * 1000000000000000 + 168129560122031) * 1000000000000000 + 630033128081142) * 1000000000000000 + 758795212559707) * 1000000000000000 + 990033327932125) * 1000000000000000 + 959686401668283) * 1000000000000000 + 460191364766775) * 1000000000000000 + 962594260362096) * 1000000000000000 + 677845392103789) * 1000000000000000 + 734979587371756) * 1000000000000000 + 473421700005760), ((((((((2839213089858 * 1000000000000000 + 402374993730797) * 1000000000000000 + 801242286761366) * 1000000000000000 + 780898440817550) * 1000000000000000 + 602543070690854) * 1000000000000000 + 466392815932534) * 1000000000000000 + 786414335641535) * 1000000000000000 + 88586986934181) * 1000000000000000 + 263321400868864))]
def g79C : List ColumnInfo := [(1,0,78,0,5), (2,0,77,0,5), (4,0,75,0,5), (5,0,74,0,4), (8,0,71,0,5), (10,0,69,0,4)]
def g79D4 (j : Nat) : Nat := if j = 0 then ((65809105 * 1000000000000000 + 83683987026533) * 1000000000000000 + 883042840269057) else 0
def g79D5 (j : Nat) : Nat := if j = 0 then (((((((((373 * 1000000000000000 + 686669029402544) * 1000000000000000 + 995937498945096) * 1000000000000000 + 506206597639327) * 1000000000000000 + 292346361552447) * 1000000000000000 + 972615125921495) * 1000000000000000 + 298084777548528) * 1000000000000000 + 102992029384176) * 1000000000000000 + 587329030009421) * 1000000000000000 + 133978202804481) else 0
def g79D6 (j : Nat) : Nat := if j = 0 then (((3088 * 1000000000000000 + 932037501036144) * 1000000000000000 + 933386670863245) * 1000000000000000 + 853294309211393) else 0
def g79D7 (j : Nat) : Nat := if j = 0 then 0x2c68819f else 0
def g79L : Nat → Packing
  | 4 => (3, 3, 3, 0, 0, 4, 0, g79D4)
  | 5 => (10, 2, 3, 0, 0, 7, 0, g79D5)
  | 6 => (3, 1, 3, 0, 0, 7, 0, g79D6)
  | 7 => (1, 0, 3, 0, 0, 1, 0, g79D7)
  | _ => emptyPacking
def g79I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => lookupShort 3 8 1 6 2 2 (fun j => if j=0 then 0x2970c8081 else 0) tag
  | 6, tag => lookupShort 8 24 3 8 4 2 (fun j => if j=0 then ((((208 * 1000000000000000 + 901958331965294) * 1000000000000000 + 968542773956364) * 1000000000000000 + 965865344102610) * 1000000000000000 + 542495192592898) else 0) tag
  | 7, tag => lookupShort 6 19 2 7 2 3 (fun j => if j=0 then ((28096440168735 * 1000000000000000 + 702718974843542) * 1000000000000000 + 545728979675395) else 0) tag
  | _, _ => none
def g79 : Forest := ⟨79, 7, fun i => (g79Y[i]?).getD (0,0), g79C, [[], [49], [16, 50], [16, 33, 50], [32], [32, 49], [48, 49, 50], [48, 33]], g79L, g79I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P4n0 : block g79 4 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P4n2 : block g79 4 2 1 = true := by decide +kernel
theorem g79B4 : block g79 4 0 3 = true := (@block_merge g79 4 0 2 1 g79P4n0 g79P4n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P5n0 : block g79 5 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P5n2 : block g79 5 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P5n4 : block g79 5 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P5n6 : block g79 5 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P5n8 : block g79 5 8 2 = true := by decide +kernel
theorem g79B5 : block g79 5 0 10 = true := (@block_merge g79 5 0 4 6 (@block_merge g79 5 0 2 2 g79P5n0 g79P5n2) (@block_merge g79 5 4 2 4 g79P5n4 (@block_merge g79 5 6 2 2 g79P5n6 g79P5n8)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P6n0 : block g79 6 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P6n2 : block g79 6 2 1 = true := by decide +kernel
theorem g79B6 : block g79 6 0 3 = true := (@block_merge g79 6 0 2 1 g79P6n0 g79P6n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P7n0 : block g79 7 0 1 = true := by decide +kernel
theorem g79B7 : block g79 7 0 1 = true := g79P7n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79T : checkedTables g79 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g79 0 0 0 = true)
  · exact (rfl : block g79 1 0 0 = true)
  · exact (rfl : block g79 2 0 0 = true)
  · exact (rfl : block g79 3 0 0 = true)
  · exact g79B4
  · exact g79B5
  · exact g79B6
  · exact g79B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79G : graphValid g79 (boundsBefore K47) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low79 : Lower true (varsX 79) (graphGoal 79) 8 := lower_forest (g:=g79) (i:=0) (hints:=4146) (before_sound K47 V47) g79G g79T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K79 := extendKnown K47 8 [(79,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V79 : Known true K79 := extend_ok (m:=79) V47 low79 (by decide +kernel)

def g103Y : Array (Bits × Bits) := #[((((((((((((21682634412 * 1000000000000000 + 848694398991409) * 1000000000000000 + 631841374621194) * 1000000000000000 + 161408262858776) * 1000000000000000 + 205087191344213) * 1000000000000000 + 946976787064584) * 1000000000000000 + 933583515638512) * 1000000000000000 + 828570604353900) * 1000000000000000 + 863266074367463) * 1000000000000000 + 704905502344654) * 1000000000000000 + 800449859244253) * 1000000000000000 + 626142080805719), (((((((((3121748364 * 1000000000000000 + 245289902384348) * 1000000000000000 + 676456919551477) * 1000000000000000 + 222005159563789) * 1000000000000000 + 614703949353984) * 1000000000000000 + 162839395068466) * 1000000000000000 + 199857973825991) * 1000000000000000 + 553404438714161) * 1000000000000000 + 902762776046558) * 1000000000000000 + 310478947287040)),
    ((((((((((((6628457796 * 1000000000000000 + 339771247401015) * 1000000000000000 + 865206167147998) * 1000000000000000 + 640615837316733) * 1000000000000000 + 262661832479892) * 1000000000000000 + 949637271586137) * 1000000000000000 + 672184118845223) * 1000000000000000 + 219548983373317) * 1000000000000000 + 960828442602695) * 1000000000000000 + 718551977857175) * 1000000000000000 + 445300380371384) * 1000000000000000 + 366415230061978), ((((((((((878694048 * 1000000000000000 + 122471438927963) * 1000000000000000 + 698052523885389) * 1000000000000000 + 647816680062447) * 1000000000000000 + 575165005238535) * 1000000000000000 + 162693632612810) * 1000000000000000 + 916506851481600) * 1000000000000000 + 555909582302164) * 1000000000000000 + 870606085406381) * 1000000000000000 + 387856589789937) * 1000000000000000 + 767529851125760)),
    ((((((((((((24718494882 * 1000000000000000 + 481085627504178) * 1000000000000000 + 577046007707309) * 1000000000000000 + 173620011150302) * 1000000000000000 + 8220757756248) * 1000000000000000 + 734883739292068) * 1000000000000000 + 240220163501256) * 1000000000000000 + 417719697795797) * 1000000000000000 + 135621980851374) * 1000000000000000 + 369660007262801) * 1000000000000000 + 800403539289380) * 1000000000000000 + 873570167615971), ((((((((((878694100 * 1000000000000000 + 496714921769132) * 1000000000000000 + 986290186950213) * 1000000000000000 + 257925252037343) * 1000000000000000 + 804488641850984) * 1000000000000000 + 780583776953032) * 1000000000000000 + 697699851046417) * 1000000000000000 + 427747189861613) * 1000000000000000 + 510824028211139) * 1000000000000000 + 369531499164612) * 1000000000000000 + 474541482967040)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((((((((((((30915341553 * 1000000000000000 + 398901075503167) * 1000000000000000 + 426843231836918) * 1000000000000000 + 738309823648939) * 1000000000000000 + 687730363776171) * 1000000000000000 + 252892889406004) * 1000000000000000 + 125277301747171) * 1000000000000000 + 932741730908488) * 1000000000000000 + 139675694473981) * 1000000000000000 + 36588017202351) * 1000000000000000 + 444929820732402) * 1000000000000000 + 345839924543996), (((((((((((14 * 1000000000000000 + 742039843265045) * 1000000000000000 + 410475529064302) * 1000000000000000 + 123072725891706) * 1000000000000000 + 764002005003812) * 1000000000000000 + 285936395436) * 1000000000000000 + 580695998407043) * 1000000000000000 + 29443471208983) * 1000000000000000 + 279163535480214) * 1000000000000000 + 858763639855403) * 1000000000000000 + 272091974097443) * 1000000000000000 + 656588559646720)),
    ((((((((((((247322868 * 1000000000000000 + 289846600224826) * 1000000000000000 + 878978447799092) * 1000000000000000 + 468460646877153) * 1000000000000000 + 301881231742332) * 1000000000000000 + 279107924265265) * 1000000000000000 + 940494113579663) * 1000000000000000 + 719464953665046) * 1000000000000000 + 950219035364521) * 1000000000000000 + 257801741902179) * 1000000000000000 + 321805350382513) * 1000000000000000 + 379515058617856), (((((((((((247330386 * 1000000000000000 + 731063812101356) * 1000000000000000 + 613826074608049) * 1000000000000000 + 705993956988322) * 1000000000000000 + 662382034752189) * 1000000000000000 + 216668500928638) * 1000000000000000 + 195610616826267) * 1000000000000000 + 476262893614914) * 1000000000000000 + 934075228411887) * 1000000000000000 + 78800309462993) * 1000000000000000 + 821299217274416) * 1000000000000000 + 88321905131520))]
def g103C : List ColumnInfo := [(2,0,101,0,7)]
def g103D7 (j : Nat) : Nat := if j = 0 then 0x5f else 0
def g103L : Nat → Packing
  | 7 => (1, 0, 1, 0, 0, 1, 0, g103D7)
  | _ => emptyPacking
def g103I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g103 : Forest := ⟨103, 7, fun i => (g103Y[i]?).getD (0,0), g103C, [[], [101], [32], [32, 101]], g103L, g103I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103P7n0 : block g103 7 0 1 = true := by decide +kernel
theorem g103B7 : block g103 7 0 1 = true := g103P7n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103T : checkedTables g103 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g103 0 0 0 = true)
  · exact (rfl : block g103 1 0 0 = true)
  · exact (rfl : block g103 2 0 0 = true)
  · exact (rfl : block g103 3 0 0 = true)
  · exact (rfl : block g103 4 0 0 = true)
  · exact (rfl : block g103 5 0 0 = true)
  · exact (rfl : block g103 6 0 0 = true)
  · exact g103B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103G : graphValid g103 (boundsBefore K79) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low103 : Lower true (varsX 103) (graphGoal 103) 8 := lower_forest (g:=g103) (i:=0) (hints:=82) (before_sound K79 V79) g103G g103T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K103 := extendKnown K79 8 [(103,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V103 : Known true K103 := extend_ok (m:=103) V79 low103 (by decide +kernel)

def g107Y : Array (Bits × Bits) := #[((((((((((((21435303996 * 1000000000000000 + 633548264277608) * 1000000000000000 + 332657263244483) * 1000000000000000 + 995493822205968) * 1000000000000000 + 215462135595053) * 1000000000000000 + 385381021131657) * 1000000000000000 + 465761892854052) * 1000000000000000 + 220048994145573) * 1000000000000000 + 629623160740197) * 1000000000000000 + 474379440189113) * 1000000000000000 + 798316074603175) * 1000000000000000 + 760608176548694), ((((((((((878694048 * 1000000000000000 + 122471438927777) * 1000000000000000 + 627361285566917) * 1000000000000000 + 577739871621832) * 1000000000000000 + 935599834644919) * 1000000000000000 + 666044802371314) * 1000000000000000 + 237569495070961) * 1000000000000000 + 918395738325389) * 1000000000000000 + 753929177667492) * 1000000000000000 + 410959324990791) * 1000000000000000 + 614588738600960)),
    ((((((((((((6875788212 * 1000000000000000 + 554917382114817) * 1000000000000000 + 164390278524708) * 1000000000000000 + 806530277969541) * 1000000000000000 + 252286888229053) * 1000000000000000 + 511233037519065) * 1000000000000000 + 140005741629683) * 1000000000000000 + 828070593581645) * 1000000000000000 + 194471356229961) * 1000000000000000 + 949078040012716) * 1000000000000000 + 447434165012462) * 1000000000000000 + 231949134319003), (((((((((3121748550 * 1000000000000000 + 315981140702820) * 1000000000000000 + 746533727992091) * 1000000000000000 + 861570330157405) * 1000000000000000 + 111352779595480) * 1000000000000000 + 841776751479104) * 1000000000000000 + 837371817802766) * 1000000000000000 + 670081346453050) * 1000000000000000 + 879660040845704) * 1000000000000000 + 463420059811840)),
    (0x0, 0x0),
    ((((((((((((24718494882 * 1000000000000000 + 481085627504178) * 1000000000000000 + 577046007707309) * 1000000000000000 + 173620011150302) * 1000000000000000 + 8220757756248) * 1000000000000000 + 734883739292068) * 1000000000000000 + 240220163501256) * 1000000000000000 + 417719697795797) * 1000000000000000 + 135621980851374) * 1000000000000000 + 369660007262801) * 1000000000000000 + 800403539289380) * 1000000000000000 + 873570167615971), ((((((((((878694100 * 1000000000000000 + 496714921769132) * 1000000000000000 + 986290186950213) * 1000000000000000 + 257925252037343) * 1000000000000000 + 804488641850984) * 1000000000000000 + 780583776953032) * 1000000000000000 + 697699851046417) * 1000000000000000 + 427747189861613) * 1000000000000000 + 510824028211139) * 1000000000000000 + 369531499164612) * 1000000000000000 + 474541482967040)),
    (0x0, 0x0),
    ((((((((((((30915341553 * 1000000000000000 + 398901075503167) * 1000000000000000 + 426843231836918) * 1000000000000000 + 738309823648939) * 1000000000000000 + 687730363776171) * 1000000000000000 + 252892889406004) * 1000000000000000 + 125277301747171) * 1000000000000000 + 932741730908488) * 1000000000000000 + 139675694473981) * 1000000000000000 + 36588017202351) * 1000000000000000 + 444929820732402) * 1000000000000000 + 345839924543996), (((((((((((14 * 1000000000000000 + 742039843265045) * 1000000000000000 + 410475529064302) * 1000000000000000 + 123072725891706) * 1000000000000000 + 764002005003812) * 1000000000000000 + 285936395436) * 1000000000000000 + 580695998407043) * 1000000000000000 + 29443471208983) * 1000000000000000 + 279163535480214) * 1000000000000000 + 858763639855403) * 1000000000000000 + 272091974097443) * 1000000000000000 + 656588559646720)),
    ((((((((((((247322868 * 1000000000000000 + 289846600224826) * 1000000000000000 + 878978447799092) * 1000000000000000 + 468460646877153) * 1000000000000000 + 301881231742332) * 1000000000000000 + 279107924265265) * 1000000000000000 + 940494113579663) * 1000000000000000 + 719464953665046) * 1000000000000000 + 950219035364521) * 1000000000000000 + 257801741902179) * 1000000000000000 + 321805350382513) * 1000000000000000 + 379515058617856), (((((((((((247330386 * 1000000000000000 + 731063812101356) * 1000000000000000 + 613826074608049) * 1000000000000000 + 705993956988322) * 1000000000000000 + 662382034752189) * 1000000000000000 + 216668500928638) * 1000000000000000 + 195610616826267) * 1000000000000000 + 476262893614914) * 1000000000000000 + 934075228411887) * 1000000000000000 + 78800309462993) * 1000000000000000 + 821299217274416) * 1000000000000000 + 88321905131520))]
def g107C : List ColumnInfo := [(1,0,106,0,7)]
def g107D7 (j : Nat) : Nat := if j = 0 then 0x5f else 0
def g107L : Nat → Packing
  | 7 => (1, 0, 1, 0, 0, 1, 0, g107D7)
  | _ => emptyPacking
def g107I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g107 : Forest := ⟨107, 7, fun i => (g107Y[i]?).getD (0,0), g107C, [[], [101], [49], [49, 101]], g107L, g107I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107P7n0 : block g107 7 0 1 = true := by decide +kernel
theorem g107B7 : block g107 7 0 1 = true := g107P7n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107T : checkedTables g107 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g107 0 0 0 = true)
  · exact (rfl : block g107 1 0 0 = true)
  · exact (rfl : block g107 2 0 0 = true)
  · exact (rfl : block g107 3 0 0 = true)
  · exact (rfl : block g107 4 0 0 = true)
  · exact (rfl : block g107 5 0 0 = true)
  · exact (rfl : block g107 6 0 0 = true)
  · exact g107B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107G : graphValid g107 (boundsBefore K103) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low107 : Lower true (varsX 107) (graphGoal 107) 8 := lower_forest (g:=g107) (i:=0) (hints:=4149) (before_sound K103 V103) g107G g107T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K107 := extendKnown K103 8 [(107,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V107 : Known true K107 := extend_ok (m:=107) V103 low107 (by decide +kernel)

def g109Y : Array (Bits × Bits) := #[((((((((((((21682634412 * 1000000000000000 + 848694398991409) * 1000000000000000 + 631841374621194) * 1000000000000000 + 161408262858776) * 1000000000000000 + 205087191344213) * 1000000000000000 + 946976787064584) * 1000000000000000 + 933583515638512) * 1000000000000000 + 828570604353900) * 1000000000000000 + 863266074367463) * 1000000000000000 + 704905502344654) * 1000000000000000 + 800449859244253) * 1000000000000000 + 626142080805719), ((((((((((52 * 1000000000000000 + 374246604589719) * 1000000000000000 + 604229894445759) * 1000000000000000 + 783932948032045) * 1000000000000000 + 875550993550829) * 1000000000000000 + 437716022519039) * 1000000000000000 + 25435635813077) * 1000000000000000 + 758687162728866) * 1000000000000000 + 686989348762733) * 1000000000000000 + 113595470032354) * 1000000000000000 + 209146171555840)),
    (0x0, 0x0),
    ((((((((((((6875788212 * 1000000000000000 + 554917382114817) * 1000000000000000 + 164390278524708) * 1000000000000000 + 806530277969541) * 1000000000000000 + 252286888229053) * 1000000000000000 + 511233037519065) * 1000000000000000 + 140005741629683) * 1000000000000000 + 828070593581645) * 1000000000000000 + 194471356229961) * 1000000000000000 + 949078040012716) * 1000000000000000 + 447434165012462) * 1000000000000000 + 231949134319003), ((((((((((878694048 * 1000000000000000 + 122468317179599) * 1000000000000000 + 452773712179156) * 1000000000000000 + 398650408576028) * 1000000000000000 + 137816872455720) * 1000000000000000 + 256462781842163) * 1000000000000000 + 156133341182290) * 1000000000000000 + 405529345842824) * 1000000000000000 + 693891706197143) * 1000000000000000 + 737354333555354) * 1000000000000000 + 495765383741440)),
    ((((((((((((24471164466 * 1000000000000000 + 265939492790377) * 1000000000000000 + 277861896330599) * 1000000000000000 + 7705570497494) * 1000000000000000 + 18595702007088) * 1000000000000000 + 173287973359140) * 1000000000000000 + 772398540716795) * 1000000000000000 + 809198087587469) * 1000000000000000 + 901979067224108) * 1000000000000000 + 139133945107260) * 1000000000000000 + 798269754648303) * 1000000000000000 + 8036263358946), ((((((((((878694100 * 1000000000000000 + 496718043517497) * 1000000000000000 + 231568998656446) * 1000000000000000 + 507091523523763) * 1000000000000000 + 241836774633799) * 1000000000000000 + 686814627723680) * 1000000000000000 + 458073361345727) * 1000000000000000 + 578127426320953) * 1000000000000000 + 687538407420377) * 1000000000000000 + 20033755399195) * 1000000000000000 + 746305950351360)),
    (0x0, 0x0),
    ((((((((((((30915341553 * 1000000000000000 + 398901075503167) * 1000000000000000 + 426843231836918) * 1000000000000000 + 738309823648939) * 1000000000000000 + 687730363776171) * 1000000000000000 + 252892889406004) * 1000000000000000 + 125277301747171) * 1000000000000000 + 932741730908488) * 1000000000000000 + 139675694473981) * 1000000000000000 + 36588017202351) * 1000000000000000 + 444929820732402) * 1000000000000000 + 345839924543996), (((((((((((14 * 1000000000000000 + 742039843265045) * 1000000000000000 + 410475529064302) * 1000000000000000 + 123072725891706) * 1000000000000000 + 764002005003812) * 1000000000000000 + 285936395436) * 1000000000000000 + 580695998407043) * 1000000000000000 + 29443471208983) * 1000000000000000 + 279163535480214) * 1000000000000000 + 858763639855403) * 1000000000000000 + 272091974097443) * 1000000000000000 + 656588559646720)),
    ((((((((((((247322868 * 1000000000000000 + 289846600224826) * 1000000000000000 + 878978447799092) * 1000000000000000 + 468460646877153) * 1000000000000000 + 301881231742332) * 1000000000000000 + 279107924265265) * 1000000000000000 + 940494113579663) * 1000000000000000 + 719464953665046) * 1000000000000000 + 950219035364521) * 1000000000000000 + 257801741902179) * 1000000000000000 + 321805350382513) * 1000000000000000 + 379515058617856), (((((((((((247330386 * 1000000000000000 + 731063812101356) * 1000000000000000 + 613826074608049) * 1000000000000000 + 705993956988322) * 1000000000000000 + 662382034752189) * 1000000000000000 + 216668500928638) * 1000000000000000 + 195610616826267) * 1000000000000000 + 476262893614914) * 1000000000000000 + 934075228411887) * 1000000000000000 + 78800309462993) * 1000000000000000 + 821299217274416) * 1000000000000000 + 88321905131520))]
def g109C : List ColumnInfo := [(8,0,101,0,7)]
def g109D7 (j : Nat) : Nat := if j = 0 then 0x5f else 0
def g109L : Nat → Packing
  | 7 => (1, 0, 1, 0, 0, 1, 0, g109D7)
  | _ => emptyPacking
def g109I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g109 : Forest := ⟨109, 7, fun i => (g109Y[i]?).getD (0,0), g109C, [[], [101], [32], [32, 101]], g109L, g109I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109P7n0 : block g109 7 0 1 = true := by decide +kernel
theorem g109B7 : block g109 7 0 1 = true := g109P7n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109T : checkedTables g109 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g109 0 0 0 = true)
  · exact (rfl : block g109 1 0 0 = true)
  · exact (rfl : block g109 2 0 0 = true)
  · exact (rfl : block g109 3 0 0 = true)
  · exact (rfl : block g109 4 0 0 = true)
  · exact (rfl : block g109 5 0 0 = true)
  · exact (rfl : block g109 6 0 0 = true)
  · exact g109B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109G : graphValid g109 (boundsBefore K107) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low109 : Lower true (varsX 109) (graphGoal 109) 8 := lower_forest (g:=g109) (i:=0) (hints:=20482) (before_sound K107 V107) g109G g109T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K109 := extendKnown K107 8 [(109,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V109 : Known true K109 := extend_ok (m:=109) V107 low109 (by decide +kernel)

def g110Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((((((((((((21682634412 * 1000000000000000 + 848694398991409) * 1000000000000000 + 631841374621194) * 1000000000000000 + 161408262858776) * 1000000000000000 + 205087191344213) * 1000000000000000 + 946976787064584) * 1000000000000000 + 933583515638512) * 1000000000000000 + 828570604353900) * 1000000000000000 + 863266074367463) * 1000000000000000 + 704905502344654) * 1000000000000000 + 800449859244253) * 1000000000000000 + 626142080805719), (((((((((3121748364 * 1000000000000000 + 245289902384348) * 1000000000000000 + 676456919551477) * 1000000000000000 + 222005159563789) * 1000000000000000 + 614703949353984) * 1000000000000000 + 162839395068466) * 1000000000000000 + 199857973825991) * 1000000000000000 + 553404438714161) * 1000000000000000 + 902762776046558) * 1000000000000000 + 310478947287040)),
    ((((((((((((6628457796 * 1000000000000000 + 339771247401015) * 1000000000000000 + 865206167147998) * 1000000000000000 + 640615837316733) * 1000000000000000 + 262661832479892) * 1000000000000000 + 949637271586137) * 1000000000000000 + 672184118845223) * 1000000000000000 + 219548983373317) * 1000000000000000 + 960828442602695) * 1000000000000000 + 718551977857175) * 1000000000000000 + 445300380371384) * 1000000000000000 + 366415230061978), ((((((((((878694048 * 1000000000000000 + 122471438927963) * 1000000000000000 + 698052523885389) * 1000000000000000 + 647816680062447) * 1000000000000000 + 575165005238535) * 1000000000000000 + 162693632612810) * 1000000000000000 + 916506851481600) * 1000000000000000 + 555909582302164) * 1000000000000000 + 870606085406381) * 1000000000000000 + 387856589789937) * 1000000000000000 + 767529851125760)),
    ((((((((((((24718494882 * 1000000000000000 + 481085627504178) * 1000000000000000 + 577046007707309) * 1000000000000000 + 173620011150302) * 1000000000000000 + 8220757756248) * 1000000000000000 + 734883739292068) * 1000000000000000 + 240220163501256) * 1000000000000000 + 417719697795797) * 1000000000000000 + 135621980851374) * 1000000000000000 + 369660007262801) * 1000000000000000 + 800403539289380) * 1000000000000000 + 873570167615971), ((((((((((878694100 * 1000000000000000 + 496714921769132) * 1000000000000000 + 986290186950213) * 1000000000000000 + 257925252037343) * 1000000000000000 + 804488641850984) * 1000000000000000 + 780583776953032) * 1000000000000000 + 697699851046417) * 1000000000000000 + 427747189861613) * 1000000000000000 + 510824028211139) * 1000000000000000 + 369531499164612) * 1000000000000000 + 474541482967040)),
    (0x0, 0x0),
    ((((((((((((30915341553 * 1000000000000000 + 398901075503167) * 1000000000000000 + 426843231836918) * 1000000000000000 + 738309823648939) * 1000000000000000 + 687730363776171) * 1000000000000000 + 252892889406004) * 1000000000000000 + 125277301747171) * 1000000000000000 + 932741730908488) * 1000000000000000 + 139675694473981) * 1000000000000000 + 36588017202351) * 1000000000000000 + 444929820732402) * 1000000000000000 + 345839924543996), (((((((((((14 * 1000000000000000 + 742039843265045) * 1000000000000000 + 410475529064302) * 1000000000000000 + 123072725891706) * 1000000000000000 + 764002005003812) * 1000000000000000 + 285936395436) * 1000000000000000 + 580695998407043) * 1000000000000000 + 29443471208983) * 1000000000000000 + 279163535480214) * 1000000000000000 + 858763639855403) * 1000000000000000 + 272091974097443) * 1000000000000000 + 656588559646720)),
    ((((((((((((247322868 * 1000000000000000 + 289846600224826) * 1000000000000000 + 878978447799092) * 1000000000000000 + 468460646877153) * 1000000000000000 + 301881231742332) * 1000000000000000 + 279107924265265) * 1000000000000000 + 940494113579663) * 1000000000000000 + 719464953665046) * 1000000000000000 + 950219035364521) * 1000000000000000 + 257801741902179) * 1000000000000000 + 321805350382513) * 1000000000000000 + 379515058617856), (((((((((((247330386 * 1000000000000000 + 731063812101356) * 1000000000000000 + 613826074608049) * 1000000000000000 + 705993956988322) * 1000000000000000 + 662382034752189) * 1000000000000000 + 216668500928638) * 1000000000000000 + 195610616826267) * 1000000000000000 + 476262893614914) * 1000000000000000 + 934075228411887) * 1000000000000000 + 78800309462993) * 1000000000000000 + 821299217274416) * 1000000000000000 + 88321905131520))]
def g110C : List ColumnInfo := [(4,0,106,0,7)]
def g110D7 (j : Nat) : Nat := if j = 0 then 0x5f else 0
def g110L : Nat → Packing
  | 7 => (1, 0, 1, 0, 0, 1, 0, g110D7)
  | _ => emptyPacking
def g110I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g110 : Forest := ⟨110, 7, fun i => (g110Y[i]?).getD (0,0), g110C, [[], [101], [49], [49, 101]], g110L, g110I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110P7n0 : block g110 7 0 1 = true := by decide +kernel
theorem g110B7 : block g110 7 0 1 = true := g110P7n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110T : checkedTables g110 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g110 0 0 0 = true)
  · exact (rfl : block g110 1 0 0 = true)
  · exact (rfl : block g110 2 0 0 = true)
  · exact (rfl : block g110 3 0 0 = true)
  · exact (rfl : block g110 4 0 0 = true)
  · exact (rfl : block g110 5 0 0 = true)
  · exact (rfl : block g110 6 0 0 = true)
  · exact g110B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110G : graphValid g110 (boundsBefore K109) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low110 : Lower true (varsX 110) (graphGoal 110) 8 := lower_forest (g:=g110) (i:=0) (hints:=17831216) (before_sound K109 V109) g110G g110T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K110 := extendKnown K109 8 [(110,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V110 : Known true K110 := extend_ok (m:=110) V109 low110 (by decide +kernel)

def g111Y : Array (Bits × Bits) := #[((((((((((((21105527597 * 1000000000000000 + 285772704526294) * 1000000000000000 + 998395169235481) * 1000000000000000 + 321955643197990) * 1000000000000000 + 117958934605087) * 1000000000000000 + 840133721087536) * 1000000000000000 + 354430165274961) * 1000000000000000 + 669141694903677) * 1000000000000000 + 668667469343902) * 1000000000000000 + 669504021997116) * 1000000000000000 + 158383246478503) * 1000000000000000 + 893245989923547), ((((((((43322963 * 1000000000000000 + 970637727371097) * 1000000000000000 + 512106425232148) * 1000000000000000 + 538067078184901) * 1000000000000000 + 921640883289446) * 1000000000000000 + 380955215814099) * 1000000000000000 + 904574725437112) * 1000000000000000 + 741843130690331) * 1000000000000000 + 125215603458048)),
    ((((((((((((25326633116 * 1000000000000000 + 742930057252675) * 1000000000000000 + 587572254514019) * 1000000000000000 + 185249768295912) * 1000000000000000 + 601739166447158) * 1000000000000000 + 300865402018621) * 1000000000000000 + 686808978122840) * 1000000000000000 + 863322946896619) * 1000000000000000 + 24026026445694) * 1000000000000000 + 357031459336547) * 1000000000000000 + 853533712789130) * 1000000000000000 + 48085844767598), ((((((533996 * 1000000000000000 + 758980227461313) * 1000000000000000 + 205737036502553) * 1000000000000000 + 800561090965122) * 1000000000000000 + 991489258482468) * 1000000000000000 + 476435771732978) * 1000000000000000 + 77882535378944)),
    ((((((((((((29796038960 * 1000000000000000 + 873984707343236) * 1000000000000000 + 762803931729493) * 1000000000000000 + 767114864738610) * 1000000000000000 + 947180710110042) * 1000000000000000 + 213318892461126) * 1000000000000000 + 612000926522659) * 1000000000000000 + 781375254584961) * 1000000000000000 + 623990877282601) * 1000000000000000 + 255439579344315) * 1000000000000000 + 595989282056570) * 1000000000000000 + 853136954834035), (((((((((390218568 * 1000000000000000 + 789498985599735) * 1000000000000000 + 683086413607305) * 1000000000000000 + 853140597972524) * 1000000000000000 + 422045544726636) * 1000000000000000 + 235740269636858) * 1000000000000000 + 212775265801130) * 1000000000000000 + 967988301185548) * 1000000000000000 + 455090695023291) * 1000000000000000 + 166512962863104)),
    ((((((((((((31535107382 * 1000000000000000 + 714886797999551) * 1000000000000000 + 625539833589618) * 1000000000000000 + 209528971228679) * 1000000000000000 + 594831362517141) * 1000000000000000 + 471443063166950) * 1000000000000000 + 636814961719592) * 1000000000000000 + 618262491482804) * 1000000000000000 + 827314942012181) * 1000000000000000 + 865350742383502) * 1000000000000000 + 189736732394386) * 1000000000000000 + 862075426095228), (((((((((390218568 * 1000000000000000 + 789499028922699) * 1000000000000000 + 653724145788218) * 1000000000000000 + 574767832587397) * 1000000000000000 + 98414392432572) * 1000000000000000 + 711925928314486) * 1000000000000000 + 387586752347333) * 1000000000000000 + 202491605988220) * 1000000000000000 + 272930485836822) * 1000000000000000 + 405295141552128)),
    (0x0, 0x0),
    ((((((((((((31657808336 * 1000000000000000 + 108597547753699) * 1000000000000000 + 750881915220428) * 1000000000000000 + 932610348853336) * 1000000000000000 + 418484196307796) * 1000000000000000 + 452624529681676) * 1000000000000000 + 479528831896160) * 1000000000000000 + 437776327482226) * 1000000000000000 + 875383978816185) * 1000000000000000 + 749928184862356) * 1000000000000000 + 626611701555513) * 1000000000000000 + 802393198264192), ((((((((((3514776401 * 1000000000000000 + 986871783852164) * 1000000000000000 + 419630644404542) * 1000000000000000 + 297149527584151) * 1000000000000000 + 35197457981604) * 1000000000000000 + 252504979945515) * 1000000000000000 + 283183547962217) * 1000000000000000 + 110112828495941) * 1000000000000000 + 804336640067680) * 1000000000000000 + 27059701040942) * 1000000000000000 + 574015245975552)),
    ((((((((((((31658291373 * 1000000000000000 + 815343152561577) * 1000000000000000 + 133498528083742) * 1000000000000000 + 269242280542581) * 1000000000000000 + 781199046252056) * 1000000000000000 + 70920365742733) * 1000000000000000 + 810881283188460) * 1000000000000000 + 163369650137241) * 1000000000000000 + 500945214248529) * 1000000000000000 + 204879655447940) * 1000000000000000 + 826633384805659) * 1000000000000000 + 916038649675776), (((((((((((31658291388 * 1000000000000000 + 557376844967920) * 1000000000000000 + 703642666253763) * 1000000000000000 + 603555281788267) * 1000000000000000 + 49197506518475) * 1000000000000000 + 203670787894802) * 1000000000000000 + 389436239211071) * 1000000000000000 + 917965923865333) * 1000000000000000 + 687061263291953) * 1000000000000000 + 64839869388051) * 1000000000000000 + 998120693455423) * 1000000000000000 + 181784124227584))]
def g111C : List ColumnInfo := [(1,0,110,0,8), (2,0,109,0,8), (3,0,108,0,5), (4,0,107,0,8), (5,0,106,0,7), (6,0,105,0,5), (8,0,103,0,8), (10,0,101,0,7), (32,0,79,0,8), (33,0,78,0,5), (34,0,77,0,5), (64,0,47,0,8), (65,0,46,0,5), (66,0,45,0,5)]
def g111D4 (j : Nat) : Nat := if j = 0 then (((((346476 * 1000000000000000 + 928644448518831) * 1000000000000000 + 198780688688447) * 1000000000000000 + 192800859804138) * 1000000000000000 + 787826311797210) * 1000000000000000 + 112594141253889) else 0
def g111D5 (j : Nat) : Nat := if j = 0 then ((((((((((((((((((((((((((1 * 1000000000000000 + 119102999354768) * 1000000000000000 + 428764352938291) * 1000000000000000 + 164295818838993) * 1000000000000000 + 137268062646312) * 1000000000000000 + 848075831261449) * 1000000000000000 + 826054287535513) * 1000000000000000 + 253643267262757) * 1000000000000000 + 381164205969096) * 1000000000000000 + 44738695669812) * 1000000000000000 + 556993492079279) * 1000000000000000 + 645030693435658) * 1000000000000000 + 174719241231123) * 1000000000000000 + 346522386610349) * 1000000000000000 + 27131006804417) * 1000000000000000 + 923455197243174) * 1000000000000000 + 817670506972510) * 1000000000000000 + 567665609026623) * 1000000000000000 + 154918593142061) * 1000000000000000 + 828508945853002) * 1000000000000000 + 307938025288215) * 1000000000000000 + 982788164736244) * 1000000000000000 + 291140429784379) * 1000000000000000 + 293749586490632) * 1000000000000000 + 587320977937666) * 1000000000000000 + 118075113810897) * 1000000000000000 + 720203533357313) else 0
def g111D6 (j : Nat) : Nat := if j = 0 then ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((88088768 * 1000000000000000 + 273847745942804) * 1000000000000000 + 419303506542597) * 1000000000000000 + 29057682850927) * 1000000000000000 + 54454469852439) * 1000000000000000 + 838390376047093) * 1000000000000000 + 963009798968047) * 1000000000000000 + 87669792444495) * 1000000000000000 + 217490543421576) * 1000000000000000 + 260223195902493) * 1000000000000000 + 632054310984606) * 1000000000000000 + 388334668395174) * 1000000000000000 + 641598546626949) * 1000000000000000 + 23848640242452) * 1000000000000000 + 821933224848372) * 1000000000000000 + 786066792470359) * 1000000000000000 + 581969107067513) * 1000000000000000 + 731501837822915) * 1000000000000000 + 801001440405377) * 1000000000000000 + 775053711380978) * 1000000000000000 + 556387349556994) * 1000000000000000 + 471925540432690) * 1000000000000000 + 244367904770679) * 1000000000000000 + 677650918992407) * 1000000000000000 + 917814449329318) * 1000000000000000 + 357146456664407) * 1000000000000000 + 18185702346389) * 1000000000000000 + 767484073800580) * 1000000000000000 + 358986224292044) * 1000000000000000 + 699237180210478) * 1000000000000000 + 959172935850975) * 1000000000000000 + 431985691444563) * 1000000000000000 + 627753267366946) * 1000000000000000 + 277024001038784) * 1000000000000000 + 195466882266867) * 1000000000000000 + 166089882513036) * 1000000000000000 + 441633671072177) * 1000000000000000 + 959281485493656) * 1000000000000000 + 581067363363385) * 1000000000000000 + 523417187993810) * 1000000000000000 + 528808767059719) * 1000000000000000 + 604887481599170) * 1000000000000000 + 966274955104493) * 1000000000000000 + 248222723915690) * 1000000000000000 + 186658649689607) * 1000000000000000 + 57528266460143) * 1000000000000000 + 183220883414825) * 1000000000000000 + 672588068148094) * 1000000000000000 + 204320942493776) * 1000000000000000 + 171513770353217) * 1000000000000000 + 44342170873008) * 1000000000000000 + 41941567431339) * 1000000000000000 + 497999218974645) * 1000000000000000 + 961892957225948) * 1000000000000000 + 709358180601247) * 1000000000000000 + 360070942780801) * 1000000000000000 + 674054248548606) * 1000000000000000 + 353289209491658) * 1000000000000000 + 928831921571688) * 1000000000000000 + 402219571722938) * 1000000000000000 + 580351274882762) * 1000000000000000 + 313088178572043) * 1000000000000000 + 318765411487787) * 1000000000000000 + 812934409972618) * 1000000000000000 + 715324998253613) * 1000000000000000 + 208516862273866) * 1000000000000000 + 397637368949414) * 1000000000000000 + 983028251167038) * 1000000000000000 + 251080262682431) * 1000000000000000 + 899353745664812) * 1000000000000000 + 739568117116231) * 1000000000000000 + 577277014955830) * 1000000000000000 + 743480814499770) * 1000000000000000 + 55633721055389) * 1000000000000000 + 582581280663580) * 1000000000000000 + 867189671931487) * 1000000000000000 + 992908397380943) * 1000000000000000 + 63254072629264) * 1000000000000000 + 38259039155779) * 1000000000000000 + 314788615990977) * 1000000000000000 + 125510223248126) * 1000000000000000 + 289411599567035) * 1000000000000000 + 909069535449571) * 1000000000000000 + 682726426115340) * 1000000000000000 + 384533520077383) * 1000000000000000 + 309239778824888) * 1000000000000000 + 674414160167016) * 1000000000000000 + 627936661619047) * 1000000000000000 + 581096464297904) * 1000000000000000 + 613347419037102) * 1000000000000000 + 575190849845581) * 1000000000000000 + 191138882919370) * 1000000000000000 + 279188723297742) * 1000000000000000 + 404211787763035) * 1000000000000000 + 38513236952817) * 1000000000000000 + 979888743676389) * 1000000000000000 + 474476385729403) * 1000000000000000 + 82877479947529) * 1000000000000000 + 321869254013858) * 1000000000000000 + 99492372873256) * 1000000000000000 + 443177582166087) * 1000000000000000 + 834645890586515) * 1000000000000000 + 31049476813298) * 1000000000000000 + 212551986187472) * 1000000000000000 + 922229981496473) * 1000000000000000 + 89491851174570) * 1000000000000000 + 252701310841802) * 1000000000000000 + 437696208329459) * 1000000000000000 + 672103484015318) * 1000000000000000 + 919723981364602) * 1000000000000000 + 998031411594202) * 1000000000000000 + 655827276654330) * 1000000000000000 + 177373237472637) * 1000000000000000 + 898497713458008) * 1000000000000000 + 177411165429003) * 1000000000000000 + 697176218450878) * 1000000000000000 + 892182951907295) * 1000000000000000 + 561544055060748) * 1000000000000000 + 923495164402583) * 1000000000000000 + 27327996369228) * 1000000000000000 + 445144434610433) else 0
def g111D7 (j : Nat) : Nat := if j = 0 then (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((4879710183 * 1000000000000000 + 394065294287922) * 1000000000000000 + 672739668179180) * 1000000000000000 + 997164993149000) * 1000000000000000 + 982899285617790) * 1000000000000000 + 357947759218924) * 1000000000000000 + 284407721375448) * 1000000000000000 + 821732011365295) * 1000000000000000 + 493883234345516) * 1000000000000000 + 337310151371367) * 1000000000000000 + 638505552478627) * 1000000000000000 + 698252251868365) * 1000000000000000 + 904529228600248) * 1000000000000000 + 721928012675414) * 1000000000000000 + 934718358875288) * 1000000000000000 + 387641072478599) * 1000000000000000 + 379986932249347) * 1000000000000000 + 301779437671802) * 1000000000000000 + 296792093167018) * 1000000000000000 + 718903214860125) * 1000000000000000 + 98801739429070) * 1000000000000000 + 664959775446201) * 1000000000000000 + 462434713277353) * 1000000000000000 + 604353776293097) * 1000000000000000 + 287568526711659) * 1000000000000000 + 616513918753670) * 1000000000000000 + 433241195855504) * 1000000000000000 + 933122028379979) * 1000000000000000 + 551333034629948) * 1000000000000000 + 927039004598101) * 1000000000000000 + 717371773951966) * 1000000000000000 + 778077876248774) * 1000000000000000 + 249137774114822) * 1000000000000000 + 701733327010725) * 1000000000000000 + 276996760142961) * 1000000000000000 + 522563831441534) * 1000000000000000 + 52802303113892) * 1000000000000000 + 326019963496099) * 1000000000000000 + 348795166605408) * 1000000000000000 + 629540929026926) * 1000000000000000 + 316640259806225) * 1000000000000000 + 681742286320977) * 1000000000000000 + 713904047500912) * 1000000000000000 + 109893282681438) * 1000000000000000 + 472942325737572) * 1000000000000000 + 500087038519650) * 1000000000000000 + 600972998528071) * 1000000000000000 + 401381888276911) * 1000000000000000 + 452797897156926) * 1000000000000000 + 560674782426025) * 1000000000000000 + 555423044442155) * 1000000000000000 + 418296813934001) * 1000000000000000 + 81144146819753) * 1000000000000000 + 723688303109659) * 1000000000000000 + 46807001051436) * 1000000000000000 + 345208811821803) * 1000000000000000 + 933877192235845) * 1000000000000000 + 886792862458401) * 1000000000000000 + 340939562056723) * 1000000000000000 + 538939289331614) * 1000000000000000 + 701204278845761) * 1000000000000000 + 998221957910657) * 1000000000000000 + 223764634724069) * 1000000000000000 + 504516249407864) * 1000000000000000 + 956339672159687) * 1000000000000000 + 522513418287751) * 1000000000000000 + 903785240399168) * 1000000000000000 + 586829902688269) * 1000000000000000 + 426974741088188) * 1000000000000000 + 204967072527264) * 1000000000000000 + 392512365045202) * 1000000000000000 + 287584242774320) * 1000000000000000 + 417805599617775) * 1000000000000000 + 211998747756566) * 1000000000000000 + 368973735775416) * 1000000000000000 + 949186423825488) * 1000000000000000 + 480253457179424) * 1000000000000000 + 432146661813249) * 1000000000000000 + 636301348270334) * 1000000000000000 + 224014892717708) * 1000000000000000 + 276501500725620) * 1000000000000000 + 290897823121755) * 1000000000000000 + 147566092198758) * 1000000000000000 + 840346071893525) * 1000000000000000 + 332563219004174) * 1000000000000000 + 872964281757778) * 1000000000000000 + 378522608834199) * 1000000000000000 + 716838742744777) * 1000000000000000 + 756195659270409) * 1000000000000000 + 851651686916301) * 1000000000000000 + 402159351990980) * 1000000000000000 + 442233317986232) * 1000000000000000 + 284712779499053) * 1000000000000000 + 745405727982023) * 1000000000000000 + 461727376940590) * 1000000000000000 + 372887773287358) * 1000000000000000 + 644444392665193) * 1000000000000000 + 546689922529983) * 1000000000000000 + 103019176429528) * 1000000000000000 + 936993313906482) * 1000000000000000 + 530236920654749) * 1000000000000000 + 780331443298257) * 1000000000000000 + 539277645785329) * 1000000000000000 + 305845431823448) * 1000000000000000 + 164532173852875) * 1000000000000000 + 496769571290943) * 1000000000000000 + 197950646899005) * 1000000000000000 + 703569292855790) * 1000000000000000 + 912551598288652) * 1000000000000000 + 342001312578446) * 1000000000000000 + 448236153924240) * 1000000000000000 + 847928654061125) * 1000000000000000 + 4428179356083) * 1000000000000000 + 747580292864326) * 1000000000000000 + 598670155452519) * 1000000000000000 + 201940283329397) * 1000000000000000 + 899095126037522) * 1000000000000000 + 959647902939204) * 1000000000000000 + 631606699196123) * 1000000000000000 + 327978178278907) * 1000000000000000 + 795187839291608) * 1000000000000000 + 596129630738210) * 1000000000000000 + 844668110351675) * 1000000000000000 + 680355663978475) * 1000000000000000 + 856210356748500) * 1000000000000000 + 447641426922125) * 1000000000000000 + 901792119639227) * 1000000000000000 + 630995928345052) * 1000000000000000 + 459890916989292) * 1000000000000000 + 311138156082892) * 1000000000000000 + 778114973205783) * 1000000000000000 + 799902732135172) * 1000000000000000 + 730575475341307) * 1000000000000000 + 554759863928381) * 1000000000000000 + 461203685510943) * 1000000000000000 + 521942608810241) else 0
def g111D8 (j : Nat) : Nat := if j = 0 then ((((((((((((((((((((((((((((((((((((((((85174709055977 * 1000000000000000 + 745158694852483) * 1000000000000000 + 418464577731102) * 1000000000000000 + 260952616195319) * 1000000000000000 + 700105803485153) * 1000000000000000 + 182566948143518) * 1000000000000000 + 477982411628985) * 1000000000000000 + 489013844600031) * 1000000000000000 + 112312754096463) * 1000000000000000 + 781185337271514) * 1000000000000000 + 727199954284278) * 1000000000000000 + 421318778316305) * 1000000000000000 + 31102023389387) * 1000000000000000 + 650076604708278) * 1000000000000000 + 450676028080838) * 1000000000000000 + 198109501263643) * 1000000000000000 + 197857121808844) * 1000000000000000 + 734945254175457) * 1000000000000000 + 232110820854080) * 1000000000000000 + 572256697546910) * 1000000000000000 + 223407050645912) * 1000000000000000 + 667945918763601) * 1000000000000000 + 483125820671811) * 1000000000000000 + 325932588100556) * 1000000000000000 + 807554469406244) * 1000000000000000 + 87085510238598) * 1000000000000000 + 892434606216527) * 1000000000000000 + 258608803134913) * 1000000000000000 + 775649651107229) * 1000000000000000 + 16119916052288) * 1000000000000000 + 368806416407018) * 1000000000000000 + 572992931875093) * 1000000000000000 + 714424466315015) * 1000000000000000 + 3998617323667) * 1000000000000000 + 171670349606247) * 1000000000000000 + 623811709712070) * 1000000000000000 + 575422457009394) * 1000000000000000 + 236432226182124) * 1000000000000000 + 265497008138616) * 1000000000000000 + 554297338959036) * 1000000000000000 + 100558541033729) else 0
def g111D9 (j : Nat) : Nat := if j = 0 then (((((5474993948 * 1000000000000000 + 185267427993564) * 1000000000000000 + 663353506965670) * 1000000000000000 + 242641810993347) * 1000000000000000 + 395163445747607) * 1000000000000000 + 43892946009345) else 0
def g111D10 (j : Nat) : Nat := if j = 0 then 0x170ec862043f else 0
def g111L : Nat → Packing
  | 4 => (3, 6, 4, 0, 0, 5, 0, g111D4)
  | 5 => (17, 5, 4, 0, 0, 8, 0, g111D5)
  | 6 => (74, 4, 4, 0, 0, 11, 0, g111D6)
  | 7 => (63, 3, 4, 0, 0, 12, 0, g111D7)
  | 8 => (16, 2, 4, 0, 0, 11, 0, g111D8)
  | 9 => (3, 1, 4, 0, 0, 8, 0, g111D9)
  | 10 => (1, 0, 4, 0, 0, 1, 0, g111D10)
  | _ => emptyPacking
def g111I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => lookupShort 4 13 2 7 2 3 (fun j => if j=0 then (425857620356478 * 1000000000000000 + 140665580036224) else 0) tag
  | 6, tag => lookupShort 13 39 2 10 5 3 (fun j => if j=0 then ((((((((127692 * 1000000000000000 + 579252632390659) * 1000000000000000 + 849266229412565) * 1000000000000000 + 902979585702687) * 1000000000000000 + 788041489894301) * 1000000000000000 + 529741434974751) * 1000000000000000 + 658120341781224) * 1000000000000000 + 845086896155249) * 1000000000000000 + 770982489326112) else 0) tag
  | 7, tag => lookupShort 73 219 4 12 7 3 (fun j => if j=0 then ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((763499410 * 1000000000000000 + 428645091796141) * 1000000000000000 + 977608660151201) * 1000000000000000 + 226377297351515) * 1000000000000000 + 91529900990202) * 1000000000000000 + 511603789964076) * 1000000000000000 + 38761777703487) * 1000000000000000 + 327340143903353) * 1000000000000000 + 711870940436709) * 1000000000000000 + 400175615717616) * 1000000000000000 + 846856073072203) * 1000000000000000 + 220166309219026) * 1000000000000000 + 891233756535136) * 1000000000000000 + 629160894344096) * 1000000000000000 + 635226160037149) * 1000000000000000 + 101865466757188) * 1000000000000000 + 320831284101636) * 1000000000000000 + 144242478847791) * 1000000000000000 + 373759994174547) * 1000000000000000 + 987083316348419) * 1000000000000000 + 660274577719857) * 1000000000000000 + 93864631618407) * 1000000000000000 + 40955352718514) * 1000000000000000 + 931251795571978) * 1000000000000000 + 725661432936124) * 1000000000000000 + 196332396646769) * 1000000000000000 + 886747730030754) * 1000000000000000 + 880368361170798) * 1000000000000000 + 754927433635333) * 1000000000000000 + 969306163632637) * 1000000000000000 + 790498663307081) * 1000000000000000 + 438445341029873) * 1000000000000000 + 996244975728224) * 1000000000000000 + 995182264889209) * 1000000000000000 + 433915497027878) * 1000000000000000 + 654487536975279) * 1000000000000000 + 796552076834017) * 1000000000000000 + 883608683724506) * 1000000000000000 + 959226456956253) * 1000000000000000 + 42481784791692) * 1000000000000000 + 299310127636020) * 1000000000000000 + 217443387271160) * 1000000000000000 + 295485897606479) * 1000000000000000 + 505208725800271) * 1000000000000000 + 52880626324794) * 1000000000000000 + 264616757418601) * 1000000000000000 + 673440054206751) * 1000000000000000 + 54108835639684) * 1000000000000000 + 63543123446617) * 1000000000000000 + 491632670404058) * 1000000000000000 + 560980421112669) * 1000000000000000 + 762450137177193) * 1000000000000000 + 349643902701419) * 1000000000000000 + 409397753106237) * 1000000000000000 + 47685871943282) * 1000000000000000 + 148007060440184) * 1000000000000000 + 160569780519688) * 1000000000000000 + 411549653621390) * 1000000000000000 + 374827733360643) else 0) tag
  | 8, tag => lookupShort 64 192 4 11 6 3 (fun j => if j=0 then (((((((((((((((((((((((((((((((((((((((((((((231734426793841 * 1000000000000000 + 933723773137850) * 1000000000000000 + 674136146458745) * 1000000000000000 + 739833287452600) * 1000000000000000 + 326451538099911) * 1000000000000000 + 676045558691899) * 1000000000000000 + 780563779530148) * 1000000000000000 + 22000417513442) * 1000000000000000 + 53053073213380) * 1000000000000000 + 822958480303583) * 1000000000000000 + 483274681678718) * 1000000000000000 + 608893894831945) * 1000000000000000 + 435108981708311) * 1000000000000000 + 990308874299892) * 1000000000000000 + 157122554497024) * 1000000000000000 + 580215932623510) * 1000000000000000 + 381204500611334) * 1000000000000000 + 231470016907592) * 1000000000000000 + 787197661451403) * 1000000000000000 + 585316514892093) * 1000000000000000 + 249993852937689) * 1000000000000000 + 496252197681732) * 1000000000000000 + 200710444454793) * 1000000000000000 + 13915651227768) * 1000000000000000 + 810155996533050) * 1000000000000000 + 67871810026404) * 1000000000000000 + 428732853943204) * 1000000000000000 + 162023958492670) * 1000000000000000 + 775734295431576) * 1000000000000000 + 524104211510644) * 1000000000000000 + 807238729909575) * 1000000000000000 + 767513728557040) * 1000000000000000 + 952480836695418) * 1000000000000000 + 307175716580119) * 1000000000000000 + 19002320878125) * 1000000000000000 + 507871882119970) * 1000000000000000 + 307361607686145) * 1000000000000000 + 51520899152941) * 1000000000000000 + 43107858943065) * 1000000000000000 + 426206233886014) * 1000000000000000 + 667351682244565) * 1000000000000000 + 345001476274829) * 1000000000000000 + 418336308313140) * 1000000000000000 + 246059908812665) * 1000000000000000 + 231304161717831) * 1000000000000000 + 921039932204848) else 0) tag
  | 9, tag => lookupShort 25 76 5 10 4 4 (fun j => if j=0 then (((((((((((((((((97842089896 * 1000000000000000 + 339406326806814) * 1000000000000000 + 278015538042774) * 1000000000000000 + 19739305862413) * 1000000000000000 + 458811393902303) * 1000000000000000 + 284229204151721) * 1000000000000000 + 93011464863052) * 1000000000000000 + 472901091490072) * 1000000000000000 + 309506383544424) * 1000000000000000 + 213281366794838) * 1000000000000000 + 384927522255530) * 1000000000000000 + 769097482465259) * 1000000000000000 + 550099969299068) * 1000000000000000 + 139693274340276) * 1000000000000000 + 956091348799696) * 1000000000000000 + 964208732098909) * 1000000000000000 + 776338812338514) * 1000000000000000 + 829245205708800) else 0) tag
  | 10, tag => lookupShort 7 21 2 8 2 4 (fun j => if j=0 then (((2322697745 * 1000000000000000 + 600003827331010) * 1000000000000000 + 490450134113210) * 1000000000000000 + 942289392136210) else 0) tag
  | _, _ => none
def g111 : Forest := ⟨111, 10, fun i => (g111Y[i]?).getD (0,0), g111C, [[], [101], [49], [49, 101], [16, 50], [16, 50, 101], [16, 33, 50], [16, 33, 50, 101], [32], [32, 101], [32, 49], [32, 49, 101], [48, 49, 50], [48, 49, 50, 101], [48, 33], [48, 33, 101]], g111L, g111I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P4n0 : block g111 4 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P4n2 : block g111 4 2 1 = true := by decide +kernel
theorem g111B4 : block g111 4 0 3 = true := (@block_merge g111 4 0 2 1 g111P4n0 g111P4n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P5n0 : block g111 5 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P5n2 : block g111 5 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P5n4 : block g111 5 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P5n6 : block g111 5 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P5n8 : block g111 5 8 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P5n10 : block g111 5 10 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P5n12 : block g111 5 12 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P5n14 : block g111 5 14 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P5n16 : block g111 5 16 1 = true := by decide +kernel
theorem g111B5 : block g111 5 0 17 = true := (@block_merge g111 5 0 8 9 (@block_merge g111 5 0 4 4 (@block_merge g111 5 0 2 2 g111P5n0 g111P5n2) (@block_merge g111 5 4 2 2 g111P5n4 g111P5n6)) (@block_merge g111 5 8 4 5 (@block_merge g111 5 8 2 2 g111P5n8 g111P5n10) (@block_merge g111 5 12 2 3 g111P5n12 (@block_merge g111 5 14 2 1 g111P5n14 g111P5n16))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n0 : block g111 6 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n2 : block g111 6 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n4 : block g111 6 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n6 : block g111 6 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n8 : block g111 6 8 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n10 : block g111 6 10 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n12 : block g111 6 12 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n14 : block g111 6 14 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n16 : block g111 6 16 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n18 : block g111 6 18 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n20 : block g111 6 20 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n22 : block g111 6 22 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n24 : block g111 6 24 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n26 : block g111 6 26 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n28 : block g111 6 28 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n30 : block g111 6 30 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n32 : block g111 6 32 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n34 : block g111 6 34 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n36 : block g111 6 36 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n38 : block g111 6 38 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n40 : block g111 6 40 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n42 : block g111 6 42 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n44 : block g111 6 44 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n46 : block g111 6 46 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n48 : block g111 6 48 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n50 : block g111 6 50 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n52 : block g111 6 52 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n54 : block g111 6 54 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n56 : block g111 6 56 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n58 : block g111 6 58 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n60 : block g111 6 60 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n62 : block g111 6 62 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n64 : block g111 6 64 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n66 : block g111 6 66 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n68 : block g111 6 68 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n70 : block g111 6 70 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6n72 : block g111 6 72 2 = true := by decide +kernel
theorem g111B6 : block g111 6 0 74 = true := (@block_merge g111 6 0 36 38 (@block_merge g111 6 0 18 18 (@block_merge g111 6 0 8 10 (@block_merge g111 6 0 4 4 (@block_merge g111 6 0 2 2 g111P6n0 g111P6n2) (@block_merge g111 6 4 2 2 g111P6n4 g111P6n6)) (@block_merge g111 6 8 4 6 (@block_merge g111 6 8 2 2 g111P6n8 g111P6n10) (@block_merge g111 6 12 2 4 g111P6n12 (@block_merge g111 6 14 2 2 g111P6n14 g111P6n16)))) (@block_merge g111 6 18 8 10 (@block_merge g111 6 18 4 4 (@block_merge g111 6 18 2 2 g111P6n18 g111P6n20) (@block_merge g111 6 22 2 2 g111P6n22 g111P6n24)) (@block_merge g111 6 26 4 6 (@block_merge g111 6 26 2 2 g111P6n26 g111P6n28) (@block_merge g111 6 30 2 4 g111P6n30 (@block_merge g111 6 32 2 2 g111P6n32 g111P6n34))))) (@block_merge g111 6 36 18 20 (@block_merge g111 6 36 8 10 (@block_merge g111 6 36 4 4 (@block_merge g111 6 36 2 2 g111P6n36 g111P6n38) (@block_merge g111 6 40 2 2 g111P6n40 g111P6n42)) (@block_merge g111 6 44 4 6 (@block_merge g111 6 44 2 2 g111P6n44 g111P6n46) (@block_merge g111 6 48 2 4 g111P6n48 (@block_merge g111 6 50 2 2 g111P6n50 g111P6n52)))) (@block_merge g111 6 54 10 10 (@block_merge g111 6 54 4 6 (@block_merge g111 6 54 2 2 g111P6n54 g111P6n56) (@block_merge g111 6 58 2 4 g111P6n58 (@block_merge g111 6 60 2 2 g111P6n60 g111P6n62))) (@block_merge g111 6 64 4 6 (@block_merge g111 6 64 2 2 g111P6n64 g111P6n66) (@block_merge g111 6 68 2 4 g111P6n68 (@block_merge g111 6 70 2 2 g111P6n70 g111P6n72))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n0 : block g111 7 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n2 : block g111 7 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n4 : block g111 7 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n6 : block g111 7 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n8 : block g111 7 8 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n10 : block g111 7 10 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n12 : block g111 7 12 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n14 : block g111 7 14 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n16 : block g111 7 16 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n18 : block g111 7 18 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n20 : block g111 7 20 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n22 : block g111 7 22 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n24 : block g111 7 24 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n26 : block g111 7 26 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n28 : block g111 7 28 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n30 : block g111 7 30 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n32 : block g111 7 32 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n34 : block g111 7 34 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n36 : block g111 7 36 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n38 : block g111 7 38 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n40 : block g111 7 40 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n42 : block g111 7 42 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n44 : block g111 7 44 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n46 : block g111 7 46 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n48 : block g111 7 48 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n50 : block g111 7 50 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n52 : block g111 7 52 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n54 : block g111 7 54 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n56 : block g111 7 56 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n58 : block g111 7 58 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n60 : block g111 7 60 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7n62 : block g111 7 62 1 = true := by decide +kernel
theorem g111B7 : block g111 7 0 63 = true := (@block_merge g111 7 0 32 31 (@block_merge g111 7 0 16 16 (@block_merge g111 7 0 8 8 (@block_merge g111 7 0 4 4 (@block_merge g111 7 0 2 2 g111P7n0 g111P7n2) (@block_merge g111 7 4 2 2 g111P7n4 g111P7n6)) (@block_merge g111 7 8 4 4 (@block_merge g111 7 8 2 2 g111P7n8 g111P7n10) (@block_merge g111 7 12 2 2 g111P7n12 g111P7n14))) (@block_merge g111 7 16 8 8 (@block_merge g111 7 16 4 4 (@block_merge g111 7 16 2 2 g111P7n16 g111P7n18) (@block_merge g111 7 20 2 2 g111P7n20 g111P7n22)) (@block_merge g111 7 24 4 4 (@block_merge g111 7 24 2 2 g111P7n24 g111P7n26) (@block_merge g111 7 28 2 2 g111P7n28 g111P7n30)))) (@block_merge g111 7 32 16 15 (@block_merge g111 7 32 8 8 (@block_merge g111 7 32 4 4 (@block_merge g111 7 32 2 2 g111P7n32 g111P7n34) (@block_merge g111 7 36 2 2 g111P7n36 g111P7n38)) (@block_merge g111 7 40 4 4 (@block_merge g111 7 40 2 2 g111P7n40 g111P7n42) (@block_merge g111 7 44 2 2 g111P7n44 g111P7n46))) (@block_merge g111 7 48 8 7 (@block_merge g111 7 48 4 4 (@block_merge g111 7 48 2 2 g111P7n48 g111P7n50) (@block_merge g111 7 52 2 2 g111P7n52 g111P7n54)) (@block_merge g111 7 56 4 3 (@block_merge g111 7 56 2 2 g111P7n56 g111P7n58) (@block_merge g111 7 60 2 1 g111P7n60 g111P7n62)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P8n0 : block g111 8 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P8n2 : block g111 8 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P8n4 : block g111 8 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P8n6 : block g111 8 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P8n8 : block g111 8 8 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P8n10 : block g111 8 10 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P8n12 : block g111 8 12 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P8n14 : block g111 8 14 2 = true := by decide +kernel
theorem g111B8 : block g111 8 0 16 = true := (@block_merge g111 8 0 8 8 (@block_merge g111 8 0 4 4 (@block_merge g111 8 0 2 2 g111P8n0 g111P8n2) (@block_merge g111 8 4 2 2 g111P8n4 g111P8n6)) (@block_merge g111 8 8 4 4 (@block_merge g111 8 8 2 2 g111P8n8 g111P8n10) (@block_merge g111 8 12 2 2 g111P8n12 g111P8n14)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P9n0 : block g111 9 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P9n2 : block g111 9 2 1 = true := by decide +kernel
theorem g111B9 : block g111 9 0 3 = true := (@block_merge g111 9 0 2 1 g111P9n0 g111P9n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P10n0 : block g111 10 0 1 = true := by decide +kernel
theorem g111B10 : block g111 10 0 1 = true := g111P10n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111T : checkedTables g111 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g111 0 0 0 = true)
  · exact (rfl : block g111 1 0 0 = true)
  · exact (rfl : block g111 2 0 0 = true)
  · exact (rfl : block g111 3 0 0 = true)
  · exact g111B4
  · exact g111B5
  · exact g111B6
  · exact g111B7
  · exact g111B8
  · exact g111B9
  · exact g111B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111G : graphValid g111 (boundsBefore K110) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low111 : Lower true (varsX 111) (graphGoal 111) 11 := lower_forest (g:=g111) (i:=0) (hints:=4146) (before_sound K110 V110) g111G g111T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def edgeSignature : Sig := ((((((((((13407 * 1000000000000000 + 807929942597087) * 1000000000000000 + 217766682302943) * 1000000000000000 + 741812108260908) * 1000000000000000 + 400131728110382) * 1000000000000000 + 347918577993471) * 1000000000000000 + 23237209911833) * 1000000000000000 + 786484516109460) * 1000000000000000 + 91639619333255) * 1000000000000000 + 185200617675751) * 1000000000000000 + 31475674065408)
theorem edgeProper : proper edgeSignature := by unfold proper; decide +kernel
def target (x : Fin 7 → Bool) : Bool := decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[
  ⟨.or, [5, 6]⟩,
  ⟨.or, [1, 2]⟩,
  ⟨.or, [3, 5]⟩,
  ⟨.or, [0, 6]⟩,
  ⟨.or, [1, 4]⟩,
  ⟨.or, [0, 11]⟩,
  ⟨.or, [3, 12]⟩,
  ⟨.and, [7, 13]⟩,
  ⟨.and, [4, 8]⟩,
  ⟨.and, [9, 10]⟩,
  ⟨.or, [14, 15]⟩,
  ⟨.or, [16, 17]⟩], 18⟩
theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 7 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel
theorem witnessSize : smallCircuit.gates.length = 12 := rfl

theorem noNotReuse {gates : List Gate} (fit : ∀ g ∈ gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (h : ∀ g ∈ gates, g.op ≠ GateOp.not) :
    ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨ops,arity⟩ := fit g hg
  refine ⟨?_,arity⟩
  rcases ops with a | b | c
  · exact Or.inl a
  · exact Or.inr b
  · exact (h g hg c).elim

def sevenInputs : List Sig := vars 127
def sampleSeven (r : Row) (i : Fin 7) : Bool := bit r (sevenInputs.getD i.val zero)
theorem sevenList : List.ofFn (fun i : Fin 7 => sevenInputs.getD i.val zero) = sevenInputs := rfl
theorem sevenSampled (r : Row) : List.ofFn (sampleSeven r) = sevenInputs.map (bit r) := by
  rw [←sevenList,List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sevenTable : ∀ r : Row, bit r edgeSignature = target (sampleSeven r) := by decide +kernel

theorem sevenEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates sevenInputs).getD i zero) =
      (C.wires (List.ofFn (sampleSeven r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sevenSampled]
  rfl

def lowRow (i : Fin 7) : Row := Fin.ofNat 512 (1 <<< ([3, 4, 4, 0, 1, 0, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 7) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (1 <<< ([3, 4, 4, 0, 1, 0, 0] : List Nat).getD i.val 0))

set_option maxHeartbeats 1000000 in
theorem allSevenRequired :
    (∀ i : Fin 7, bit (lowRow i) edgeSignature ≠ bit (highRow i) edgeSignature) ∧
    (∀ i j : Fin 7, i ≠ j →
      bit (lowRow i) (sevenInputs.getD j.val zero) =
      bit (highRow i) (sevenInputs.getD j.val zero)) := by decide +kernel

theorem physicalSigned (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true edgeSignature k sevenInputs.toFinset := by
  have goalEq : (execute C.gates sevenInputs).getD C.output zero = edgeSignature := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (sevenEval C legal C.output r).trans ((computes (sampleSeven r)).trans (sevenTable r).symm)
  have out := get_rep (u:=true) (execute C.gates sevenInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 edgeSignature = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates sevenInputs legal (by simp) edgeProper
    (out.resolve_right (fun h => h edgeProper))
  have ns : sevenInputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have idx (a : Sig) (ha : a ∈ sevenInputs) : ∃ i : Fin 7, sevenInputs.getD i.val zero = a := by
    rw [←sevenList] at ha
    exact List.mem_ofFn.mp ha
  have eq : S = sevenInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨i,rfl⟩ := idx a (List.mem_toFinset.mp ha)
      apply raw_required run sevenInputs (sevenInputs.getD i.val zero) sub (lowRow i) (highRow i)
        (allSevenRequired.1 i)
      intro v hv hn
      obtain ⟨j,rfl⟩ := idx v hv
      apply allSevenRequired.2 i j
      rintro rfl
      exact hn rfl
  exact ⟨k,hk,eq ▸ run⟩

theorem replaceShort
    (lower : Impossible true edgeSignature 10 sevenInputs.toFinset) (gates : List Gate) (o : Nat)
    (fit : ∀ g ∈ gates, (g.op=GateOp.and ∨ g.op=GateOp.or ∨ g.op=GateOp.not) ∧ g.inputs.length≤2)
    (correct : ∀ x : Fin 7 → Bool, (Circuit.mk gates o).eval (List.ofFn x)=target x) :
    ∃ (gs : List Gate) (out : Nat), (∀ g ∈ gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) ∧
       gs.length≤gates.length ∧ ∀ x : Fin 7 → Bool, (Circuit.mk gs out).eval (List.ofFn x)=target x := by
  classical
  by_cases big : 12 ≤ gates.length
  · exact ⟨smallCircuit.gates,smallCircuit.output,witnessMonotone,(by simpa only [witnessSize] using big),witnessCorrect⟩
  by_cases mono : ∀ g ∈ gates, g.op ≠ GateOp.not
  · exact ⟨gates,o,noNotReuse fit mono,Nat.le_refl _,correct⟩
  push Not at mono
  obtain ⟨g,hg,hop⟩ := mono
  have lt : gates.countP (fun q => !isNot q) < gates.length := by
    rcases Nat.lt_or_ge (gates.countP (fun q => !isNot q)) gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
      simp [isNot,hop] at eq
  have legal : PEqualNP.MetaComplexity.FanInTwo (Circuit.mk gates o) := by
    intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using fit g hg
  obtain ⟨k,hk,run⟩ := physicalSigned (Circuit.mk gates o) legal correct
  change k ≤ gates.countP (fun q => !isNot q) at hk
  exact (lower k (by omega) run).elim

def toMinor : List Move := ([50, 66] : List Nat).map swapRows ++ fixRows 4 0
def removed : List (Sig × Row × Row) := [(sevenInputs.getD 2 zero, 16, 20)]
theorem restricted : Lower true sevenInputs edgeSignature 12 := by
  have h := lift_ok (u := true) (ms := toMinor) (T := edgeSignature) (raw := sevenInputs)
    (base := varsX 111) (G := graphGoal 111) (xs := removed)
    (by decide +kernel) edgeProper (proper_of _ (by decide +kernel)) low111
  exact h

theorem shortImpossible : Impossible true edgeSignature 10 sevenInputs.toFinset := by
  intro k small run
  have steps := list_run run sevenInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper edgeProper)
    steps (sevenInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := restricted q bank built hit
  omega

end PEqualNP.Outside.L_meta_121926.SmallBody

namespace PEqualNP.Outside.L_meta_121926.SmallResult

theorem noSavings : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fit _ correct
  exact PEqualNP.Outside.L_meta_121926.SmallBody.replaceShort PEqualNP.Outside.L_meta_121926.SmallBody.shortImpossible gates o fit correct

end PEqualNP.Outside.L_meta_121926.SmallResult

namespace PEqualNP.Outside.L_meta_121926.TwinLift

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

def ren (i : Nat) : Nat := if i < 7 then ([0, 1, 2, 3, 4, 8, 7] : List ℕ).getD i 0 else i + 2

def merged (x : Fin 8 → Bool) : Fin 7 → Bool := ![x 0, x 1, x 2, x 3, x 4, x 5 || x 6, x 7]

def firstGate : Gate := ⟨.or, [5, 6]⟩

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

end PEqualNP.Outside.L_meta_121926.TwinLift

namespace PEqualNP.Outside.L_meta_121926.Elim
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

end PEqualNP.Outside.L_meta_121926.Elim

namespace PEqualNP.Outside.L_meta_121926.Permute
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity TwinLift

def reorder (y : Fin 8 → Bool) : Fin 8 → Bool := ![y 0, y 1, y 2, y 3, y 4, y 5, y 7, y 6]
def perm (i : ℕ) : ℕ := if i < 8 then ([0, 1, 2, 3, 4, 5, 7, 6] : List ℕ).getD i 0 else i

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

end PEqualNP.Outside.L_meta_121926.Permute

namespace PEqualNP.Outside.L_meta_121926.Target

def edge {n : ℕ} (es : List ℕ) (x : Fin n → Bool) := decide (∃ i < es.length / 2,
    (List.ofFn x).getD (es.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (es.getD (2 * i + 1) 0) false = true)
def graph7 : (Fin 7 → Bool) → Bool := edge [0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6]
def graph8 : (Fin 8 → Bool) → Bool := edge [0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7]
def standard (x : Fin 8 → Bool) : Bool := graph8 (Permute.reorder x)

theorem dep : ∃ x : Fin 8 → Bool, standard (Function.update x (Fin.last 7) (!x (Fin.last 7))) ≠ standard x :=
  ⟨fun i => decide (i = 0), by decide +kernel⟩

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
end PEqualNP.Outside.L_meta_121926.Target

open PEqualNP.Outside.L_meta_121926 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_121926 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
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
