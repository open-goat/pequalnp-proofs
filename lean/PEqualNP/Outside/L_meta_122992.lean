import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_122992.SmallBody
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
def graph : Sig := ((((((((((13407 * 1000000000000000 + 807929942597095) * 1000000000000000 + 939831373850232) * 1000000000000000 + 264944367815085) * 1000000000000000 + 871300467090509) * 1000000000000000 + 100011958363762) * 1000000000000000 + 923929773420117) * 1000000000000000 + 397595396703524) * 1000000000000000 + 943728017401052) * 1000000000000000 + 619527632746357) * 1000000000000000 + 984670288637088)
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
  (x 0 &&& x 2) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 4 &&& x 5) ||| (x 0 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 6)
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

abbrev Bits := BitVec 1695
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 1695 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 1695 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 1695 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 1695 → Row) (x : Decor) := x.2 = pairSig r s x.1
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

def asRow (cols : Nat → Bits) (i : Fin 1695) : Row :=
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
theorem asRow_bit (cols : Nat → Bits) (i : Fin 1695) (j : Fin 9) :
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
  (x 0 &&& x 2) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 4 &&& x 5) ||| (x 0 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 6)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 1695) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 1695) :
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
    if (rs ||| column d z.2) != BitVec.allOnes 1695 then true else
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
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 1695) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 1695 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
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
theorem chart_bit (m : Nat) (v : Nat → Bits) (i : Fin 1695) :
    bit (asRow v i) (chartGoal m) = (chartSamples m v).getLsbD i.val := by
  exact bit_liftGoal m v i
theorem chart_pairs {m : Nat} {p q : Nat → Bits}
    (hp : chartSamples m p = BitVec.allOnes 1695) (hq : chartSamples m q = 0) :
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
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 1695) &&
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
def target (x : Fin 7 → Bool) : Bool := decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [13, 18]⟩], 19⟩

theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 7 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 13 := rfl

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
theorem sevenTable : ∀ r : Row, bit r graph = target (sampleSeven r) := by decide +kernel

theorem sevenEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates sevenInputs).getD i zero) =
      (C.wires (List.ofFn (sampleSeven r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sevenSampled]
  rfl

def lowRow (i : Fin 7) : Row := Fin.ofNat 512 (1 <<< ([2, 3, 0, 1, 0, 0, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 7) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (1 <<< ([2, 3, 0, 1, 0, 0, 0] : List Nat).getD i.val 0))

set_option maxHeartbeats 1000000 in
theorem allSevenRequired :
    (∀ i : Fin 7, bit (lowRow i) graph ≠ bit (highRow i) graph) ∧
    (∀ i j : Fin 7, i ≠ j →
      bit (lowRow i) (sevenInputs.getD j.val zero) =
      bit (highRow i) (sevenInputs.getD j.val zero)) := by decide +kernel

theorem physicalSigned (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k sevenInputs.toFinset := by
  have goalEq : (execute C.gates sevenInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (sevenEval C legal C.output r).trans ((computes (sampleSeven r)).trans (sevenTable r).symm)
  have out := get_rep (u:=true) (execute C.gates sevenInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates sevenInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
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
    (lower : Impossible true graph 11 sevenInputs.toFinset) (gates : List Gate) (o : Nat)
    (fit : ∀ g ∈ gates, (g.op=GateOp.and ∨ g.op=GateOp.or ∨ g.op=GateOp.not) ∧ g.inputs.length≤2)
    (correct : ∀ x : Fin 7 → Bool, (Circuit.mk gates o).eval (List.ofFn x)=target x) :
    ∃ (gs : List Gate) (out : Nat), (∀ g ∈ gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) ∧
       gs.length≤gates.length ∧ ∀ x : Fin 7 → Bool, (Circuit.mk gs out).eval (List.ofFn x)=target x := by
  classical
  by_cases big : 13 ≤ gates.length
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

def repeatRows (k value : Nat) : Bits := BitVec.ofNat 1695 (value * ((2 ^ (k * ((1695 + k - 1) / k)) - 1) / (2 ^ k - 1)))

def g21Y : Array (Bits × Bits) := #[((repeatRows 16 0xbbbb), (repeatRows 16 0xf0)),
    (0x0, 0x0),
    ((repeatRows 16 0xdddd), (repeatRows 16 0xf00)),
    (0x0, 0x0),
    ((repeatRows 16 0xeeee), (repeatRows 16 0xf000)),
    (0x0, 0x0),
    (0x0, 0x0)]
def g21C : List ColumnInfo := []
def g21D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g21L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g21D3)
  | _ => emptyPacking
def g21I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g21 : Forest := ⟨21, 3, fun i => (g21Y[i]?).getD (0,0), g21C, [[], [66], [32], [32, 66], [64, 66], [64]], g21L, g21I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g21P3n0 : block g21 3 0 1 = true := by decide +kernel
theorem g21B3 : block g21 3 0 1 = true := g21P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g21T : checkedTables g21 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g21 0 0 0 = true)
  · exact (rfl : block g21 1 0 0 = true)
  · exact (rfl : block g21 2 0 0 = true)
  · exact g21B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g21G : graphValid g21 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low21 : Lower true (varsX 21) (graphGoal 21) 4 := lower_forest (g:=g21) (i:=0) (hints:=2) (before_sound [] baseKnown) g21G g21T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K21 := extendKnown [] 4 [(21,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V21 : Known true K21 := extend_ok (m:=21) baseKnown low21 (by decide +kernel)

def g42Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((repeatRows 16 0xbbbb), (repeatRows 16 0xf0)),
    (0x0, 0x0),
    ((repeatRows 16 0xdddd), (repeatRows 16 0xf00)),
    (0x0, 0x0),
    ((repeatRows 16 0xeeee), (repeatRows 16 0xf000)),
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
theorem g42G : graphValid g42 (boundsBefore K21) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low42 : Lower true (varsX 42) (graphGoal 42) 4 := lower_forest (g:=g42) (i:=0) (hints:=1052720) (before_sound K21 V21) g42G g42T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K42 := extendKnown K21 4 [(42,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V42 : Known true K42 := extend_ok (m:=42) V21 low42 (by decide +kernel)

def g49Y : Array (Bits × Bits) := #[((repeatRows 16 0xbbbb), (repeatRows 16 0xf0)),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 16 0xdddd), (repeatRows 16 0xf00)),
    ((repeatRows 16 0xeeee), (repeatRows 16 0xf000)),
    (0x0, 0x0)]
def g49C : List ColumnInfo := []
def g49D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g49L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g49D3)
  | _ => emptyPacking
def g49I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g49 : Forest := ⟨49, 3, fun i => (g49Y[i]?).getD (0,0), g49C, [[], [84], [64], [64, 84], [80, 84], [80]], g49L, g49I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g49P3n0 : block g49 3 0 1 = true := by decide +kernel
theorem g49B3 : block g49 3 0 1 = true := g49P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g49T : checkedTables g49 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g49 0 0 0 = true)
  · exact (rfl : block g49 1 0 0 = true)
  · exact (rfl : block g49 2 0 0 = true)
  · exact g49B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g49G : graphValid g49 (boundsBefore K42) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low49 : Lower true (varsX 49) (graphGoal 49) 4 := lower_forest (g:=g49) (i:=0) (hints:=4) (before_sound K42 V42) g49G g49T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K49 := extendKnown K42 4 [(49,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V49 : Known true K49 := extend_ok (m:=49) V42 low49 (by decide +kernel)

def g50Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((repeatRows 16 0xbbbb), (repeatRows 16 0xf0)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 16 0xdddd), (repeatRows 16 0xf00)),
    ((repeatRows 16 0xeeee), (repeatRows 16 0xf000)),
    (0x0, 0x0)]
def g50C : List ColumnInfo := []
def g50D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g50L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g50D3)
  | _ => emptyPacking
def g50I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g50 : Forest := ⟨50, 3, fun i => (g50Y[i]?).getD (0,0), g50C, [[], [84], [65], [65, 84], [81, 84], [81]], g50L, g50I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g50P3n0 : block g50 3 0 1 = true := by decide +kernel
theorem g50B3 : block g50 3 0 1 = true := g50P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g50T : checkedTables g50 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g50 0 0 0 = true)
  · exact (rfl : block g50 1 0 0 = true)
  · exact (rfl : block g50 2 0 0 = true)
  · exact g50B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g50G : graphValid g50 (boundsBefore K49) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low50 : Lower true (varsX 50) (graphGoal 50) 4 := lower_forest (g:=g50) (i:=0) (hints:=1114176) (before_sound K49 V49) g50G g50T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K50 := extendKnown K49 4 [(50,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V50 : Known true K50 := extend_ok (m:=50) V49 low50 (by decide +kernel)

def g69Y : Array (Bits × Bits) := #[((repeatRows 16 0xbbbb), (repeatRows 16 0xf0)),
    (0x0, 0x0),
    ((repeatRows 16 0xdddd), (repeatRows 16 0xf00)),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 16 0xeeee), (repeatRows 16 0xf000))]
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
theorem g69G : graphValid g69 (boundsBefore K50) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low69 : Lower true (varsX 69) (graphGoal 69) 4 := lower_forest (g:=g69) (i:=0) (hints:=2) (before_sound K50 V50) g69G g69T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K69 := extendKnown K50 4 [(69,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V69 : Known true K69 := extend_ok (m:=69) V50 low69 (by decide +kernel)

def g81Y : Array (Bits × Bits) := #[((repeatRows 16 0xbbbb), (repeatRows 16 0xf0)),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 16 0xdddd), (repeatRows 16 0xf00)),
    (0x0, 0x0),
    ((repeatRows 16 0xeeee), (repeatRows 16 0xf000))]
def g81C : List ColumnInfo := []
def g81D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g81L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g81D3)
  | _ => emptyPacking
def g81I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g81 : Forest := ⟨81, 3, fun i => (g81Y[i]?).getD (0,0), g81C, [[], [100], [64], [64, 100], [96, 100], [96]], g81L, g81I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g81P3n0 : block g81 3 0 1 = true := by decide +kernel
theorem g81B3 : block g81 3 0 1 = true := g81P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g81T : checkedTables g81 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g81 0 0 0 = true)
  · exact (rfl : block g81 1 0 0 = true)
  · exact (rfl : block g81 2 0 0 = true)
  · exact g81B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g81G : graphValid g81 (boundsBefore K69) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low81 : Lower true (varsX 81) (graphGoal 81) 4 := lower_forest (g:=g81) (i:=0) (hints:=4) (before_sound K69 V69) g81G g81T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K81 := extendKnown K69 4 [(81,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V81 : Known true K81 := extend_ok (m:=81) V69 low81 (by decide +kernel)

def g84Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 16 0xbbbb), (repeatRows 16 0xf0)),
    (0x0, 0x0),
    ((repeatRows 16 0xdddd), (repeatRows 16 0xf00)),
    (0x0, 0x0),
    ((repeatRows 16 0xeeee), (repeatRows 16 0xf000))]
def g84C : List ColumnInfo := []
def g84D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g84L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g84D3)
  | _ => emptyPacking
def g84I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g84 : Forest := ⟨84, 3, fun i => (g84Y[i]?).getD (0,0), g84C, [[], [100], [66], [66, 100], [98, 100], [98]], g84L, g84I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g84P3n0 : block g84 3 0 1 = true := by decide +kernel
theorem g84B3 : block g84 3 0 1 = true := g84P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g84T : checkedTables g84 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g84 0 0 0 = true)
  · exact (rfl : block g84 1 0 0 = true)
  · exact (rfl : block g84 2 0 0 = true)
  · exact g84B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g84G : graphValid g84 (boundsBefore K81) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low84 : Lower true (varsX 84) (graphGoal 84) 4 := lower_forest (g:=g84) (i:=0) (hints:=33686528) (before_sound K81 V81) g84G g84T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K84 := extendKnown K81 4 [(84,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V84 : Known true K84 := extend_ok (m:=84) V81 low84 (by decide +kernel)

def g97Y : Array (Bits × Bits) := #[((repeatRows 16 0xbbbb), (repeatRows 16 0xf0)),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 16 0xdddd), (repeatRows 16 0xf00)),
    ((repeatRows 16 0xeeee), (repeatRows 16 0xf000))]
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
theorem g97G : graphValid g97 (boundsBefore K84) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low97 : Lower true (varsX 97) (graphGoal 97) 4 := lower_forest (g:=g97) (i:=0) (hints:=5) (before_sound K84 V84) g97G g97T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K97 := extendKnown K84 4 [(97,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V97 : Known true K97 := extend_ok (m:=97) V84 low97 (by decide +kernel)

def g104Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 16 0xbbbb), (repeatRows 16 0xf0)),
    (0x0, 0x0),
    ((repeatRows 16 0xdddd), (repeatRows 16 0xf00)),
    ((repeatRows 16 0xeeee), (repeatRows 16 0xf000))]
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
theorem g104G : graphValid g104 (boundsBefore K97) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low104 : Lower true (varsX 104) (graphGoal 104) 4 := lower_forest (g:=g104) (i:=0) (hints:=53497856) (before_sound K97 V97) g104G g104T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K104 := extendKnown K97 4 [(104,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V104 : Known true K104 := extend_ok (m:=104) V97 low104 (by decide +kernel)

def g112Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 16 0xbbbb), (repeatRows 16 0xf0)),
    ((repeatRows 16 0xdddd), (repeatRows 16 0xf00)),
    ((repeatRows 16 0xeeee), (repeatRows 16 0xf000))]
def g112C : List ColumnInfo := []
def g112D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g112L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g112D3)
  | _ => emptyPacking
def g112I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g112 : Forest := ⟨112, 3, fun i => (g112Y[i]?).getD (0,0), g112C, [[], [101], [84], [84, 101], [100, 101], [100]], g112L, g112I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g112P3n0 : block g112 3 0 1 = true := by decide +kernel
theorem g112B3 : block g112 3 0 1 = true := g112P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g112T : checkedTables g112 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g112 0 0 0 = true)
  · exact (rfl : block g112 1 0 0 = true)
  · exact (rfl : block g112 2 0 0 = true)
  · exact g112B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g112G : graphValid g112 (boundsBefore K104) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low112 : Lower true (varsX 112) (graphGoal 112) 4 := lower_forest (g:=g112) (i:=0) (hints:=71630848) (before_sound K104 V104) g112G g112T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K112 := extendKnown K104 4 [(112,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V112 : Known true K112 := extend_ok (m:=112) V104 low112 (by decide +kernel)

def g23Y : Array (Bits × Bits) := #[((repeatRows 63 0x55eaf57abd5eaf57), (repeatRows 63 0xff803fe00)),
    ((repeatRows 63 0x66b359acd66b359a), (repeatRows 63 0x3fe00ffffc0000)),
    ((repeatRows 63 0x78fc7e3f1f8fc7e3), (repeatRows 63 0x3ffff000000000)),
    (0x0, 0x0),
    ((repeatRows 63 0x7f3f9fcfe7f3f9fc), (repeatRows 63 0x7fc0000000000000)),
    (0x0, 0x0),
    (0x0, 0x0)]
def g23C : List ColumnInfo := [(2,0,21,0,4)]
def g23D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g23L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g23D4)
  | _ => emptyPacking
def g23I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g23 : Forest := ⟨23, 4, fun i => (g23Y[i]?).getD (0,0), g23C, [[], [32]], g23L, g23I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g23P4n0 : block g23 4 0 1 = true := by decide +kernel
theorem g23B4 : block g23 4 0 1 = true := g23P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g23T : checkedTables g23 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g23 0 0 0 = true)
  · exact (rfl : block g23 1 0 0 = true)
  · exact (rfl : block g23 2 0 0 = true)
  · exact (rfl : block g23 3 0 0 = true)
  · exact g23B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g23G : graphValid g23 (boundsBefore K112) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low23 : Lower true (varsX 23) (graphGoal 23) 5 := lower_forest (g:=g23) (i:=0) (hints:=66) (before_sound K112 V112) g23G g23T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K23 := extendKnown K112 5 [(23,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V23 : Known true K23 := extend_ok (m:=23) V112 low23 (by decide +kernel)

def g27Y : Array (Bits × Bits) := #[((repeatRows 64 0xb6b6b6b6b6b6b6b6), (repeatRows 64 0xff00ff00ff00)),
    ((repeatRows 64 0xdbdbdbdbdbdbdbdb), (repeatRows 64 0xffff0000)),
    (0x0, 0x0),
    ((repeatRows 64 0xe3e3e3e3e3e3e3e3), (repeatRows 64 0xff00ffff00000000)),
    ((repeatRows 64 0xfcfcfcfcfcfcfcfc), (repeatRows 64 0xffff000000000000)),
    (0x0, 0x0),
    (0x0, 0x0)]
def g27C : List ColumnInfo := []
def g27D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g27L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g27D3)
  | _ => emptyPacking
def g27I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g27 : Forest := ⟨27, 3, fun i => (g27Y[i]?).getD (0,0), g27C, [[], [48, 65]], g27L, g27I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27P3n0 : block g27 3 0 1 = true := by decide +kernel
theorem g27B3 : block g27 3 0 1 = true := g27P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27T : checkedTables g27 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g27 0 0 0 = true)
  · exact (rfl : block g27 1 0 0 = true)
  · exact (rfl : block g27 2 0 0 = true)
  · exact g27B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27G : graphValid g27 (boundsBefore K23) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low27 : Lower true (varsX 27) (graphGoal 27) 4 := lower_forest (g:=g27) (i:=0) (hints:=4148) (before_sound K23 V23) g27G g27T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K27 := extendKnown K23 4 [(27,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V27 : Known true K27 := extend_ok (m:=27) V23 low27 (by decide +kernel)

def g30Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((repeatRows 64 0xb7b7b7b7b7b7b7b7), (repeatRows 64 0xff00ff00)),
    ((repeatRows 64 0xdadadadadadadada), (repeatRows 64 0xff00ffff0000)),
    ((repeatRows 64 0xe3e3e3e3e3e3e3e3), (repeatRows 64 0xff00ffff00000000)),
    ((repeatRows 64 0xfcfcfcfcfcfcfcfc), (repeatRows 64 0xffff000000000000)),
    (0x0, 0x0),
    (0x0, 0x0)]
def g30C : List ColumnInfo := []
def g30D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g30L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g30D3)
  | _ => emptyPacking
def g30I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g30 : Forest := ⟨30, 3, fun i => (g30Y[i]?).getD (0,0), g30C, [[], [65, 50]], g30L, g30I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g30P3n0 : block g30 3 0 1 = true := by decide +kernel
theorem g30B3 : block g30 3 0 1 = true := g30P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g30T : checkedTables g30 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g30 0 0 0 = true)
  · exact (rfl : block g30 1 0 0 = true)
  · exact (rfl : block g30 2 0 0 = true)
  · exact g30B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g30G : graphValid g30 (boundsBefore K27) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low30 : Lower true (varsX 30) (graphGoal 30) 4 := lower_forest (g:=g30) (i:=0) (hints:=70704) (before_sound K27 V27) g30G g30T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K30 := extendKnown K27 4 [(30,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V30 : Known true K30 := extend_ok (m:=30) V27 low30 (by decide +kernel)

def g39Y : Array (Bits × Bits) := #[((repeatRows 64 0xb7b7b7b7b7b7b7b7), (repeatRows 64 0xff00ff00)),
    ((repeatRows 64 0xdadadadadadadada), (repeatRows 64 0xff00ffff0000)),
    ((repeatRows 64 0xe3e3e3e3e3e3e3e3), (repeatRows 64 0xff00ffff00000000)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 64 0xfcfcfcfcfcfcfcfc), (repeatRows 64 0xffff000000000000)),
    (0x0, 0x0)]
def g39C : List ColumnInfo := []
def g39D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g39L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g39D3)
  | _ => emptyPacking
def g39I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g39 : Forest := ⟨39, 3, fun i => (g39Y[i]?).getD (0,0), g39C, [[], [80, 33]], g39L, g39I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39P3n0 : block g39 3 0 1 = true := by decide +kernel
theorem g39B3 : block g39 3 0 1 = true := g39P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39T : checkedTables g39 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g39 0 0 0 = true)
  · exact (rfl : block g39 1 0 0 = true)
  · exact (rfl : block g39 2 0 0 = true)
  · exact g39B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39G : graphValid g39 (boundsBefore K30) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low39 : Lower true (varsX 39) (graphGoal 39) 4 := lower_forest (g:=g39) (i:=0) (hints:=82) (before_sound K30 V30) g39G g39T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K39 := extendKnown K30 4 [(39,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V39 : Known true K39 := extend_ok (m:=39) V30 low39 (by decide +kernel)

def g43Y : Array (Bits × Bits) := #[((repeatRows 63 0x55aad56ab55aad56), (repeatRows 63 0x3fe00ff803fe00)),
    ((repeatRows 63 0x66f379bcde6f379b), (repeatRows 63 0xffffc0000)),
    (0x0, 0x0),
    ((repeatRows 63 0x78fc7e3f1f8fc7e3), (repeatRows 63 0x3ffff000000000)),
    (0x0, 0x0),
    ((repeatRows 63 0x7f3f9fcfe7f3f9fc), (repeatRows 63 0x7fc0000000000000)),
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

def g45Y : Array (Bits × Bits) := #[((repeatRows 64 0xafafafafafafafaf), (repeatRows 64 0xff0000ff00)),
    (0x0, 0x0),
    ((repeatRows 64 0xcbcbcbcbcbcbcbcb), (repeatRows 64 0xff00ff0000ff0000)),
    ((repeatRows 64 0xf2f2f2f2f2f2f2f2), (repeatRows 64 0xffffff000000)),
    (0x0, 0x0),
    ((repeatRows 64 0xfcfcfcfcfcfcfcfc), (repeatRows 64 0xffff000000000000)),
    (0x0, 0x0)]
def g45C : List ColumnInfo := []
def g45D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g45L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g45D3)
  | _ => emptyPacking
def g45I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g45 : Forest := ⟨45, 3, fun i => (g45Y[i]?).getD (0,0), g45C, [[], [80, 50]], g45L, g45I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45P3n0 : block g45 3 0 1 = true := by decide +kernel
theorem g45B3 : block g45 3 0 1 = true := g45P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45T : checkedTables g45 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g45 0 0 0 = true)
  · exact (rfl : block g45 1 0 0 = true)
  · exact (rfl : block g45 2 0 0 = true)
  · exact g45B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45G : graphValid g45 (boundsBefore K43) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low45 : Lower true (varsX 45) (graphGoal 45) 4 := lower_forest (g:=g45) (i:=0) (hints:=20482) (before_sound K43 V43) g45G g45T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K45 := extendKnown K43 4 [(45,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V45 : Known true K45 := extend_ok (m:=45) V43 low45 (by decide +kernel)

def g51Y : Array (Bits × Bits) := #[((repeatRows 60 0xab6adab6adab6ad), (repeatRows 60 0xffc00ffc00)),
    ((repeatRows 60 0xcdb36cdb36cdb36), (repeatRows 60 0xfffff00000)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 60 0xf1fc7f1fc7f1fc7), (repeatRows 60 0x3ff0000000000)),
    ((repeatRows 60 0xfe3f8fe3f8fe3f8), (repeatRows 60 0xffc000000000000)),
    (0x0, 0x0)]
def g51C : List ColumnInfo := [(1,0,50,0,4)]
def g51D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g51L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g51D4)
  | _ => emptyPacking
def g51I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g51 : Forest := ⟨51, 4, fun i => (g51Y[i]?).getD (0,0), g51C, [[], [84], [16], [16, 84]], g51L, g51I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g51P4n0 : block g51 4 0 1 = true := by decide +kernel
theorem g51B4 : block g51 4 0 1 = true := g51P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g51T : checkedTables g51 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g51 0 0 0 = true)
  · exact (rfl : block g51 1 0 0 = true)
  · exact (rfl : block g51 2 0 0 = true)
  · exact (rfl : block g51 3 0 0 = true)
  · exact g51B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g51G : graphValid g51 (boundsBefore K45) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low51 : Lower true (varsX 51) (graphGoal 51) 5 := lower_forest (g:=g51) (i:=0) (hints:=68) (before_sound K45 V45) g51G g51T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K51 := extendKnown K45 5 [(51,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V51 : Known true K51 := extend_ok (m:=51) V45 low51 (by decide +kernel)

def g53Y : Array (Bits × Bits) := #[((repeatRows 60 0xaeebbaeebbaeebb), (repeatRows 60 0xffc00)),
    (0x0, 0x0),
    ((repeatRows 60 0xcb72dcb72dcb72d), (repeatRows 60 0xffc00003ff00000)),
    (0x0, 0x0),
    ((repeatRows 60 0xf3bcef3bcef3bce), (repeatRows 60 0xffc0000000)),
    ((repeatRows 60 0xfc3f0fc3f0fc3f0), (repeatRows 60 0xfffff0000000000)),
    (0x0, 0x0)]
def g53C : List ColumnInfo := [(4,0,49,0,4)]
def g53D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g53L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g53D4)
  | _ => emptyPacking
def g53I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g53 : Forest := ⟨53, 4, fun i => (g53Y[i]?).getD (0,0), g53C, [[], [82], [64], [64, 82]], g53L, g53I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53P4n0 : block g53 4 0 1 = true := by decide +kernel
theorem g53B4 : block g53 4 0 1 = true := g53P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53T : checkedTables g53 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g53 0 0 0 = true)
  · exact (rfl : block g53 1 0 0 = true)
  · exact (rfl : block g53 2 0 0 = true)
  · exact (rfl : block g53 3 0 0 = true)
  · exact g53B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53G : graphValid g53 (boundsBefore K51) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low53 : Lower true (varsX 53) (graphGoal 53) 5 := lower_forest (g:=g53) (i:=0) (hints:=2) (before_sound K51 V51) g53G g53T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K53 := extendKnown K51 5 [(53,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V53 : Known true K53 := extend_ok (m:=53) V51 low53 (by decide +kernel)

def g54Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((repeatRows 63 0x576bb5daed76bb5d), (repeatRows 63 0xff803fe00)),
    ((repeatRows 63 0x65b2d96cb65b2d96), (repeatRows 63 0x7fc0000ffffc0000)),
    (0x0, 0x0),
    ((repeatRows 63 0x79fcfe7f3f9fcfe7), (repeatRows 63 0x1ff000000000)),
    ((repeatRows 63 0x7e3f1f8fc7e3f1f8), (repeatRows 63 0x7fffe00000000000)),
    (0x0, 0x0)]
def g54C : List ColumnInfo := [(4,0,50,0,4)]
def g54D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g54L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g54D4)
  | _ => emptyPacking
def g54I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g54 : Forest := ⟨54, 4, fun i => (g54Y[i]?).getD (0,0), g54C, [[], [81]], g54L, g54I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g54P4n0 : block g54 4 0 1 = true := by decide +kernel
theorem g54B4 : block g54 4 0 1 = true := g54P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g54T : checkedTables g54 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g54 0 0 0 = true)
  · exact (rfl : block g54 1 0 0 = true)
  · exact (rfl : block g54 2 0 0 = true)
  · exact (rfl : block g54 3 0 0 = true)
  · exact g54B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g54G : graphValid g54 (boundsBefore K53) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low54 : Lower true (varsX 54) (graphGoal 54) 5 := lower_forest (g:=g54) (i:=0) (hints:=1115200) (before_sound K53 V53) g54G g54T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K54 := extendKnown K53 5 [(54,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V54 : Known true K54 := extend_ok (m:=54) V53 low54 (by decide +kernel)

def g57Y : Array (Bits × Bits) := #[((repeatRows 63 0x55eaf57abd5eaf57), (repeatRows 63 0xff803fe00)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 63 0x66b359acd66b359a), (repeatRows 63 0x3fe00ffffc0000)),
    ((repeatRows 63 0x78fc7e3f1f8fc7e3), (repeatRows 63 0x3ffff000000000)),
    ((repeatRows 63 0x7f3f9fcfe7f3f9fc), (repeatRows 63 0x7fc0000000000000)),
    (0x0, 0x0)]
def g57C : List ColumnInfo := [(8,0,49,0,4)]
def g57D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g57L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g57D4)
  | _ => emptyPacking
def g57I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g57 : Forest := ⟨57, 4, fun i => (g57Y[i]?).getD (0,0), g57C, [[], [64]], g57L, g57I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g57P4n0 : block g57 4 0 1 = true := by decide +kernel
theorem g57B4 : block g57 4 0 1 = true := g57P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g57T : checkedTables g57 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g57 0 0 0 = true)
  · exact (rfl : block g57 1 0 0 = true)
  · exact (rfl : block g57 2 0 0 = true)
  · exact (rfl : block g57 3 0 0 = true)
  · exact g57B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g57G : graphValid g57 (boundsBefore K54) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low57 : Lower true (varsX 57) (graphGoal 57) 5 := lower_forest (g:=g57) (i:=0) (hints:=20484) (before_sound K54 V54) g57G g57T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K57 := extendKnown K54 5 [(57,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V57 : Known true K57 := extend_ok (m:=57) V54 low57 (by decide +kernel)

def g58Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((repeatRows 60 0xabeafabeafabeaf), (repeatRows 60 0xffc00)),
    (0x0, 0x0),
    ((repeatRows 60 0xcd735cd735cd735), (repeatRows 60 0x3ff003ff00000)),
    ((repeatRows 60 0xf1bc6f1bc6f1bc6), (repeatRows 60 0x3ffffc0000000)),
    ((repeatRows 60 0xfe3f8fe3f8fe3f8), (repeatRows 60 0xffc000000000000)),
    (0x0, 0x0)]
def g58C : List ColumnInfo := [(8,0,50,0,4)]
def g58D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g58L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g58D4)
  | _ => emptyPacking
def g58I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g58 : Forest := ⟨58, 4, fun i => (g58Y[i]?).getD (0,0), g58C, [[], [67], [81], [81, 67]], g58L, g58I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g58P4n0 : block g58 4 0 1 = true := by decide +kernel
theorem g58B4 : block g58 4 0 1 = true := g58P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g58T : checkedTables g58 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g58 0 0 0 = true)
  · exact (rfl : block g58 1 0 0 = true)
  · exact (rfl : block g58 2 0 0 = true)
  · exact (rfl : block g58 3 0 0 = true)
  · exact g58B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g58G : graphValid g58 (boundsBefore K57) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low58 : Lower true (varsX 58) (graphGoal 58) 5 := lower_forest (g:=g58) (i:=0) (hints:=1118256) (before_sound K57 V57) g58G g58T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K58 := extendKnown K57 5 [(58,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V58 : Known true K58 := extend_ok (m:=58) V57 low58 (by decide +kernel)

def g60Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 64 0xabababababababab), (repeatRows 64 0xff000000ff00ff00)),
    ((repeatRows 64 0xcececececececece), (repeatRows 64 0xff00ffff0000)),
    ((repeatRows 64 0xf3f3f3f3f3f3f3f3), (repeatRows 64 0xffff00000000)),
    ((repeatRows 64 0xfcfcfcfcfcfcfcfc), (repeatRows 64 0xffff000000000000)),
    (0x0, 0x0)]
def g60C : List ColumnInfo := []
def g60D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g60L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g60D3)
  | _ => emptyPacking
def g60I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g60 : Forest := ⟨60, 3, fun i => (g60Y[i]?).getD (0,0), g60C, [[], [50, 84]], g60L, g60I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g60P3n0 : block g60 3 0 1 = true := by decide +kernel
theorem g60B3 : block g60 3 0 1 = true := g60P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g60T : checkedTables g60 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g60 0 0 0 = true)
  · exact (rfl : block g60 1 0 0 = true)
  · exact (rfl : block g60 2 0 0 = true)
  · exact g60B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g60G : graphValid g60 (boundsBefore K58) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low60 : Lower true (varsX 60) (graphGoal 60) 4 := lower_forest (g:=g60) (i:=0) (hints:=3298304) (before_sound K58 V58) g60G g60T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K60 := extendKnown K58 4 [(60,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V60 : Known true K60 := extend_ok (m:=60) V58 low60 (by decide +kernel)

def g75Y : Array (Bits × Bits) := #[((repeatRows 64 0xaeaeaeaeaeaeaeae), (repeatRows 64 0xff00ff00ff00)),
    ((repeatRows 64 0xcbcbcbcbcbcbcbcb), (repeatRows 64 0xff000000ffff0000)),
    (0x0, 0x0),
    ((repeatRows 64 0xf3f3f3f3f3f3f3f3), (repeatRows 64 0xffff00000000)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 64 0xfcfcfcfcfcfcfcfc), (repeatRows 64 0xffff000000000000))]
def g75C : List ColumnInfo := []
def g75D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g75L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g75D3)
  | _ => emptyPacking
def g75I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g75 : Forest := ⟨75, 3, fun i => (g75Y[i]?).getD (0,0), g75C, [[], [16, 99]], g75L, g75I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g75P3n0 : block g75 3 0 1 = true := by decide +kernel
theorem g75B3 : block g75 3 0 1 = true := g75P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g75T : checkedTables g75 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g75 0 0 0 = true)
  · exact (rfl : block g75 1 0 0 = true)
  · exact (rfl : block g75 2 0 0 = true)
  · exact g75B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g75G : graphValid g75 (boundsBefore K60) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low75 : Lower true (varsX 75) (graphGoal 75) 4 := lower_forest (g:=g75) (i:=0) (hints:=4150) (before_sound K60 V60) g75G g75T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K75 := extendKnown K60 4 [(75,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V75 : Known true K75 := extend_ok (m:=75) V60 low75 (by decide +kernel)

def g77Y : Array (Bits × Bits) := #[((repeatRows 63 0x55eaf57abd5eaf57), (repeatRows 63 0x1ff00003fe00)),
    (0x0, 0x0),
    ((repeatRows 63 0x66f379bcde6f379b), (repeatRows 63 0x3fe00007fc0000)),
    ((repeatRows 63 0x78bc5e2f178bc5e2), (repeatRows 63 0x3ffffff8000000)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 63 0x7f3f9fcfe7f3f9fc), (repeatRows 63 0x7fc0000000000000))]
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
    ((repeatRows 64 0xabababababababab), (repeatRows 64 0xff000000ff00ff00)),
    ((repeatRows 64 0xcececececececece), (repeatRows 64 0xff00ffff0000)),
    ((repeatRows 64 0xf3f3f3f3f3f3f3f3), (repeatRows 64 0xffff00000000)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 64 0xfcfcfcfcfcfcfcfc), (repeatRows 64 0xffff000000000000))]
def g78C : List ColumnInfo := []
def g78D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g78L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g78D3)
  | _ => emptyPacking
def g78I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g78 : Forest := ⟨78, 3, fun i => (g78Y[i]?).getD (0,0), g78C, [[], [33, 99]], g78L, g78I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g78P3n0 : block g78 3 0 1 = true := by decide +kernel
theorem g78B3 : block g78 3 0 1 = true := g78P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g78T : checkedTables g78 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g78 0 0 0 = true)
  · exact (rfl : block g78 1 0 0 = true)
  · exact (rfl : block g78 2 0 0 = true)
  · exact g78B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g78G : graphValid g78 (boundsBefore K77) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low78 : Lower true (varsX 78) (graphGoal 78) 4 := lower_forest (g:=g78) (i:=0) (hints:=33560112) (before_sound K77 V77) g78G g78T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K78 := extendKnown K77 4 [(78,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V78 : Known true K78 := extend_ok (m:=78) V77 low78 (by decide +kernel)

def g83Y : Array (Bits × Bits) := #[((repeatRows 63 0x576bb5daed76bb5d), (repeatRows 63 0xff803fe00)),
    ((repeatRows 63 0x65b2d96cb65b2d96), (repeatRows 63 0x7fc0000ffffc0000)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 63 0x79fcfe7f3f9fcfe7), (repeatRows 63 0x1ff000000000)),
    (0x0, 0x0),
    ((repeatRows 63 0x7e3f1f8fc7e3f1f8), (repeatRows 63 0x7fffe00000000000))]
def g83C : List ColumnInfo := [(2,0,81,0,4)]
def g83D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g83L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g83D4)
  | _ => emptyPacking
def g83I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g83 : Forest := ⟨83, 4, fun i => (g83Y[i]?).getD (0,0), g83C, [[], [96]], g83L, g83I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g83P4n0 : block g83 4 0 1 = true := by decide +kernel
theorem g83B4 : block g83 4 0 1 = true := g83P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g83T : checkedTables g83 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g83 0 0 0 = true)
  · exact (rfl : block g83 1 0 0 = true)
  · exact (rfl : block g83 2 0 0 = true)
  · exact (rfl : block g83 3 0 0 = true)
  · exact g83B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g83G : graphValid g83 (boundsBefore K78) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low83 : Lower true (varsX 83) (graphGoal 83) 5 := lower_forest (g:=g83) (i:=0) (hints:=68) (before_sound K78 V78) g83G g83T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K83 := extendKnown K78 5 [(83,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V83 : Known true K83 := extend_ok (m:=83) V78 low83 (by decide +kernel)

def g85Y : Array (Bits × Bits) := #[((repeatRows 55 0x55bab756eadd5b), (repeatRows 55 0x3ff800)),
    (0x0, 0x0),
    ((repeatRows 55 0x66dcdb9b736e6d), (repeatRows 55 0x1ffc00000)),
    (0x0, 0x0),
    ((repeatRows 55 0x78ef1de3bc778e), (repeatRows 55 0xffe00000000)),
    (0x0, 0x0),
    ((repeatRows 55 0x7f0fe1fc3f87f0), (repeatRows 55 0x7ff00000000000))]
def g85C : List ColumnInfo := [(1,0,84,0,4), (4,0,81,0,4), (16,0,69,0,4), (64,0,21,0,4)]
def g85D3 (j : Nat) : Nat := if j = 0 then (39662448890354 * 1000000000000000 + 765805536938241) else 0
def g85D4 (j : Nat) : Nat := if j = 0 then ((31336 * 1000000000000000 + 984033248299526) * 1000000000000000 + 492588897208577) else 0
def g85D5 (j : Nat) : Nat := if j = 0 then 0x1a2047d01 else 0
def g85D6 (j : Nat) : Nat := if j = 0 then 0x7208f else 0
def g85L : Nat → Packing
  | 3 => (2, 3, 2, 0, 0, 5, 0, g85D3)
  | 4 => (3, 2, 2, 0, 0, 5, 0, g85D4)
  | 5 => (1, 1, 2, 0, 0, 1, 0, g85D5)
  | 6 => (1, 0, 2, 0, 0, 1, 0, g85D6)
  | _ => emptyPacking
def g85I : Nat → Nat → Option (Nat × Nat)
  | 4, tag => lookupShort 1 4 1 3 1 0 (fun j => if j=0 then 0xc08 else 0) tag
  | 5, tag => lookupShort 4 12 1 7 2 3 (fun j => if j=0 then (166953955420 * 1000000000000000 + 463689244869640) else 0) tag
  | 6, tag => lookupShort 3 9 1 8 1 5 (fun j => if j=0 then 0x6003106c00002d02000 else 0) tag
  | _, _ => none
def g85 : Forest := ⟨85, 6, fun i => (g85Y[i]?).getD (0,0), g85C, [[], [100], [66], [66, 100], [98, 100], [98], [32], [32, 100], [32, 66], [32, 66, 100], [32, 98, 100], [32, 98], [64, 66], [64, 66, 100], [64], [64, 100], [64, 98], [64, 98, 100], [96, 98, 100], [96, 98], [96, 100], [96], [96, 66, 100], [96, 66]], g85L, g85I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P3n0 : block g85 3 0 2 = true := by decide +kernel
theorem g85B3 : block g85 3 0 2 = true := g85P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P4n0 : block g85 4 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P4n2 : block g85 4 2 1 = true := by decide +kernel
theorem g85B4 : block g85 4 0 3 = true := (@block_merge g85 4 0 2 1 g85P4n0 g85P4n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P5n0 : block g85 5 0 1 = true := by decide +kernel
theorem g85B5 : block g85 5 0 1 = true := g85P5n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P6n0 : block g85 6 0 1 = true := by decide +kernel
theorem g85B6 : block g85 6 0 1 = true := g85P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85T : checkedTables g85 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g85 0 0 0 = true)
  · exact (rfl : block g85 1 0 0 = true)
  · exact (rfl : block g85 2 0 0 = true)
  · exact g85B3
  · exact g85B4
  · exact g85B5
  · exact g85B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85G : graphValid g85 (boundsBefore K83) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low85 : Lower true (varsX 85) (graphGoal 85) 7 := lower_forest (g:=g85) (i:=0) (hints:=2) (before_sound K83 V83) g85G g85T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K85 := extendKnown K83 7 [(85,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V85 : Known true K85 := extend_ok (m:=85) V83 low85 (by decide +kernel)

def g86Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((repeatRows 63 0x556ab55aad56ab55), (repeatRows 63 0x7fc0000ff803fe00)),
    ((repeatRows 63 0x67b3d9ecf67b3d9e), (repeatRows 63 0xffffc0000)),
    (0x0, 0x0),
    ((repeatRows 63 0x79fcfe7f3f9fcfe7), (repeatRows 63 0x1ff000000000)),
    (0x0, 0x0),
    ((repeatRows 63 0x7e3f1f8fc7e3f1f8), (repeatRows 63 0x7fffe00000000000))]
def g86C : List ColumnInfo := [(2,0,84,0,4)]
def g86D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g86L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g86D4)
  | _ => emptyPacking
def g86I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g86 : Forest := ⟨86, 4, fun i => (g86Y[i]?).getD (0,0), g86C, [[], [98]], g86L, g86I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g86P4n0 : block g86 4 0 1 = true := by decide +kernel
theorem g86B4 : block g86 4 0 1 = true := g86P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g86T : checkedTables g86 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g86 0 0 0 = true)
  · exact (rfl : block g86 1 0 0 = true)
  · exact (rfl : block g86 2 0 0 = true)
  · exact (rfl : block g86 3 0 0 = true)
  · exact g86B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g86G : graphValid g86 (boundsBefore K85) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low86 : Lower true (varsX 86) (graphGoal 86) 5 := lower_forest (g:=g86) (i:=0) (hints:=33621056) (before_sound K85 V85) g86G g86T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K86 := extendKnown K85 5 [(86,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V86 : Known true K86 := extend_ok (m:=86) V85 low86 (by decide +kernel)

def g89Y : Array (Bits × Bits) := #[((repeatRows 63 0x55eaf57abd5eaf57), (repeatRows 63 0xff803fe00)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 63 0x66b359acd66b359a), (repeatRows 63 0x3fe00ffffc0000)),
    ((repeatRows 63 0x78fc7e3f1f8fc7e3), (repeatRows 63 0x3ffff000000000)),
    (0x0, 0x0),
    ((repeatRows 63 0x7f3f9fcfe7f3f9fc), (repeatRows 63 0x7fc0000000000000))]
def g89C : List ColumnInfo := [(8,0,81,0,4)]
def g89D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g89L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g89D4)
  | _ => emptyPacking
def g89I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g89 : Forest := ⟨89, 4, fun i => (g89Y[i]?).getD (0,0), g89C, [[], [64]], g89L, g89I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g89P4n0 : block g89 4 0 1 = true := by decide +kernel
theorem g89B4 : block g89 4 0 1 = true := g89P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g89T : checkedTables g89 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g89 0 0 0 = true)
  · exact (rfl : block g89 1 0 0 = true)
  · exact (rfl : block g89 2 0 0 = true)
  · exact (rfl : block g89 3 0 0 = true)
  · exact g89B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g89G : graphValid g89 (boundsBefore K86) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low89 : Lower true (varsX 89) (graphGoal 89) 5 := lower_forest (g:=g89) (i:=0) (hints:=24580) (before_sound K86 V86) g89G g89T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K89 := extendKnown K86 5 [(89,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V89 : Known true K89 := extend_ok (m:=89) V86 low89 (by decide +kernel)

def g92Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 63 0x55eaf57abd5eaf57), (repeatRows 63 0xff803fe00)),
    ((repeatRows 63 0x66b359acd66b359a), (repeatRows 63 0x3fe00ffffc0000)),
    ((repeatRows 63 0x78fc7e3f1f8fc7e3), (repeatRows 63 0x3ffff000000000)),
    (0x0, 0x0),
    ((repeatRows 63 0x7f3f9fcfe7f3f9fc), (repeatRows 63 0x7fc0000000000000))]
def g92C : List ColumnInfo := [(8,0,84,0,4)]
def g92D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g92L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g92D4)
  | _ => emptyPacking
def g92I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g92 : Forest := ⟨92, 4, fun i => (g92Y[i]?).getD (0,0), g92C, [[], [66]], g92L, g92I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g92P4n0 : block g92 4 0 1 = true := by decide +kernel
theorem g92B4 : block g92 4 0 1 = true := g92P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g92T : checkedTables g92 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g92 0 0 0 = true)
  · exact (rfl : block g92 1 0 0 = true)
  · exact (rfl : block g92 2 0 0 = true)
  · exact (rfl : block g92 3 0 0 = true)
  · exact g92B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g92G : graphValid g92 (boundsBefore K89) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low92 : Lower true (varsX 92) (graphGoal 92) 5 := lower_forest (g:=g92) (i:=0) (hints:=33711104) (before_sound K89 V89) g92G g92T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K92 := extendKnown K89 5 [(92,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V92 : Known true K92 := extend_ok (m:=92) V89 low92 (by decide +kernel)

def g99Y : Array (Bits × Bits) := #[((repeatRows 63 0x576bb5daed76bb5d), (repeatRows 63 0xff803fe00)),
    ((repeatRows 63 0x65b2d96cb65b2d96), (repeatRows 63 0x7fc0000ffffc0000)),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 63 0x79fcfe7f3f9fcfe7), (repeatRows 63 0x1ff000000000)),
    ((repeatRows 63 0x7e3f1f8fc7e3f1f8), (repeatRows 63 0x7fffe00000000000))]
def g99C : List ColumnInfo := [(2,0,97,0,4)]
def g99D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g99L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g99D4)
  | _ => emptyPacking
def g99I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g99 : Forest := ⟨99, 4, fun i => (g99Y[i]?).getD (0,0), g99C, [[], [96]], g99L, g99I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g99P4n0 : block g99 4 0 1 = true := by decide +kernel
theorem g99B4 : block g99 4 0 1 = true := g99P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g99T : checkedTables g99 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g99 0 0 0 = true)
  · exact (rfl : block g99 1 0 0 = true)
  · exact (rfl : block g99 2 0 0 = true)
  · exact (rfl : block g99 3 0 0 = true)
  · exact g99B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g99G : graphValid g99 (boundsBefore K92) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low99 : Lower true (varsX 99) (graphGoal 99) 5 := lower_forest (g:=g99) (i:=0) (hints:=85) (before_sound K92 V92) g99G g99T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K99 := extendKnown K92 5 [(99,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V99 : Known true K99 := extend_ok (m:=99) V92 low99 (by decide +kernel)

def g101Y : Array (Bits × Bits) := #[((repeatRows 60 0xabeafabeafabeaf), (repeatRows 60 0xffc00)),
    (0x0, 0x0),
    ((repeatRows 60 0xcd735cd735cd735), (repeatRows 60 0x3ff003ff00000)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 60 0xf1bc6f1bc6f1bc6), (repeatRows 60 0x3ffffc0000000)),
    ((repeatRows 60 0xfe3f8fe3f8fe3f8), (repeatRows 60 0xffc000000000000))]
def g101C : List ColumnInfo := [(4,0,97,0,4)]
def g101D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g101L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g101D4)
  | _ => emptyPacking
def g101I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g101 : Forest := ⟨101, 4, fun i => (g101Y[i]?).getD (0,0), g101C, [[], [82], [96], [96, 82]], g101L, g101I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g101P4n0 : block g101 4 0 1 = true := by decide +kernel
theorem g101B4 : block g101 4 0 1 = true := g101P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g101T : checkedTables g101 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g101 0 0 0 = true)
  · exact (rfl : block g101 1 0 0 = true)
  · exact (rfl : block g101 2 0 0 = true)
  · exact (rfl : block g101 3 0 0 = true)
  · exact g101B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g101G : graphValid g101 (boundsBefore K99) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low101 : Lower true (varsX 101) (graphGoal 101) 5 := lower_forest (g:=g101) (i:=0) (hints:=2) (before_sound K99 V99) g101G g101T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K101 := extendKnown K99 5 [(101,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V101 : Known true K101 := extend_ok (m:=101) V99 low101 (by decide +kernel)

def g102Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((repeatRows 64 0xabababababababab), (repeatRows 64 0xff000000ff00ff00)),
    ((repeatRows 64 0xcececececececece), (repeatRows 64 0xff00ffff0000)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 64 0xf3f3f3f3f3f3f3f3), (repeatRows 64 0xffff00000000)),
    ((repeatRows 64 0xfcfcfcfcfcfcfcfc), (repeatRows 64 0xffff000000000000))]
def g102C : List ColumnInfo := []
def g102D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g102L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g102D3)
  | _ => emptyPacking
def g102I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g102 : Forest := ⟨102, 3, fun i => (g102Y[i]?).getD (0,0), g102C, [[], [33, 101]], g102L, g102I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g102P3n0 : block g102 3 0 1 = true := by decide +kernel
theorem g102B3 : block g102 3 0 1 = true := g102P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g102T : checkedTables g102 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g102 0 0 0 = true)
  · exact (rfl : block g102 1 0 0 = true)
  · exact (rfl : block g102 2 0 0 = true)
  · exact g102B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g102G : graphValid g102 (boundsBefore K101) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low102 : Lower true (varsX 102) (graphGoal 102) 4 := lower_forest (g:=g102) (i:=0) (hints:=34604624) (before_sound K101 V101) g102G g102T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K102 := extendKnown K101 4 [(102,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V102 : Known true K102 := extend_ok (m:=102) V101 low102 (by decide +kernel)

def g105Y : Array (Bits × Bits) := #[((repeatRows 60 0xab6adab6adab6ad), (repeatRows 60 0xffc00ffc00)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 60 0xcdb36cdb36cdb36), (repeatRows 60 0xfffff00000)),
    (0x0, 0x0),
    ((repeatRows 60 0xf1fc7f1fc7f1fc7), (repeatRows 60 0x3ff0000000000)),
    ((repeatRows 60 0xfe3f8fe3f8fe3f8), (repeatRows 60 0xffc000000000000))]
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
theorem g105G : graphValid g105 (boundsBefore K102) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low105 : Lower true (varsX 105) (graphGoal 105) 5 := lower_forest (g:=g105) (i:=0) (hints:=20485) (before_sound K102 V102) g105G g105T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K105 := extendKnown K102 5 [(105,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V105 : Known true K105 := extend_ok (m:=105) V102 low105 (by decide +kernel)

def g106Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((repeatRows 60 0xaaeabaaeabaaeab), (repeatRows 60 0xffc0000000ffc00)),
    (0x0, 0x0),
    ((repeatRows 60 0xcf73dcf73dcf73d), (repeatRows 60 0x3ff00000)),
    (0x0, 0x0),
    ((repeatRows 60 0xf3bcef3bcef3bce), (repeatRows 60 0xffc0000000)),
    ((repeatRows 60 0xfc3f0fc3f0fc3f0), (repeatRows 60 0xfffff0000000000))]
def g106C : List ColumnInfo := [(2,0,104,0,4)]
def g106D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g106L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g106D4)
  | _ => emptyPacking
def g106I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g106 : Forest := ⟨106, 4, fun i => (g106Y[i]?).getD (0,0), g106C, [[], [83], [97], [97, 83]], g106L, g106I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g106P4n0 : block g106 4 0 1 = true := by decide +kernel
theorem g106B4 : block g106 4 0 1 = true := g106P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g106T : checkedTables g106 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g106 0 0 0 = true)
  · exact (rfl : block g106 1 0 0 = true)
  · exact (rfl : block g106 2 0 0 = true)
  · exact (rfl : block g106 3 0 0 = true)
  · exact g106B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g106G : graphValid g106 (boundsBefore K105) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low106 : Lower true (varsX 106) (graphGoal 106) 5 := lower_forest (g:=g106) (i:=0) (hints:=51384368) (before_sound K105 V105) g106G g106T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K106 := extendKnown K105 5 [(106,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V106 : Known true K106 := extend_ok (m:=106) V105 low106 (by decide +kernel)

def g108Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 63 0x55aad56ab55aad56), (repeatRows 63 0x3fe00ff803fe00)),
    ((repeatRows 63 0x66f379bcde6f379b), (repeatRows 63 0xffffc0000)),
    (0x0, 0x0),
    ((repeatRows 63 0x78fc7e3f1f8fc7e3), (repeatRows 63 0x3ffff000000000)),
    ((repeatRows 63 0x7f3f9fcfe7f3f9fc), (repeatRows 63 0x7fc0000000000000))]
def g108C : List ColumnInfo := [(4,0,104,0,4)]
def g108D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g108L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g108D4)
  | _ => emptyPacking
def g108I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g108 : Forest := ⟨108, 4, fun i => (g108Y[i]?).getD (0,0), g108C, [[], [83]], g108L, g108I⟩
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
theorem low108 : Lower true (varsX 108) (graphGoal 108) 5 := lower_forest (g:=g108) (i:=0) (hints:=36722176) (before_sound K106 V106) g108G g108T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K108 := extendKnown K106 5 [(108,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V108 : Known true K108 := extend_ok (m:=108) V106 low108 (by decide +kernel)

def g113Y : Array (Bits × Bits) := #[((repeatRows 55 0x55bab756eadd5b), (repeatRows 55 0x3ff800)),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 55 0x66dcdb9b736e6d), (repeatRows 55 0x1ffc00000)),
    ((repeatRows 55 0x78ef1de3bc778e), (repeatRows 55 0xffe00000000)),
    ((repeatRows 55 0x7f0fe1fc3f87f0), (repeatRows 55 0x7ff00000000000))]
def g113C : List ColumnInfo := [(1,0,112,0,4), (16,0,97,0,4), (32,0,81,0,4), (64,0,49,0,4)]
def g113D3 (j : Nat) : Nat := if j = 0 then (39662448890354 * 1000000000000000 + 765805536938241) else 0
def g113D4 (j : Nat) : Nat := if j = 0 then ((31336 * 1000000000000000 + 984033248299526) * 1000000000000000 + 492588897208577) else 0
def g113D5 (j : Nat) : Nat := if j = 0 then 0x1a2047d01 else 0
def g113D6 (j : Nat) : Nat := if j = 0 then 0x7208f else 0
def g113L : Nat → Packing
  | 3 => (2, 3, 2, 0, 0, 5, 0, g113D3)
  | 4 => (3, 2, 2, 0, 0, 5, 0, g113D4)
  | 5 => (1, 1, 2, 0, 0, 1, 0, g113D5)
  | 6 => (1, 0, 2, 0, 0, 1, 0, g113D6)
  | _ => emptyPacking
def g113I : Nat → Nat → Option (Nat × Nat)
  | 4, tag => lookupShort 1 5 1 3 1 0 (fun j => if j=0 then 0xe000 else 0) tag
  | 5, tag => lookupShort 4 16 2 7 2 3 (fun j => if j=0 then ((1053449 * 1000000000000000 + 340054664343134) * 1000000000000000 + 601461680177288) else 0) tag
  | 6, tag => lookupShort 3 9 1 8 1 5 (fun j => if j=0 then 0x636d0000506c60420 else 0) tag
  | _, _ => none
def g113 : Forest := ⟨113, 6, fun i => (g113Y[i]?).getD (0,0), g113C, [[], [101], [84], [84, 101], [100, 101], [100], [64], [64, 101], [64, 84], [64, 84, 101], [64, 100, 101], [64, 100], [80, 84], [80, 84, 101], [80], [80, 101], [80, 100], [80, 100, 101], [96, 100, 101], [96, 100], [96, 101], [96], [96, 84, 101], [96, 84]], g113L, g113I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g113P3n0 : block g113 3 0 2 = true := by decide +kernel
theorem g113B3 : block g113 3 0 2 = true := g113P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g113P4n0 : block g113 4 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g113P4n2 : block g113 4 2 1 = true := by decide +kernel
theorem g113B4 : block g113 4 0 3 = true := (@block_merge g113 4 0 2 1 g113P4n0 g113P4n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g113P5n0 : block g113 5 0 1 = true := by decide +kernel
theorem g113B5 : block g113 5 0 1 = true := g113P5n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g113P6n0 : block g113 6 0 1 = true := by decide +kernel
theorem g113B6 : block g113 6 0 1 = true := g113P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g113T : checkedTables g113 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g113 0 0 0 = true)
  · exact (rfl : block g113 1 0 0 = true)
  · exact (rfl : block g113 2 0 0 = true)
  · exact g113B3
  · exact g113B4
  · exact g113B5
  · exact g113B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g113G : graphValid g113 (boundsBefore K108) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low113 : Lower true (varsX 113) (graphGoal 113) 7 := lower_forest (g:=g113) (i:=0) (hints:=4) (before_sound K108 V108) g113G g113T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K113 := extendKnown K108 7 [(113,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V113 : Known true K113 := extend_ok (m:=113) V108 low113 (by decide +kernel)

def g114Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((repeatRows 60 0xaaeabaaeabaaeab), (repeatRows 60 0xffc0000000ffc00)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 60 0xcf73dcf73dcf73d), (repeatRows 60 0x3ff00000)),
    ((repeatRows 60 0xf3bcef3bcef3bce), (repeatRows 60 0xffc0000000)),
    ((repeatRows 60 0xfc3f0fc3f0fc3f0), (repeatRows 60 0xfffff0000000000))]
def g114C : List ColumnInfo := [(2,0,112,0,4)]
def g114D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g114L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g114D4)
  | _ => emptyPacking
def g114I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g114 : Forest := ⟨114, 4, fun i => (g114Y[i]?).getD (0,0), g114C, [[], [84], [97], [97, 84]], g114L, g114I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g114P4n0 : block g114 4 0 1 = true := by decide +kernel
theorem g114B4 : block g114 4 0 1 = true := g114P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g114T : checkedTables g114 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g114 0 0 0 = true)
  · exact (rfl : block g114 1 0 0 = true)
  · exact (rfl : block g114 2 0 0 = true)
  · exact (rfl : block g114 3 0 0 = true)
  · exact g114B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g114G : graphValid g114 (boundsBefore K113) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low114 : Lower true (varsX 114) (graphGoal 114) 5 := lower_forest (g:=g114) (i:=0) (hints:=68223040) (before_sound K113 V113) g114G g114T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K114 := extendKnown K113 5 [(114,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V114 : Known true K114 := extend_ok (m:=114) V113 low114 (by decide +kernel)

def g116Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 60 0xab6adab6adab6ad), (repeatRows 60 0x3ff00000ffc00)),
    (0x0, 0x0),
    ((repeatRows 60 0xcdf37cdf37cdf37), (repeatRows 60 0x3ff00000)),
    ((repeatRows 60 0xf1bc6f1bc6f1bc6), (repeatRows 60 0x3ffffc0000000)),
    ((repeatRows 60 0xfe3f8fe3f8fe3f8), (repeatRows 60 0xffc000000000000))]
def g116C : List ColumnInfo := [(4,0,112,0,4)]
def g116D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g116L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g116D4)
  | _ => emptyPacking
def g116I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g116 : Forest := ⟨116, 4, fun i => (g116Y[i]?).getD (0,0), g116C, [[], [100], [82], [82, 100]], g116L, g116I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g116P4n0 : block g116 4 0 1 = true := by decide +kernel
theorem g116B4 : block g116 4 0 1 = true := g116P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g116T : checkedTables g116 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g116 0 0 0 = true)
  · exact (rfl : block g116 1 0 0 = true)
  · exact (rfl : block g116 2 0 0 = true)
  · exact (rfl : block g116 3 0 0 = true)
  · exact g116B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g116G : graphValid g116 (boundsBefore K114) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low116 : Lower true (varsX 116) (graphGoal 116) 5 := lower_forest (g:=g116) (i:=0) (hints:=37880832) (before_sound K114 V114) g116G g116T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K116 := extendKnown K114 5 [(116,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V116 : Known true K116 := extend_ok (m:=116) V114 low116 (by decide +kernel)

def g120Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 60 0xab6adab6adab6ad), (repeatRows 60 0xffc00ffc00)),
    ((repeatRows 60 0xcdb36cdb36cdb36), (repeatRows 60 0xfffff00000)),
    ((repeatRows 60 0xf1fc7f1fc7f1fc7), (repeatRows 60 0x3ff0000000000)),
    ((repeatRows 60 0xfe3f8fe3f8fe3f8), (repeatRows 60 0xffc000000000000))]
def g120C : List ColumnInfo := [(8,0,112,0,4)]
def g120D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g120L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g120D4)
  | _ => emptyPacking
def g120I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g120 : Forest := ⟨120, 4, fun i => (g120Y[i]?).getD (0,0), g120C, [[], [101], [67], [67, 101]], g120L, g120I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g120P4n0 : block g120 4 0 1 = true := by decide +kernel
theorem g120B4 : block g120 4 0 1 = true := g120P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g120T : checkedTables g120 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g120 0 0 0 = true)
  · exact (rfl : block g120 1 0 0 = true)
  · exact (rfl : block g120 2 0 0 = true)
  · exact (rfl : block g120 3 0 0 = true)
  · exact g120B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g120G : graphValid g120 (boundsBefore K116) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low120 : Lower true (varsX 120) (graphGoal 120) 5 := lower_forest (g:=g120) (i:=0) (hints:=53825536) (before_sound K116 V116) g120G g120T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K120 := extendKnown K116 5 [(120,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V120 : Known true K120 := extend_ok (m:=120) V116 low120 (by decide +kernel)

def g31Y : Array (Bits × Bits) := #[((repeatRows 231 ((((2309649398 * 1000000000000000 + 532830975987204) * 1000000000000000 + 810384783444859) * 1000000000000000 + 324272676847886) * 1000000000000000 + 270045835586267)), (repeatRows 231 (((374144 * 1000000000000000 + 240750749558815) * 1000000000000000 + 158204232426162) * 1000000000000000 + 311454668095488))),
    ((repeatRows 231 ((((2771580594 * 1000000000000000 + 643670738622333) * 1000000000000000 + 842563676003403) * 1000000000000000 + 852698144205130) * 1000000000000000 + 675644022764398)), (repeatRows 231 ((85070551 * 1000000000000000 + 165434751375616) * 1000000000000000 + 633632188268544))),
    ((repeatRows 231 ((((3260659337 * 1000000000000000 + 886154984979688) * 1000000000000000 + 551915038824202) * 1000000000000000 + 872668527228208) * 1000000000000000 + 725808415390835)), (repeatRows 231 (((784637342778 * 1000000000000000 + 915938853397209) * 1000000000000000 + 487856399697071) * 1000000000000000 + 216430420066304))),
    ((repeatRows 231 ((((3424118902 * 1000000000000000 + 40365682004463) * 1000000000000000 + 196919383498804) * 1000000000000000 + 304757100843005) * 1000000000000000 + 473915649638524)), (repeatRows 231 ((((3450871527 * 1000000000000000 + 891509210228259) * 1000000000000000 + 111264724571961) * 1000000000000000 + 220227035474594) * 1000000000000000 + 780098825551872))),
    ((repeatRows 231 ((((3450664194 * 1000000000000000 + 216853062984396) * 1000000000000000 + 802456193431565) * 1000000000000000 + 212600632151117) * 1000000000000000 + 266505177235328)), (repeatRows 231 ((((3450873173 * 1000000000000000 + 394497256000454) * 1000000000000000 + 596043033252547) * 1000000000000000 + 653527783180483) * 1000000000000000 + 150704107585536))),
    (0x0, 0x0),
    (0x0, 0x0)]
def g31C : List ColumnInfo := [(0,8,21,2,5), (1,0,30,0,4), (2,0,21,0,4), (2,8,21,0,4), (4,0,27,0,4), (8,0,23,0,5)]
def g31D4 (j : Nat) : Nat := if j = 0 then 0x5b89504 else 0
def g31D5 (j : Nat) : Nat := if j = 0 then (49539372286275 * 1000000000000000 + 381268920466690) else 0
def g31D6 (j : Nat) : Nat := if j = 0 then 0x2c68819f else 0
def g31L : Nat → Packing
  | 4 => (1, 2, 3, 0, 0, 1, 0, g31D4)
  | 5 => (3, 1, 3, 0, 0, 5, 0, g31D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g31D6)
  | _ => emptyPacking
def g31I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x4 else 0) tag
  | 6, tag => lookupShort 3 8 2 5 2 1 (fun j => if j=0 then 0x60275d0420 else 0) tag
  | _, _ => none
def g31 : Forest := ⟨31, 6, fun i => (g31Y[i]?).getD (0,0), g31C, [[], [32]], g31L, g31I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P4n0 : block g31 4 0 1 = true := by decide +kernel
theorem g31B4 : block g31 4 0 1 = true := g31P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5n0 : block g31 5 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5n2 : block g31 5 2 1 = true := by decide +kernel
theorem g31B5 : block g31 5 0 3 = true := (@block_merge g31 5 0 2 1 g31P5n0 g31P5n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6n0 : block g31 6 0 1 = true := by decide +kernel
theorem g31B6 : block g31 6 0 1 = true := g31P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31T : checkedTables g31 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g31 0 0 0 = true)
  · exact (rfl : block g31 1 0 0 = true)
  · exact (rfl : block g31 2 0 0 = true)
  · exact (rfl : block g31 3 0 0 = true)
  · exact g31B4
  · exact g31B5
  · exact g31B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31G : graphValid g31 (boundsBefore K120) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low31 : Lower true (varsX 31) (graphGoal 31) 7 := lower_forest (g:=g31) (i:=0) (hints:=4146) (before_sound K120 V120) g31G g31T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K31 := extendKnown K120 7 [(31,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V31 : Known true K31 := extend_ok (m:=31) V120 low31 (by decide +kernel)

def g47Y : Array (Bits × Bits) := #[((repeatRows 231 ((((2301224411 * 1000000000000000 + 181999374783556) * 1000000000000000 + 157995218179812) * 1000000000000000 + 470307955778116) * 1000000000000000 + 100317445969627)), (repeatRows 231 (((374144 * 1000000000000000 + 240750749558815) * 1000000000000000 + 158204232426162) * 1000000000000000 + 311454668095488))),
    ((repeatRows 231 ((((2761470609 * 1000000000000000 + 822672817177955) * 1000000000000000 + 459696197685347) * 1000000000000000 + 627940478921406) * 1000000000000000 + 471969955224430)), (repeatRows 231 ((85070551 * 1000000000000000 + 165434751375616) * 1000000000000000 + 633632188268544))),
    ((repeatRows 231 ((((3247179358 * 1000000000000000 + 124824423053850) * 1000000000000000 + 708091734400127) * 1000000000000000 + 906324973516576) * 1000000000000000 + 454242992004211)), (repeatRows 231 ((((3450871527 * 1000000000000000 + 891509209854114) * 1000000000000000 + 692108183566084) * 1000000000000000 + 537359749024715) * 1000000000000000 + 217829183356928))),
    ((repeatRows 231 ((((3437598881 * 1000000000000000 + 801696243930301) * 1000000000000000 + 40742687922879) * 1000000000000000 + 271100654554637) * 1000000000000000 + 745481073025148)), (repeatRows 231 (((784637716923 * 1000000000000000 + 335095394403086) * 1000000000000000 + 170723686146950) * 1000000000000000 + 778700062261248))),
    (0x0, 0x0),
    ((repeatRows 231 ((((3450664194 * 1000000000000000 + 216853062984396) * 1000000000000000 + 802456193431565) * 1000000000000000 + 212600632151117) * 1000000000000000 + 266505177235328)), (repeatRows 231 ((((3450873173 * 1000000000000000 + 394497256000454) * 1000000000000000 + 596043033252547) * 1000000000000000 + 653527783180483) * 1000000000000000 + 150704107585536))),
    (0x0, 0x0)]
def g47C : List ColumnInfo := [(0,4,42,1,5), (1,0,42,0,4), (1,4,42,0,4), (2,0,45,0,4), (4,0,43,0,5), (8,0,39,0,4)]
def g47D4 (j : Nat) : Nat := if j = 0 then 0x578d514 else 0
def g47D5 (j : Nat) : Nat := if j = 0 then (39636457615493 * 1000000000000000 + 767170446654739) else 0
def g47D6 (j : Nat) : Nat := if j = 0 then 0x2c68819f else 0
def g47L : Nat → Packing
  | 4 => (1, 2, 3, 0, 0, 1, 0, g47D4)
  | 5 => (3, 1, 3, 0, 0, 5, 0, g47D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g47D6)
  | _ => emptyPacking
def g47I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x0 else 0) tag
  | 6, tag => lookupShort 3 8 2 5 2 1 (fun j => if j=0 then 0xce2aed030 else 0) tag
  | _, _ => none
def g47 : Forest := ⟨47, 6, fun i => (g47Y[i]?).getD (0,0), g47C, [[], [49]], g47L, g47I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P4n0 : block g47 4 0 1 = true := by decide +kernel
theorem g47B4 : block g47 4 0 1 = true := g47P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5n0 : block g47 5 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5n2 : block g47 5 2 1 = true := by decide +kernel
theorem g47B5 : block g47 5 0 3 = true := (@block_merge g47 5 0 2 1 g47P5n0 g47P5n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6n0 : block g47 6 0 1 = true := by decide +kernel
theorem g47B6 : block g47 6 0 1 = true := g47P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47T : checkedTables g47 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g47 0 0 0 = true)
  · exact (rfl : block g47 1 0 0 = true)
  · exact (rfl : block g47 2 0 0 = true)
  · exact (rfl : block g47 3 0 0 = true)
  · exact g47B4
  · exact g47B5
  · exact g47B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47G : graphValid g47 (boundsBefore K31) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low47 : Lower true (varsX 47) (graphGoal 47) 7 := lower_forest (g:=g47) (i:=0) (hints:=4146) (before_sound K31 V31) g47G g47T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K47 := extendKnown K31 7 [(47,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V47 : Known true K47 := extend_ok (m:=47) V31 low47 (by decide +kernel)

def g55Y : Array (Bits × Bits) := #[((repeatRows 207 ((((137 * 1000000000000000 + 163099604842903) * 1000000000000000 + 164233566639586) * 1000000000000000 + 479553378773382) * 1000000000000000 + 903511892974423)), (repeatRows 207 (4951759566845 * 1000000000000000 + 781109626634240))),
    ((repeatRows 207 ((((164 * 1000000000000000 + 595680293920960) * 1000000000000000 + 824528528408056) * 1000000000000000 + 955334073352812) * 1000000000000000 + 250302048005530)), (repeatRows 207 ((348449102188 * 1000000000000000 + 671070068031711) * 1000000000000000 + 216890867089408))),
    ((repeatRows 207 ((((193 * 1000000000000000 + 547466903637976) * 1000000000000000 + 835712940305328) * 1000000000000000 + 439473302912315) * 1000000000000000 + 805559430869475)), (repeatRows 207 ((((205 * 1000000000000000 + 688045145222101) * 1000000000000000 + 415497863229843) * 1000000000000000 + 414752721383760) * 1000000000000000 + 860559032975360))),
    (0x0, 0x0),
    ((repeatRows 207 ((((204 * 1000000000000000 + 897081192412898) * 1000000000000000 + 52525175197812) * 1000000000000000 + 204958634295379) * 1000000000000000 + 963470453637628)), (repeatRows 207 (((2923 * 1000000000000000 + 2926212662109) * 1000000000000000 + 366383078936968) * 1000000000000000 + 29181216555008))),
    ((repeatRows 207 ((((205 * 1000000000000000 + 675539980114980) * 1000000000000000 + 910655493521340) * 1000000000000000 + 634110104138618) * 1000000000000000 + 866766517894656)), (repeatRows 207 ((((205 * 1000000000000000 + 688069665147832) * 1000000000000000 + 266096486013832) * 1000000000000000 + 405753176550638) * 1000000000000000 + 158171053490176))),
    (0x0, 0x0)]
def g55C : List ColumnInfo := [(1,0,54,0,5), (2,0,53,0,5), (4,0,51,0,5), (32,0,23,0,5)]
def g55D6 (j : Nat) : Nat := if j = 0 then 0xe411f else 0
def g55L : Nat → Packing
  | 6 => (1, 0, 2, 0, 0, 1, 0, g55D6)
  | _ => emptyPacking
def g55I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g55 : Forest := ⟨55, 6, fun i => (g55Y[i]?).getD (0,0), g55C, [[], [80, 33]], g55L, g55I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P6n0 : block g55 6 0 1 = true := by decide +kernel
theorem g55B6 : block g55 6 0 1 = true := g55P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55T : checkedTables g55 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g55 0 0 0 = true)
  · exact (rfl : block g55 1 0 0 = true)
  · exact (rfl : block g55 2 0 0 = true)
  · exact (rfl : block g55 3 0 0 = true)
  · exact (rfl : block g55 4 0 0 = true)
  · exact (rfl : block g55 5 0 0 = true)
  · exact g55B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55G : graphValid g55 (boundsBefore K47) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low55 : Lower true (varsX 55) (graphGoal 55) 7 := lower_forest (g:=g55) (i:=0) (hints:=66) (before_sound K47 V47) g55G g55T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K55 := extendKnown K47 7 [(55,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V55 : Known true K55 := extend_ok (m:=55) V47 low55 (by decide +kernel)

def g59Y : Array (Bits × Bits) := #[((repeatRows 207 ((((137 * 1000000000000000 + 127766383440651) * 1000000000000000 + 9812318412794) * 1000000000000000 + 99989082816342) * 1000000000000000 + 861315545847222)), (repeatRows 207 ((348449102188 * 1000000000000000 + 671070067441415) * 1000000000000000 + 547269641404416))),
    ((repeatRows 207 ((((164 * 1000000000000000 + 553334372087727) * 1000000000000000 + 326481688930145) * 1000000000000000 + 477535642320329) * 1000000000000000 + 146295738853083)), (repeatRows 207 (4951760157141 * 1000000000000000 + 450730852319232))),
    (0x0, 0x0),
    ((repeatRows 207 ((((193 * 1000000000000000 + 591406621023706) * 1000000000000000 + 93674686885766) * 1000000000000000 + 985052219189217) * 1000000000000000 + 787249822300387)), (repeatRows 207 (((24519925730 * 1000000000000000 + 851295521071443) * 1000000000000000 + 63070107843790) * 1000000000000000 + 275674124582912))),
    ((repeatRows 207 ((((204 * 1000000000000000 + 890804089929222) * 1000000000000000 + 444244925686320) * 1000000000000000 + 984161646255822) * 1000000000000000 + 537514683433212)), (repeatRows 207 (((24519928653 * 1000000000000000 + 853873284589825) * 1000000000000000 + 393418360442301) * 1000000000000000 + 815824289103872))),
    ((repeatRows 207 ((((205 * 1000000000000000 + 681817082598656) * 1000000000000000 + 518935743032831) * 1000000000000000 + 854907092178176) * 1000000000000000 + 292722288099072)), (repeatRows 207 ((((205 * 1000000000000000 + 688045145222101) * 1000000000000000 + 415149414086116) * 1000000000000000 + 378717895045304) * 1000000000000000 + 371527980941312))),
    (0x0, 0x0)]
def g59C : List ColumnInfo := [(1,0,58,0,5), (2,0,57,0,5), (8,0,51,0,5), (16,0,43,0,5)]
def g59D6 (j : Nat) : Nat := if j = 0 then 0xe411f else 0
def g59L : Nat → Packing
  | 6 => (1, 0, 2, 0, 0, 1, 0, g59D6)
  | _ => emptyPacking
def g59I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g59 : Forest := ⟨59, 6, fun i => (g59Y[i]?).getD (0,0), g59C, [[], [48, 65]], g59L, g59I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P6n0 : block g59 6 0 1 = true := by decide +kernel
theorem g59B6 : block g59 6 0 1 = true := g59P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59T : checkedTables g59 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g59 0 0 0 = true)
  · exact (rfl : block g59 1 0 0 = true)
  · exact (rfl : block g59 2 0 0 = true)
  · exact (rfl : block g59 3 0 0 = true)
  · exact (rfl : block g59 4 0 0 = true)
  · exact (rfl : block g59 5 0 0 = true)
  · exact g59B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59G : graphValid g59 (boundsBefore K55) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low59 : Lower true (varsX 59) (graphGoal 59) 7 := lower_forest (g:=g59) (i:=0) (hints:=4148) (before_sound K55 V55) g59G g59T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K59 := extendKnown K55 7 [(59,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V59 : Known true K59 := extend_ok (m:=59) V55 low59 (by decide +kernel)

def g61Y : Array (Bits × Bits) := #[((repeatRows 220 ((((1123439 * 1000000000000000 + 177740518162630) * 1000000000000000 + 839115989785335) * 1000000000000000 + 154862722430378) * 1000000000000000 + 439320017742775)), (repeatRows 220 ((1298 * 1000000000000000 + 73905148697085) * 1000000000000000 + 805147539374080))),
    (0x0, 0x0),
    ((repeatRows 220 ((((1347962 * 1000000000000000 + 221752893671907) * 1000000000000000 + 986595259491757) * 1000000000000000 + 17521157923819) * 1000000000000000 + 860196876038875)), (repeatRows 220 ((((1684996 * 1000000000000000 + 264962403922419) * 1000000000000000 + 119562892720404) * 1000000000000000 + 472471677638910) * 1000000000000000 + 879357628055552))),
    ((repeatRows 220 ((((1585946 * 1000000000000000 + 187236849448627) * 1000000000000000 + 661290530890932) * 1000000000000000 + 792175814812181) * 1000000000000000 + 768490301799650)), (repeatRows 220 (((95780948 * 1000000000000000 + 468160414869909) * 1000000000000000 + 327279734152990) * 1000000000000000 + 991626465705984))),
    ((repeatRows 220 ((((1678516 * 1000000000000000 + 285753886327659) * 1000000000000000 + 259949748548571) * 1000000000000000 + 880295948251342) * 1000000000000000 + 189699302146300)), (repeatRows 220 (((95780971 * 1000000000000000 + 304112609129525) * 1000000000000000 + 954181478909982) * 1000000000000000 + 452286845091840))),
    ((repeatRows 220 ((((1684894 * 1000000000000000 + 224372169323030) * 1000000000000000 + 900564582549651) * 1000000000000000 + 90814705850224) * 1000000000000000 + 741351954579200)), (repeatRows 220 ((((1684996 * 1000000000000000 + 666696819206195) * 1000000000000000 + 384324885079520) * 1000000000000000 + 413124632084809) * 1000000000000000 + 608873839165440))),
    (0x0, 0x0)]
def g61C : List ColumnInfo := [(0,8,21,32,5), (1,0,60,0,4), (4,0,57,0,5), (8,0,53,0,5), (16,0,45,0,4), (32,0,21,0,4), (32,8,21,0,4)]
def g61D4 (j : Nat) : Nat := if j = 0 then 0x5d85503 else 0
def g61D5 (j : Nat) : Nat := if j = 0 then 0x190808fd03 else 0
def g61D6 (j : Nat) : Nat := if j = 0 then 0x1ac6881df else 0
def g61L : Nat → Packing
  | 4 => (1, 2, 3, 0, 0, 1, 0, g61D4)
  | 5 => (1, 1, 3, 0, 0, 1, 0, g61D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g61D6)
  | _ => emptyPacking
def g61I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x60 else 0) tag
  | 6, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x40 else 0) tag
  | _, _ => none
def g61 : Forest := ⟨61, 6, fun i => (g61Y[i]?).getD (0,0), g61C, [[], [64]], g61L, g61I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P4n0 : block g61 4 0 1 = true := by decide +kernel
theorem g61B4 : block g61 4 0 1 = true := g61P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P5n0 : block g61 5 0 1 = true := by decide +kernel
theorem g61B5 : block g61 5 0 1 = true := g61P5n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P6n0 : block g61 6 0 1 = true := by decide +kernel
theorem g61B6 : block g61 6 0 1 = true := g61P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61T : checkedTables g61 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g61 0 0 0 = true)
  · exact (rfl : block g61 1 0 0 = true)
  · exact (rfl : block g61 2 0 0 = true)
  · exact (rfl : block g61 3 0 0 = true)
  · exact g61B4
  · exact g61B5
  · exact g61B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61G : graphValid g61 (boundsBefore K59) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low61 : Lower true (varsX 61) (graphGoal 61) 7 := lower_forest (g:=g61) (i:=0) (hints:=20482) (before_sound K59 V59) g61G g61T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K61 := extendKnown K59 7 [(61,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V61 : Known true K61 := extend_ok (m:=61) V59 low61 (by decide +kernel)

def g62Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((repeatRows 220 ((((1123439 * 1000000000000000 + 177740518162630) * 1000000000000000 + 839115989785335) * 1000000000000000 + 154862722430378) * 1000000000000000 + 439320017742775)), (repeatRows 220 (309484936034 * 1000000000000000 + 386366068424704))),
    ((repeatRows 220 ((((1347961 * 1000000000000000 + 820018286826166) * 1000000000000000 + 277623187506748) * 1000000000000000 + 131201523333394) * 1000000000000000 + 130633279877850)), (repeatRows 220 ((((1684996 * 1000000000000000 + 264962403922419) * 1000000000000000 + 119562892720404) * 1000000000000000 + 472781162574945) * 1000000000000000 + 248131514630144))),
    ((repeatRows 220 ((((1585946 * 1000000000000000 + 588971456294369) * 1000000000000000 + 370262602875941) * 1000000000000000 + 678495449402607) * 1000000000000000 + 498053897960675)), (repeatRows 220 (((95780948 * 1000000000000000 + 468160414869909) * 1000000000000000 + 326970249216956) * 1000000000000000 + 622852579131392))),
    ((repeatRows 220 ((((1678516 * 1000000000000000 + 285753886327659) * 1000000000000000 + 259949748548571) * 1000000000000000 + 880295948251342) * 1000000000000000 + 189699302146300)), (repeatRows 220 (((95780971 * 1000000000000000 + 304112609129525) * 1000000000000000 + 954181478909982) * 1000000000000000 + 452286845091840))),
    ((repeatRows 220 ((((1684894 * 1000000000000000 + 224372169323030) * 1000000000000000 + 900564582549651) * 1000000000000000 + 90814705850224) * 1000000000000000 + 741351954579200)), (repeatRows 220 ((((1684996 * 1000000000000000 + 666696819206195) * 1000000000000000 + 384324885079520) * 1000000000000000 + 413124632084809) * 1000000000000000 + 608873839165440))),
    (0x0, 0x0)]
def g62C : List ColumnInfo := [(0,4,42,16,5), (2,0,60,0,4), (4,0,58,0,5), (8,0,54,0,5), (16,0,42,0,4), (16,4,42,0,4), (32,0,30,0,4)]
def g62D4 (j : Nat) : Nat := if j = 0 then 0x5b89504 else 0
def g62D5 (j : Nat) : Nat := if j = 0 then 0x190808fd04 else 0
def g62D6 (j : Nat) : Nat := if j = 0 then 0x1ac6881df else 0
def g62L : Nat → Packing
  | 4 => (1, 2, 3, 0, 0, 1, 0, g62D4)
  | 5 => (1, 1, 3, 0, 0, 1, 0, g62D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g62D6)
  | _ => emptyPacking
def g62I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x60 else 0) tag
  | 6, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x40 else 0) tag
  | _, _ => none
def g62 : Forest := ⟨62, 6, fun i => (g62Y[i]?).getD (0,0), g62C, [[], [81]], g62L, g62I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62P4n0 : block g62 4 0 1 = true := by decide +kernel
theorem g62B4 : block g62 4 0 1 = true := g62P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62P5n0 : block g62 5 0 1 = true := by decide +kernel
theorem g62B5 : block g62 5 0 1 = true := g62P5n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62P6n0 : block g62 6 0 1 = true := by decide +kernel
theorem g62B6 : block g62 6 0 1 = true := g62P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62T : checkedTables g62 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g62 0 0 0 = true)
  · exact (rfl : block g62 1 0 0 = true)
  · exact (rfl : block g62 2 0 0 = true)
  · exact (rfl : block g62 3 0 0 = true)
  · exact g62B4
  · exact g62B5
  · exact g62B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62G : graphValid g62 (boundsBefore K61) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low62 : Lower true (varsX 62) (graphGoal 62) 7 := lower_forest (g:=g62) (i:=0) (hints:=1119280) (before_sound K61 V61) g62G g62T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K62 := extendKnown K61 7 [(62,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V62 : Known true K62 := extend_ok (m:=62) V61 low62 (by decide +kernel)

def g79Y : Array (Bits × Bits) := #[((repeatRows 231 ((((2300803161 * 1000000000000000 + 814457794723373) * 1000000000000000 + 725375739916560) * 1000000000000000 + 127609719724627) * 1000000000000000 + 591831026488795)), (repeatRows 231 (((374144 * 1000000000000000 + 240750749558815) * 1000000000000000 + 158204232426162) * 1000000000000000 + 311454668095488))),
    ((repeatRows 231 ((((2760628111 * 1000000000000000 + 87589657057590) * 1000000000000000 + 594457241158842) * 1000000000000000 + 942544006814429) * 1000000000000000 + 454997116262766)), (repeatRows 231 ((((3450871527 * 1000000000000000 + 890724572511335) * 1000000000000000 + 776169415239426) * 1000000000000000 + 214938100703260) * 1000000000000000 + 635030951559168))),
    ((repeatRows 231 ((((3248021856 * 1000000000000000 + 859907583174215) * 1000000000000000 + 573330690926632) * 1000000000000000 + 591721445623553) * 1000000000000000 + 471215830965875)), (repeatRows 231 (((784637342778 * 1000000000000000 + 915938853397209) * 1000000000000000 + 487856399697071) * 1000000000000000 + 216430420066304))),
    ((repeatRows 231 ((((3437598881 * 1000000000000000 + 801696243930301) * 1000000000000000 + 40742687922879) * 1000000000000000 + 271100654554637) * 1000000000000000 + 745481073025148)), (repeatRows 231 (((784637716923 * 1000000000000000 + 335095394403086) * 1000000000000000 + 170723686146950) * 1000000000000000 + 778700062261248))),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 231 ((((3450664194 * 1000000000000000 + 216853062984396) * 1000000000000000 + 802456193431565) * 1000000000000000 + 212600632151117) * 1000000000000000 + 266505177235328)), (repeatRows 231 ((((3450873173 * 1000000000000000 + 394497256000454) * 1000000000000000 + 596043033252547) * 1000000000000000 + 653527783180483) * 1000000000000000 + 150704107585536)))]
def g79C : List ColumnInfo := [(0,2,69,8,5), (1,0,78,0,4), (2,0,77,0,5), (4,0,75,0,4), (8,0,69,0,4), (8,2,69,0,4)]
def g79D4 (j : Nat) : Nat := if j = 0 then 0x5b89504 else 0
def g79D5 (j : Nat) : Nat := if j = 0 then (19828206880516 * 1000000000000000 + 447356754132226) else 0
def g79D6 (j : Nat) : Nat := if j = 0 then 0x2c68819f else 0
def g79L : Nat → Packing
  | 4 => (1, 2, 3, 0, 0, 1, 0, g79D4)
  | 5 => (3, 1, 3, 0, 0, 5, 0, g79D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g79D6)
  | _ => emptyPacking
def g79I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x40 else 0) tag
  | 6, tag => lookupShort 3 9 1 5 2 1 (fun j => if j=0 then 0x301200281502 else 0) tag
  | _, _ => none
def g79 : Forest := ⟨79, 6, fun i => (g79Y[i]?).getD (0,0), g79C, [[], [32]], g79L, g79I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P4n0 : block g79 4 0 1 = true := by decide +kernel
theorem g79B4 : block g79 4 0 1 = true := g79P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P5n0 : block g79 5 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P5n2 : block g79 5 2 1 = true := by decide +kernel
theorem g79B5 : block g79 5 0 3 = true := (@block_merge g79 5 0 2 1 g79P5n0 g79P5n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P6n0 : block g79 6 0 1 = true := by decide +kernel
theorem g79B6 : block g79 6 0 1 = true := g79P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79T : checkedTables g79 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g79 0 0 0 = true)
  · exact (rfl : block g79 1 0 0 = true)
  · exact (rfl : block g79 2 0 0 = true)
  · exact (rfl : block g79 3 0 0 = true)
  · exact g79B4
  · exact g79B5
  · exact g79B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79G : graphValid g79 (boundsBefore K62) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low79 : Lower true (varsX 79) (graphGoal 79) 7 := lower_forest (g:=g79) (i:=0) (hints:=4146) (before_sound K62 V62) g79G g79T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K79 := extendKnown K62 7 [(79,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V79 : Known true K79 := extend_ok (m:=79) V62 low79 (by decide +kernel)

def g87Y : Array (Bits × Bits) := #[((repeatRows 207 ((((137 * 1000000000000000 + 137991194908200) * 1000000000000000 + 731112568593621) * 1000000000000000 + 596365426615153) * 1000000000000000 + 199688812156759)), (repeatRows 207 (4951759566845 * 1000000000000000 + 781109626634240))),
    ((repeatRows 207 ((((164 * 1000000000000000 + 545463474051555) * 1000000000000000 + 958286532316127) * 1000000000000000 + 188958169036352) * 1000000000000000 + 842655886370202)), (repeatRows 207 ((((205 * 1000000000000000 + 688045145222101) * 1000000000000000 + 415497863188305) * 1000000000000000 + 49787963077015) * 1000000000000000 + 588418848030720))),
    ((repeatRows 207 ((((193 * 1000000000000000 + 597683723507381) * 1000000000000000 + 701954936397258) * 1000000000000000 + 205849207228775) * 1000000000000000 + 213205592504803)), (repeatRows 207 ((348449143727 * 1000000000000000 + 36034826338456) * 1000000000000000 + 489031052034048))),
    (0x0, 0x0),
    ((repeatRows 207 ((((204 * 1000000000000000 + 897081192412898) * 1000000000000000 + 52525175197812) * 1000000000000000 + 204958634295379) * 1000000000000000 + 963470453637628)), (repeatRows 207 (((2923 * 1000000000000000 + 2926212662109) * 1000000000000000 + 366383078936968) * 1000000000000000 + 29181216555008))),
    (0x0, 0x0),
    ((repeatRows 207 ((((205 * 1000000000000000 + 675539980114980) * 1000000000000000 + 910655493521340) * 1000000000000000 + 634110104138618) * 1000000000000000 + 866766517894656)), (repeatRows 207 ((((205 * 1000000000000000 + 688069665147832) * 1000000000000000 + 266096486013832) * 1000000000000000 + 405753176550638) * 1000000000000000 + 158171053490176)))]
def g87C : List ColumnInfo := [(2,0,85,0,7)]
def g87D7 (j : Nat) : Nat := if j = 0 then 0x5f else 0
def g87L : Nat → Packing
  | 7 => (1, 0, 1, 0, 0, 1, 0, g87D7)
  | _ => emptyPacking
def g87I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g87 : Forest := ⟨87, 7, fun i => (g87Y[i]?).getD (0,0), g87C, [[], [98], [32], [32, 98], [96, 98], [96]], g87L, g87I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g87P7n0 : block g87 7 0 1 = true := by decide +kernel
theorem g87B7 : block g87 7 0 1 = true := g87P7n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g87T : checkedTables g87 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g87 0 0 0 = true)
  · exact (rfl : block g87 1 0 0 = true)
  · exact (rfl : block g87 2 0 0 = true)
  · exact (rfl : block g87 3 0 0 = true)
  · exact (rfl : block g87 4 0 0 = true)
  · exact (rfl : block g87 5 0 0 = true)
  · exact (rfl : block g87 6 0 0 = true)
  · exact g87B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g87G : graphValid g87 (boundsBefore K79) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low87 : Lower true (varsX 87) (graphGoal 87) 8 := lower_forest (g:=g87) (i:=0) (hints:=66) (before_sound K79 V79) g87G g87T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K87 := extendKnown K79 8 [(87,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V87 : Known true K87 := extend_ok (m:=87) V79 low87 (by decide +kernel)

def g91Y : Array (Bits × Bits) := #[((repeatRows 220 ((((1123438 * 1000000000000000 + 776005911316889) * 1000000000000000 + 130143917800326) * 1000000000000000 + 268543087839952) * 1000000000000000 + 709756421581750)), (repeatRows 220 ((5444516572 * 1000000000000000 + 661110266643120) * 1000000000000000 + 972650277502976))),
    ((repeatRows 220 ((((1347962 * 1000000000000000 + 221752893671907) * 1000000000000000 + 986595259491757) * 1000000000000000 + 17521157923819) * 1000000000000000 + 860196876038875)), (repeatRows 220 ((((1684996 * 1000000000000000 + 264962403922419) * 1000000000000000 + 119557448203831) * 1000000000000000 + 811980380867858) * 1000000000000000 + 661847305551872))),
    (0x0, 0x0),
    ((repeatRows 220 ((((1585946 * 1000000000000000 + 588971456294369) * 1000000000000000 + 370262602875941) * 1000000000000000 + 678495449402607) * 1000000000000000 + 498053897960675)), (repeatRows 220 (((95780948 * 1000000000000000 + 468160414869909) * 1000000000000000 + 326970249216956) * 1000000000000000 + 622852579131392))),
    ((repeatRows 220 ((((1678516 * 1000000000000000 + 285753886327659) * 1000000000000000 + 259949748548571) * 1000000000000000 + 880295948251342) * 1000000000000000 + 189699302146300)), (repeatRows 220 (((95780971 * 1000000000000000 + 304112609129525) * 1000000000000000 + 954181478909982) * 1000000000000000 + 452286845091840))),
    (0x0, 0x0),
    ((repeatRows 220 ((((1684894 * 1000000000000000 + 224372169323030) * 1000000000000000 + 900564582549651) * 1000000000000000 + 90814705850224) * 1000000000000000 + 741351954579200)), (repeatRows 220 ((((1684996 * 1000000000000000 + 666696819206195) * 1000000000000000 + 384324885079520) * 1000000000000000 + 413124632084809) * 1000000000000000 + 608873839165440)))]
def g91C : List ColumnInfo := [(2,0,89,0,5)]
def g91D5 (j : Nat) : Nat := if j = 0 then 0x5f else 0
def g91L : Nat → Packing
  | 5 => (1, 0, 1, 0, 0, 1, 0, g91D5)
  | _ => emptyPacking
def g91I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g91 : Forest := ⟨91, 5, fun i => (g91Y[i]?).getD (0,0), g91C, [[], [49, 100]], g91L, g91I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91P5n0 : block g91 5 0 1 = true := by decide +kernel
theorem g91B5 : block g91 5 0 1 = true := g91P5n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91T : checkedTables g91 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g91 0 0 0 = true)
  · exact (rfl : block g91 1 0 0 = true)
  · exact (rfl : block g91 2 0 0 = true)
  · exact (rfl : block g91 3 0 0 = true)
  · exact (rfl : block g91 4 0 0 = true)
  · exact g91B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91G : graphValid g91 (boundsBefore K87) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low91 : Lower true (varsX 91) (graphGoal 91) 6 := lower_forest (g:=g91) (i:=0) (hints:=4148) (before_sound K87 V87) g91G g91T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K91 := extendKnown K87 6 [(91,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V91 : Known true K91 := extend_ok (m:=91) V87 low91 (by decide +kernel)

def g93Y : Array (Bits × Bits) := #[((repeatRows 207 ((((137 * 1000000000000000 + 127790903372227) * 1000000000000000 + 867657163137448) * 1000000000000000 + 362570321050872) * 1000000000000000 + 382510685574583)), (repeatRows 207 ((41538 * 1000000000000000 + 369916518463886) * 1000000000000000 + 793239773052928))),
    (0x0, 0x0),
    ((repeatRows 207 ((((164 * 1000000000000000 + 553334372087727) * 1000000000000000 + 326481688930145) * 1000000000000000 + 477535642320329) * 1000000000000000 + 146295738853083)), (repeatRows 207 ((348449102188 * 1000000000000000 + 666118308464865) * 1000000000000000 + 506149976244224))),
    ((repeatRows 207 ((((193 * 1000000000000000 + 591382101092129) * 1000000000000000 + 235829842161112) * 1000000000000000 + 722470980954688) * 1000000000000000 + 266054682573026)), (repeatRows 207 (((24519925730 * 1000000000000000 + 851295521071443) * 1000000000000000 + 68021867410635) * 1000000000000000 + 986415015428096))),
    ((repeatRows 207 ((((204 * 1000000000000000 + 890804089929222) * 1000000000000000 + 444244925686320) * 1000000000000000 + 984161646255822) * 1000000000000000 + 537514683433212)), (repeatRows 207 (((24519928653 * 1000000000000000 + 853873284589825) * 1000000000000000 + 393418360442301) * 1000000000000000 + 815824289103872))),
    (0x0, 0x0),
    ((repeatRows 207 ((((205 * 1000000000000000 + 681817082598656) * 1000000000000000 + 518935743032831) * 1000000000000000 + 854907092178176) * 1000000000000000 + 292722288099072)), (repeatRows 207 ((((205 * 1000000000000000 + 688045145222101) * 1000000000000000 + 415149414086116) * 1000000000000000 + 378717895045304) * 1000000000000000 + 371527980941312)))]
def g93C : List ColumnInfo := [(8,0,85,0,7)]
def g93D7 (j : Nat) : Nat := if j = 0 then 0x5f else 0
def g93L : Nat → Packing
  | 7 => (1, 0, 1, 0, 0, 1, 0, g93D7)
  | _ => emptyPacking
def g93I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g93 : Forest := ⟨93, 7, fun i => (g93Y[i]?).getD (0,0), g93C, [[], [66], [32], [32, 66], [64, 66], [64]], g93L, g93I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g93P7n0 : block g93 7 0 1 = true := by decide +kernel
theorem g93B7 : block g93 7 0 1 = true := g93P7n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g93T : checkedTables g93 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g93 0 0 0 = true)
  · exact (rfl : block g93 1 0 0 = true)
  · exact (rfl : block g93 2 0 0 = true)
  · exact (rfl : block g93 3 0 0 = true)
  · exact (rfl : block g93 4 0 0 = true)
  · exact (rfl : block g93 5 0 0 = true)
  · exact (rfl : block g93 6 0 0 = true)
  · exact g93B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g93G : graphValid g93 (boundsBefore K91) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low93 : Lower true (varsX 93) (graphGoal 93) 8 := lower_forest (g:=g93) (i:=0) (hints:=24578) (before_sound K91 V91) g93G g93T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K93 := extendKnown K91 8 [(93,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V93 : Known true K93 := extend_ok (m:=93) V91 low93 (by decide +kernel)

def g103Y : Array (Bits × Bits) := #[((repeatRows 220 ((((1123439 * 1000000000000000 + 177740518162630) * 1000000000000000 + 839115989785335) * 1000000000000000 + 154862722430378) * 1000000000000000 + 439320017742775)), (repeatRows 220 (309484936034 * 1000000000000000 + 386366068424704))),
    ((repeatRows 220 ((((1347961 * 1000000000000000 + 820018286826166) * 1000000000000000 + 277623187506748) * 1000000000000000 + 131201523333394) * 1000000000000000 + 130633279877850)), (repeatRows 220 ((((1684996 * 1000000000000000 + 264962403922419) * 1000000000000000 + 119562892720404) * 1000000000000000 + 472781162574945) * 1000000000000000 + 248131514630144))),
    ((repeatRows 220 ((((1585946 * 1000000000000000 + 588971456294369) * 1000000000000000 + 370262602875941) * 1000000000000000 + 678495449402607) * 1000000000000000 + 498053897960675)), (repeatRows 220 (((95780948 * 1000000000000000 + 468160414869909) * 1000000000000000 + 326970249216956) * 1000000000000000 + 622852579131392))),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 220 ((((1678516 * 1000000000000000 + 285753886327659) * 1000000000000000 + 259949748548571) * 1000000000000000 + 880295948251342) * 1000000000000000 + 189699302146300)), (repeatRows 220 (((95780971 * 1000000000000000 + 304112609129525) * 1000000000000000 + 954181478909982) * 1000000000000000 + 452286845091840))),
    ((repeatRows 220 ((((1684894 * 1000000000000000 + 224372169323030) * 1000000000000000 + 900564582549651) * 1000000000000000 + 90814705850224) * 1000000000000000 + 741351954579200)), (repeatRows 220 ((((1684996 * 1000000000000000 + 666696819206195) * 1000000000000000 + 384324885079520) * 1000000000000000 + 413124632084809) * 1000000000000000 + 608873839165440)))]
def g103C : List ColumnInfo := [(0,2,69,32,5), (1,0,102,0,4), (2,0,101,0,5), (4,0,99,0,5), (32,0,69,0,4), (32,2,69,0,4), (64,0,39,0,4)]
def g103D4 (j : Nat) : Nat := if j = 0 then 0x5b89504 else 0
def g103D5 (j : Nat) : Nat := if j = 0 then 0x190808fd04 else 0
def g103D6 (j : Nat) : Nat := if j = 0 then 0x1ac6881df else 0
def g103L : Nat → Packing
  | 4 => (1, 2, 3, 0, 0, 1, 0, g103D4)
  | 5 => (1, 1, 3, 0, 0, 1, 0, g103D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g103D6)
  | _ => emptyPacking
def g103I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0xc else 0) tag
  | 6, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x8 else 0) tag
  | _, _ => none
def g103 : Forest := ⟨103, 6, fun i => (g103Y[i]?).getD (0,0), g103C, [[], [96]], g103L, g103I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103P4n0 : block g103 4 0 1 = true := by decide +kernel
theorem g103B4 : block g103 4 0 1 = true := g103P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103P5n0 : block g103 5 0 1 = true := by decide +kernel
theorem g103B5 : block g103 5 0 1 = true := g103P5n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103P6n0 : block g103 6 0 1 = true := by decide +kernel
theorem g103B6 : block g103 6 0 1 = true := g103P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103T : checkedTables g103 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g103 0 0 0 = true)
  · exact (rfl : block g103 1 0 0 = true)
  · exact (rfl : block g103 2 0 0 = true)
  · exact (rfl : block g103 3 0 0 = true)
  · exact g103B4
  · exact g103B5
  · exact g103B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103G : graphValid g103 (boundsBefore K93) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low103 : Lower true (varsX 103) (graphGoal 103) 7 := lower_forest (g:=g103) (i:=0) (hints:=82) (before_sound K93 V93) g103G g103T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K103 := extendKnown K93 7 [(103,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V103 : Known true K103 := extend_ok (m:=103) V93 low103 (by decide +kernel)

def g107Y : Array (Bits × Bits) := #[((repeatRows 207 ((((137 * 1000000000000000 + 137966674976623) * 1000000000000000 + 873267723868967) * 1000000000000000 + 333784188380623) * 1000000000000000 + 678493672429398)), (repeatRows 207 ((348449102188 * 1000000000000000 + 671070067441415) * 1000000000000000 + 547269641404416))),
    ((repeatRows 207 ((((164 * 1000000000000000 + 545487993983132) * 1000000000000000 + 816131377040781) * 1000000000000000 + 451539407270882) * 1000000000000000 + 363851026097563)), (repeatRows 207 ((((205 * 1000000000000000 + 688045145222101) * 1000000000000000 + 415149414086116) * 1000000000000000 + 383669655202445) * 1000000000000000 + 822258833260544))),
    (0x0, 0x0),
    ((repeatRows 207 ((((193 * 1000000000000000 + 597683723507381) * 1000000000000000 + 701954936397258) * 1000000000000000 + 205849207228775) * 1000000000000000 + 213205592504803)), (repeatRows 207 ((348449143727 * 1000000000000000 + 36034826338456) * 1000000000000000 + 489031052034048))),
    (0x0, 0x0),
    ((repeatRows 207 ((((204 * 1000000000000000 + 897081192412898) * 1000000000000000 + 52525175197812) * 1000000000000000 + 204958634295379) * 1000000000000000 + 963470453637628)), (repeatRows 207 (((2923 * 1000000000000000 + 2926212662109) * 1000000000000000 + 366383078936968) * 1000000000000000 + 29181216555008))),
    ((repeatRows 207 ((((205 * 1000000000000000 + 675539980114980) * 1000000000000000 + 910655493521340) * 1000000000000000 + 634110104138618) * 1000000000000000 + 866766517894656)), (repeatRows 207 ((((205 * 1000000000000000 + 688069665147832) * 1000000000000000 + 266096486013832) * 1000000000000000 + 405753176550638) * 1000000000000000 + 158171053490176)))]
def g107C : List ColumnInfo := [(1,0,106,0,5), (2,0,105,0,5), (8,0,99,0,5), (64,0,43,0,5)]
def g107D6 (j : Nat) : Nat := if j = 0 then 0xe411f else 0
def g107L : Nat → Packing
  | 6 => (1, 0, 2, 0, 0, 1, 0, g107D6)
  | _ => emptyPacking
def g107I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g107 : Forest := ⟨107, 6, fun i => (g107Y[i]?).getD (0,0), g107C, [[], [16, 99]], g107L, g107I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107P6n0 : block g107 6 0 1 = true := by decide +kernel
theorem g107B6 : block g107 6 0 1 = true := g107P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107T : checkedTables g107 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g107 0 0 0 = true)
  · exact (rfl : block g107 1 0 0 = true)
  · exact (rfl : block g107 2 0 0 = true)
  · exact (rfl : block g107 3 0 0 = true)
  · exact (rfl : block g107 4 0 0 = true)
  · exact (rfl : block g107 5 0 0 = true)
  · exact g107B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107G : graphValid g107 (boundsBefore K103) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low107 : Lower true (varsX 107) (graphGoal 107) 7 := lower_forest (g:=g107) (i:=0) (hints:=4149) (before_sound K103 V103) g107G g107T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K107 := extendKnown K103 7 [(107,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V107 : Known true K107 := extend_ok (m:=107) V103 low107 (by decide +kernel)

def g109Y : Array (Bits × Bits) := #[((repeatRows 207 ((((137 * 1000000000000000 + 127594743919613) * 1000000000000000 + 4898405340214) * 1000000000000000 + 261920415174636) * 1000000000000000 + 212949567755695)), (repeatRows 207 ((41538 * 1000000000000000 + 369916518463886) * 1000000000000000 + 793239773052928))),
    (0x0, 0x0),
    ((repeatRows 207 ((((164 * 1000000000000000 + 552942053182497) * 1000000000000000 + 600964173335677) * 1000000000000000 + 276235830567856) * 1000000000000000 + 807173503215307)), (repeatRows 207 (((24519925730 * 1000000000000000 + 851295521029904) * 1000000000000000 + 693153589970199) * 1000000000000000 + 292793048793088))),
    ((repeatRows 207 ((((193 * 1000000000000000 + 591774419997358) * 1000000000000000 + 961347357755580) * 1000000000000000 + 923770792707160) * 1000000000000000 + 605176918210802)), (repeatRows 207 ((348449143727 * 1000000000000000 + 40986585905302) * 1000000000000000 + 199771942879232))),
    (0x0, 0x0),
    ((repeatRows 207 ((((204 * 1000000000000000 + 890804089929222) * 1000000000000000 + 444244925686320) * 1000000000000000 + 984161646255822) * 1000000000000000 + 537514683433212)), (repeatRows 207 (((24519928653 * 1000000000000000 + 853873284589825) * 1000000000000000 + 393418360442301) * 1000000000000000 + 815824289103872))),
    ((repeatRows 207 ((((205 * 1000000000000000 + 681817082598656) * 1000000000000000 + 518935743032831) * 1000000000000000 + 854907092178176) * 1000000000000000 + 292722288099072)), (repeatRows 207 ((((205 * 1000000000000000 + 688045145222101) * 1000000000000000 + 415149414086116) * 1000000000000000 + 378717895045304) * 1000000000000000 + 371527980941312)))]
def g109C : List ColumnInfo := [(1,0,108,0,5), (4,0,105,0,5), (8,0,101,0,5), (32,0,77,0,5)]
def g109D6 (j : Nat) : Nat := if j = 0 then 0xe411f else 0
def g109L : Nat → Packing
  | 6 => (1, 0, 2, 0, 0, 1, 0, g109D6)
  | _ => emptyPacking
def g109I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g109 : Forest := ⟨109, 6, fun i => (g109Y[i]?).getD (0,0), g109C, [[], [80, 50]], g109L, g109I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109P6n0 : block g109 6 0 1 = true := by decide +kernel
theorem g109B6 : block g109 6 0 1 = true := g109P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109T : checkedTables g109 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g109 0 0 0 = true)
  · exact (rfl : block g109 1 0 0 = true)
  · exact (rfl : block g109 2 0 0 = true)
  · exact (rfl : block g109 3 0 0 = true)
  · exact (rfl : block g109 4 0 0 = true)
  · exact (rfl : block g109 5 0 0 = true)
  · exact g109B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109G : graphValid g109 (boundsBefore K107) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low109 : Lower true (varsX 109) (graphGoal 109) 7 := lower_forest (g:=g109) (i:=0) (hints:=20482) (before_sound K107 V107) g109G g109T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K109 := extendKnown K107 7 [(109,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V109 : Known true K109 := extend_ok (m:=109) V107 low109 (by decide +kernel)

def g110Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((repeatRows 220 ((((1123333 * 1000000000000000 + 119804310886819) * 1000000000000000 + 670488985742989) * 1000000000000000 + 166479190557985) * 1000000000000000 + 834530631232175)), (repeatRows 220 ((((1684996 * 1000000000000000 + 264962403922419) * 1000000000000000 + 119557448203831) * 1000000000000000 + 811980380794071) * 1000000000000000 + 720736835239936))),
    ((repeatRows 220 ((((1348058 * 1000000000000000 + 236323929804176) * 1000000000000000 + 430920463908880) * 1000000000000000 + 847913825035569) * 1000000000000000 + 225896358523850)), (repeatRows 220 (((95780948 * 1000000000000000 + 468160414868611) * 1000000000000000 + 253374585529692) * 1000000000000000 + 162773760344064))),
    ((repeatRows 220 ((((1585953 * 1000000000000000 + 16725165826236) * 1000000000000000 + 713815754636083) * 1000000000000000 + 859609602849419) * 1000000000000000 + 171071436537075)), (repeatRows 220 ((5444517870 * 1000000000000000 + 734705930404172) * 1000000000000000 + 373839566602240))),
    (0x0, 0x0),
    ((repeatRows 220 ((((1678516 * 1000000000000000 + 285753886327659) * 1000000000000000 + 259949748548571) * 1000000000000000 + 880295948251342) * 1000000000000000 + 189699302146300)), (repeatRows 220 (((95780971 * 1000000000000000 + 304112609129525) * 1000000000000000 + 954181478909982) * 1000000000000000 + 452286845091840))),
    ((repeatRows 220 ((((1684894 * 1000000000000000 + 224372169323030) * 1000000000000000 + 900564582549651) * 1000000000000000 + 90814705850224) * 1000000000000000 + 741351954579200)), (repeatRows 220 ((((1684996 * 1000000000000000 + 666696819206195) * 1000000000000000 + 384324885079520) * 1000000000000000 + 413124632084809) * 1000000000000000 + 608873839165440)))]
def g110C : List ColumnInfo := [(0,4,42,64,5), (2,0,108,0,5), (4,0,106,0,5), (8,0,102,0,4), (32,0,78,0,4), (64,0,42,0,4), (64,4,42,0,4)]
def g110D4 (j : Nat) : Nat := if j = 0 then 0x5e81523 else 0
def g110D5 (j : Nat) : Nat := if j = 0 then 0x190808fd23 else 0
def g110D6 (j : Nat) : Nat := if j = 0 then 0x1ac6881df else 0
def g110L : Nat → Packing
  | 4 => (1, 2, 3, 0, 0, 1, 0, g110D4)
  | 5 => (1, 1, 3, 0, 0, 1, 0, g110D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g110D6)
  | _ => emptyPacking
def g110I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x4 else 0) tag
  | 6, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x20 else 0) tag
  | _, _ => none
def g110 : Forest := ⟨110, 6, fun i => (g110Y[i]?).getD (0,0), g110C, [[], [83]], g110L, g110I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110P4n0 : block g110 4 0 1 = true := by decide +kernel
theorem g110B4 : block g110 4 0 1 = true := g110P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110P5n0 : block g110 5 0 1 = true := by decide +kernel
theorem g110B5 : block g110 5 0 1 = true := g110P5n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110P6n0 : block g110 6 0 1 = true := by decide +kernel
theorem g110B6 : block g110 6 0 1 = true := g110P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110T : checkedTables g110 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g110 0 0 0 = true)
  · exact (rfl : block g110 1 0 0 = true)
  · exact (rfl : block g110 2 0 0 = true)
  · exact (rfl : block g110 3 0 0 = true)
  · exact g110B4
  · exact g110B5
  · exact g110B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110G : graphValid g110 (boundsBefore K109) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low110 : Lower true (varsX 110) (graphGoal 110) 7 := lower_forest (g:=g110) (i:=0) (hints:=34608688) (before_sound K109 V109) g110G g110T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K110 := extendKnown K109 7 [(110,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V110 : Known true K110 := extend_ok (m:=110) V109 low110 (by decide +kernel)

def g115Y : Array (Bits × Bits) := #[((repeatRows 192 (((4185118736599 * 1000000000000000 + 163984922565232) * 1000000000000000 + 329976916961195) * 1000000000000000 + 485534234521261)), (repeatRows 192 (79228157791898 * 1000000000000000 + 136198858670080))),
    ((repeatRows 192 (((5021529485666 * 1000000000000000 + 112883252655088) * 1000000000000000 + 928584689200085) * 1000000000000000 + 108419036236598)), (repeatRows 192 (((6277101361242 * 1000000000000000 + 261607124642363) * 1000000000000000 + 143577403248166) * 1000000000000000 + 468663870750720))),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 192 (((5908132459843 * 1000000000000000 + 462643575042166) * 1000000000000000 + 651327478189547) * 1000000000000000 + 647463387624391)), (repeatRows 192 ((1329227 * 1000000000000000 + 916556753358639) * 1000000000000000 + 469466736394240))),
    ((repeatRows 192 (((6252962310168 * 1000000000000000 + 287052114152590) * 1000000000000000 + 288976667565395) * 1000000000000000 + 772020105348088)), (repeatRows 192 ((22300743869302 * 1000000000000000 + 627356619845368) * 1000000000000000 + 841301225635840))),
    ((repeatRows 192 (((6276718985623 * 1000000000000000 + 69784634449748) * 1000000000000000 + 382020953327772) * 1000000000000000 + 612353956248576)), (repeatRows 192 (((6277101735386 * 1000000000000000 + 658463090590892) * 1000000000000000 + 584524880384082) * 1000000000000000 + 796102528532480)))]
def g115C : List ColumnInfo := [(2,0,113,0,7)]
def g115D7 (j : Nat) : Nat := if j = 0 then 0x5f else 0
def g115L : Nat → Packing
  | 7 => (1, 0, 1, 0, 0, 1, 0, g115D7)
  | _ => emptyPacking
def g115I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g115 : Forest := ⟨115, 7, fun i => (g115Y[i]?).getD (0,0), g115C, [[], [84], [96], [96, 84]], g115L, g115I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g115P7n0 : block g115 7 0 1 = true := by decide +kernel
theorem g115B7 : block g115 7 0 1 = true := g115P7n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g115T : checkedTables g115 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g115 0 0 0 = true)
  · exact (rfl : block g115 1 0 0 = true)
  · exact (rfl : block g115 2 0 0 = true)
  · exact (rfl : block g115 3 0 0 = true)
  · exact (rfl : block g115 4 0 0 = true)
  · exact (rfl : block g115 5 0 0 = true)
  · exact (rfl : block g115 6 0 0 = true)
  · exact g115B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g115G : graphValid g115 (boundsBefore K110) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low115 : Lower true (varsX 115) (graphGoal 115) 8 := lower_forest (g:=g115) (i:=0) (hints:=68) (before_sound K110 V110) g115G g115T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K115 := extendKnown K110 8 [(115,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V115 : Known true K115 := extend_ok (m:=115) V110 low115 (by decide +kernel)

def g117Y : Array (Bits × Bits) := #[((repeatRows 175 (((31927501 * 1000000000000000 + 865144479332895) * 1000000000000000 + 517465399024238) * 1000000000000000 + 648930384303803)), (repeatRows 175 0x3fffffe000000)),
    (0x0, 0x0),
    ((repeatRows 175 (((38312965 * 1000000000000000 + 415181805975043) * 1000000000000000 + 664241695563116) * 1000000000000000 + 624102156770093)), (repeatRows 175 (((1 * 1000000000000000 + 427247650170664) * 1000000000000000 + 15941015815458) * 1000000000000000 + 406264666587136))),
    (0x0, 0x0),
    ((repeatRows 175 (((45074101 * 1000000000000000 + 977850660082086) * 1000000000000000 + 82650060017845) * 1000000000000000 + 793232502514638)), (repeatRows 175 ((1 * 1000000000000000 + 267650562449297) * 1000000000000000 + 538539541495808))),
    ((repeatRows 175 (((47704853 * 1000000000000000 + 529870343212709) * 1000000000000000 + 63397597478879) * 1000000000000000 + 775509488468976)), (repeatRows 175 (((1 * 1000000000000000 + 427247692705958) * 1000000000000000 + 613407685741220) * 1000000000000000 + 93639679541248))),
    ((repeatRows 175 (((47889025 * 1000000000000000 + 577625875017773) * 1000000000000000 + 200363203709001) * 1000000000000000 + 303797824224256)), (repeatRows 175 (((47890484 * 1000000000000000 + 224811334117738) * 1000000000000000 + 463540161192538) * 1000000000000000 + 590461185490944)))]
def g117C : List ColumnInfo := [(4,0,113,0,7)]
def g117D7 (j : Nat) : Nat := if j = 0 then 0x5f else 0
def g117L : Nat → Packing
  | 7 => (1, 0, 1, 0, 0, 1, 0, g117D7)
  | _ => emptyPacking
def g117I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g117 : Forest := ⟨117, 7, fun i => (g117Y[i]?).getD (0,0), g117C, [[], [100], [82], [82, 100], [64], [64, 100], [64, 82], [64, 82, 100], [96, 100], [96], [96, 82, 100], [96, 82]], g117L, g117I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g117P7n0 : block g117 7 0 1 = true := by decide +kernel
theorem g117B7 : block g117 7 0 1 = true := g117P7n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g117T : checkedTables g117 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g117 0 0 0 = true)
  · exact (rfl : block g117 1 0 0 = true)
  · exact (rfl : block g117 2 0 0 = true)
  · exact (rfl : block g117 3 0 0 = true)
  · exact (rfl : block g117 4 0 0 = true)
  · exact (rfl : block g117 5 0 0 = true)
  · exact (rfl : block g117 6 0 0 = true)
  · exact g117B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g117G : graphValid g117 (boundsBefore K115) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low117 : Lower true (varsX 117) (graphGoal 117) 8 := lower_forest (g:=g117) (i:=0) (hints:=2) (before_sound K115 V115) g117G g117T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K117 := extendKnown K115 8 [(117,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V117 : Known true K117 := extend_ok (m:=117) V115 low117 (by decide +kernel)

def g118Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((repeatRows 207 ((((137 * 1000000000000000 + 125584109530310) * 1000000000000000 + 661621137918564) * 1000000000000000 + 730258879943215) * 1000000000000000 + 474948110112093)), (repeatRows 207 ((((205 * 1000000000000000 + 688045145222101) * 1000000000000000 + 415149414086116) * 1000000000000000 + 383669654612150) * 1000000000000000 + 152637607575552))),
    ((repeatRows 207 ((((164 * 1000000000000000 + 557919599292599) * 1000000000000000 + 743467652440492) * 1000000000000000 + 580227192177349) * 1000000000000000 + 609786867869590)), (repeatRows 207 (((2923 * 1000000000000000 + 2926212662109) * 1000000000000000 + 371334839094109) * 1000000000000000 + 479912068874240))),
    (0x0, 0x0),
    ((repeatRows 207 ((((193 * 1000000000000000 + 597781803233689) * 1000000000000000 + 133334315295875) * 1000000000000000 + 256174160166893) * 1000000000000000 + 297986151414247)), (repeatRows 207 ((41538 * 1000000000000000 + 369916518463886) * 1000000000000000 + 722871037263872))),
    ((repeatRows 207 ((((204 * 1000000000000000 + 896983112686590) * 1000000000000000 + 621145796299195) * 1000000000000000 + 154633681357261) * 1000000000000000 + 878689894728184)), (repeatRows 207 (((2923 * 1000000000000000 + 3274661764298) * 1000000000000000 + 32501386811537) * 1000000000000000 + 795341231325184))),
    ((repeatRows 207 ((((205 * 1000000000000000 + 675539980114980) * 1000000000000000 + 910655493521340) * 1000000000000000 + 634110104138618) * 1000000000000000 + 866766517894656)), (repeatRows 207 ((((205 * 1000000000000000 + 688069665147832) * 1000000000000000 + 266096486013832) * 1000000000000000 + 405753176550638) * 1000000000000000 + 158171053490176)))]
def g118C : List ColumnInfo := [(2,0,116,0,5), (4,0,114,0,5), (32,0,86,0,5), (64,0,54,0,5)]
def g118D6 (j : Nat) : Nat := if j = 0 then 0xe411f else 0
def g118L : Nat → Packing
  | 6 => (1, 0, 2, 0, 0, 1, 0, g118D6)
  | _ => emptyPacking
def g118I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g118 : Forest := ⟨118, 6, fun i => (g118Y[i]?).getD (0,0), g118C, [[], [33, 101]], g118L, g118I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g118P6n0 : block g118 6 0 1 = true := by decide +kernel
theorem g118B6 : block g118 6 0 1 = true := g118P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g118T : checkedTables g118 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g118 0 0 0 = true)
  · exact (rfl : block g118 1 0 0 = true)
  · exact (rfl : block g118 2 0 0 = true)
  · exact (rfl : block g118 3 0 0 = true)
  · exact (rfl : block g118 4 0 0 = true)
  · exact (rfl : block g118 5 0 0 = true)
  · exact g118B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g118G : graphValid g118 (boundsBefore K117) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low118 : Lower true (varsX 118) (graphGoal 118) 7 := lower_forest (g:=g118) (i:=0) (hints:=34669632) (before_sound K117 V117) g118G g118T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K118 := extendKnown K117 7 [(118,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V118 : Known true K118 := extend_ok (m:=118) V117 low118 (by decide +kernel)

def g121Y : Array (Bits × Bits) := #[((repeatRows 192 (((4184799217246 * 1000000000000000 + 159316068269941) * 1000000000000000 + 713064673354652) * 1000000000000000 + 241524452666199)), (repeatRows 192 (79228157791898 * 1000000000000000 + 136198858670080))),
    (0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 192 (((5021758462064 * 1000000000000000 + 284847349644219) * 1000000000000000 + 909322737311565) * 1000000000000000 + 746983423233434)), (repeatRows 192 ((22300743869302 * 1000000000000000 + 706584782359632) * 1000000000000000 + 897419792875520))),
    ((repeatRows 192 (((5907951373933 * 1000000000000000 + 797234060429847) * 1000000000000000 + 378979087199422) * 1000000000000000 + 436572597907939)), (repeatRows 192 ((22300745198530 * 1000000000000000 + 543913373204008) * 1000000000000000 + 310767962030080))),
    ((repeatRows 192 (((6252772244792 * 1000000000000000 + 26663615344618) * 1000000000000000 + 821305215865016) * 1000000000000000 + 418440516141564)), (repeatRows 192 (((374144 * 1000000000000000 + 396855965948529) * 1000000000000000 + 520175639650180) * 1000000000000000 + 383557225021440))),
    ((repeatRows 192 (((6276910547577 * 1000000000000000 + 96002963956995) * 1000000000000000 + 215579581813194) * 1000000000000000 + 323048345370112)), (repeatRows 192 (((6277101361242 * 1000000000000000 + 261607124642363) * 1000000000000000 + 64349240733902) * 1000000000000000 + 412545303511040)))]
def g121C : List ColumnInfo := [(8,0,113,0,7)]
def g121D7 (j : Nat) : Nat := if j = 0 then 0x5f else 0
def g121L : Nat → Packing
  | 7 => (1, 0, 1, 0, 0, 1, 0, g121D7)
  | _ => emptyPacking
def g121I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g121 : Forest := ⟨121, 7, fun i => (g121Y[i]?).getD (0,0), g121C, [[], [101], [64], [64, 101]], g121L, g121I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g121P7n0 : block g121 7 0 1 = true := by decide +kernel
theorem g121B7 : block g121 7 0 1 = true := g121P7n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g121T : checkedTables g121 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g121 0 0 0 = true)
  · exact (rfl : block g121 1 0 0 = true)
  · exact (rfl : block g121 2 0 0 = true)
  · exact (rfl : block g121 3 0 0 = true)
  · exact (rfl : block g121 4 0 0 = true)
  · exact (rfl : block g121 5 0 0 = true)
  · exact (rfl : block g121 6 0 0 = true)
  · exact g121B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g121G : graphValid g121 (boundsBefore K118) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low121 : Lower true (varsX 121) (graphGoal 121) 8 := lower_forest (g:=g121) (i:=0) (hints:=20484) (before_sound K118 V118) g121G g121T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K121 := extendKnown K118 8 [(121,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V121 : Known true K121 := extend_ok (m:=121) V118 low121 (by decide +kernel)

def g122Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((repeatRows 192 (((4184736360979 * 1000000000000000 + 994463178900376) * 1000000000000000 + 345803248382873) * 1000000000000000 + 242702856235695)), (repeatRows 192 (((6277101361242 * 1000000000000000 + 261607124642363) * 1000000000000000 + 64349240733902) * 1000000000000000 + 694020263444480))),
    (0x0, 0x0),
    ((repeatRows 192 (((5021912235429 * 1000000000000000 + 723862453994763) * 1000000000000000 + 754230151974667) * 1000000000000000 + 940529114500917)), (repeatRows 192 ((1329227 * 1000000000000000 + 916556758081005) * 1000000000000000 + 670861404897280))),
    ((repeatRows 192 (((5908132085699 * 1000000000000000 + 21186117367347) * 1000000000000000 + 809855683993287) * 1000000000000000 + 58184687645638)), (repeatRows 192 ((1329227 * 1000000000000000 + 995784911150537) * 1000000000000000 + 324190635130880))),
    ((repeatRows 192 (((6252962310168 * 1000000000000000 + 287052114152590) * 1000000000000000 + 288976667565395) * 1000000000000000 + 772020105348088)), (repeatRows 192 ((22300743869302 * 1000000000000000 + 627356619845368) * 1000000000000000 + 841301225635840))),
    ((repeatRows 192 (((6276718985623 * 1000000000000000 + 69784634449748) * 1000000000000000 + 382020953327772) * 1000000000000000 + 612353956248576)), (repeatRows 192 (((6277101735386 * 1000000000000000 + 658463090590892) * 1000000000000000 + 584524880384082) * 1000000000000000 + 796102528532480)))]
def g122C : List ColumnInfo := [(2,0,120,0,5)]
def g122D5 (j : Nat) : Nat := if j = 0 then 0x5f else 0
def g122L : Nat → Packing
  | 5 => (1, 0, 1, 0, 0, 1, 0, g122D5)
  | _ => emptyPacking
def g122I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g122 : Forest := ⟨122, 5, fun i => (g122Y[i]?).getD (0,0), g122C, [[], [67], [49, 100], [49, 99, 100], [65, 67, 100], [65, 99], [97], [97, 67]], g122L, g122I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g122P5n0 : block g122 5 0 1 = true := by decide +kernel
theorem g122B5 : block g122 5 0 1 = true := g122P5n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g122T : checkedTables g122 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g122 0 0 0 = true)
  · exact (rfl : block g122 1 0 0 = true)
  · exact (rfl : block g122 2 0 0 = true)
  · exact (rfl : block g122 3 0 0 = true)
  · exact (rfl : block g122 4 0 0 = true)
  · exact g122B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g122G : graphValid g122 (boundsBefore K121) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low122 : Lower true (varsX 122) (graphGoal 122) 6 := lower_forest (g:=g122) (i:=0) (hints:=51449904) (before_sound K121 V121) g122G g122T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K122 := extendKnown K121 6 [(122,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V122 : Known true K122 := extend_ok (m:=122) V121 low122 (by decide +kernel)

def g124Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((repeatRows 207 ((((137 * 1000000000000000 + 127496664193305) * 1000000000000000 + 573519026441597) * 1000000000000000 + 211595462236518) * 1000000000000000 + 128169008846251)), (repeatRows 207 (((24519925730 * 1000000000000000 + 850947071927716) * 1000000000000000 + 31987041072179) * 1000000000000000 + 567752699183104))),
    ((repeatRows 207 ((((164 * 1000000000000000 + 553015612977228) * 1000000000000000 + 174498707509640) * 1000000000000000 + 63979545271445) * 1000000000000000 + 370758922397390)), (repeatRows 207 ((348449102188 * 1000000000000000 + 671070068031711) * 1000000000000000 + 216890867089408))),
    ((repeatRows 207 ((((193 * 1000000000000000 + 591798939928935) * 1000000000000000 + 819192202480235) * 1000000000000000 + 186352030941690) * 1000000000000000 + 126372057938163)), (repeatRows 207 ((348449143727 * 1000000000000000 + 36034826338456) * 1000000000000000 + 489031052034048))),
    ((repeatRows 207 ((((204 * 1000000000000000 + 890804089929222) * 1000000000000000 + 444244925686320) * 1000000000000000 + 984161646255822) * 1000000000000000 + 537514683433212)), (repeatRows 207 (((24519928653 * 1000000000000000 + 853873284589825) * 1000000000000000 + 393418360442301) * 1000000000000000 + 815824289103872))),
    ((repeatRows 207 ((((205 * 1000000000000000 + 681817082598656) * 1000000000000000 + 518935743032831) * 1000000000000000 + 854907092178176) * 1000000000000000 + 292722288099072)), (repeatRows 207 ((((205 * 1000000000000000 + 688045145222101) * 1000000000000000 + 415149414086116) * 1000000000000000 + 378717895045304) * 1000000000000000 + 371527980941312)))]
def g124C : List ColumnInfo := [(4,0,120,0,5), (8,0,116,0,5), (16,0,108,0,5), (32,0,92,0,5)]
def g124D6 (j : Nat) : Nat := if j = 0 then 0xe411f else 0
def g124L : Nat → Packing
  | 6 => (1, 0, 2, 0, 0, 1, 0, g124D6)
  | _ => emptyPacking
def g124I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g124 : Forest := ⟨124, 6, fun i => (g124Y[i]?).getD (0,0), g124C, [[], [50, 84]], g124L, g124I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124P6n0 : block g124 6 0 1 = true := by decide +kernel
theorem g124B6 : block g124 6 0 1 = true := g124P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124T : checkedTables g124 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g124 0 0 0 = true)
  · exact (rfl : block g124 1 0 0 = true)
  · exact (rfl : block g124 2 0 0 = true)
  · exact (rfl : block g124 3 0 0 = true)
  · exact (rfl : block g124 4 0 0 = true)
  · exact (rfl : block g124 5 0 0 = true)
  · exact g124B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124G : graphValid g124 (boundsBefore K122) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low124 : Lower true (varsX 124) (graphGoal 124) 7 := lower_forest (g:=g124) (i:=0) (hints:=36852736) (before_sound K122 V122) g124G g124T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K124 := extendKnown K122 7 [(124,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V124 : Known true K124 := extend_ok (m:=124) V122 low124 (by decide +kernel)

def g63Y : Array (Bits × Bits) := #[((repeatRows 663 (((((((((((((25515 * 1000000000000000 + 17350032849750) * 1000000000000000 + 989011226921331) * 1000000000000000 + 396248983097582) * 1000000000000000 + 164084552177790) * 1000000000000000 + 122448310828165) * 1000000000000000 + 946287153337046) * 1000000000000000 + 393112429532391) * 1000000000000000 + 709302160708040) * 1000000000000000 + 552711643849462) * 1000000000000000 + 587196622508368) * 1000000000000000 + 319914147719290) * 1000000000000000 + 913732916713630) * 1000000000000000 + 194595425250011)), (repeatRows 663 ((((((((661 * 1000000000000000 + 55968790248305) * 1000000000000000 + 384092461303617) * 1000000000000000 + 553643330084297) * 1000000000000000 + 152797324330207) * 1000000000000000 + 445430660968772) * 1000000000000000 + 894988912900898) * 1000000000000000 + 283628353621633) * 1000000000000000 + 846716781297664))),
    ((repeatRows 663 (((((((((((((30618 * 1000000000000000 + 20820039433298) * 1000000000000000 + 319429581549362) * 1000000000000000 + 468836581929140) * 1000000000000000 + 604612364529001) * 1000000000000000 + 157009838280430) * 1000000000000000 + 916844150579292) * 1000000000000000 + 602407209851580) * 1000000000000000 + 847529062136058) * 1000000000000000 + 559605359613238) * 1000000000000000 + 74758076997326) * 1000000000000000 + 620820080824247) * 1000000000000000 + 637116699559205) * 1000000000000000 + 962060152812398)), (repeatRows 663 ((((((130 * 1000000000000000 + 370302485407051) * 1000000000000000 + 625135905400128) * 1000000000000000 + 201530509616695) * 1000000000000000 + 74664799198109) * 1000000000000000 + 469436337791044) * 1000000000000000 + 463937724612608))),
    ((repeatRows 663 (((((((((((((36021 * 1000000000000000 + 200696373169660) * 1000000000000000 + 136921376662576) * 1000000000000000 + 943735034109185) * 1000000000000000 + 758288770134751) * 1000000000000000 + 271585503260651) * 1000000000000000 + 972426021236983) * 1000000000000000 + 521070658212675) * 1000000000000000 + 891520042932096) * 1000000000000000 + 694386801177581) * 1000000000000000 + 851277894070458) * 1000000000000000 + 981294280154554) * 1000000000000000 + 305782564306432) * 1000000000000000 + 804018752207987)), (repeatRows 663 (((((((((((((38272 * 1000000000000000 + 525864510470792) * 1000000000000000 + 239311124403151) * 1000000000000000 + 343507326122737) * 1000000000000000 + 253275156293212) * 1000000000000000 + 734167837037877) * 1000000000000000 + 169995045015081) * 1000000000000000 + 959050903718666) * 1000000000000000 + 848250766679231) * 1000000000000000 + 355957836744723) * 1000000000000000 + 271320715149563) * 1000000000000000 + 265850594477235) * 1000000000000000 + 342628116885999) * 1000000000000000 + 354011810004992))),
    ((repeatRows 663 (((((((((((((38123 * 1000000000000000 + 605556898713060) * 1000000000000000 + 653872386604289) * 1000000000000000 + 418590632485224) * 1000000000000000 + 606916560241549) * 1000000000000000 + 645125474158692) * 1000000000000000 + 7922049095450) * 1000000000000000 + 650095813556262) * 1000000000000000 + 684638689761013) * 1000000000000000 + 281268291701549) * 1000000000000000 + 187838648895547) * 1000000000000000 + 478215031935540) * 1000000000000000 + 175520303704627) * 1000000000000000 + 430136471339132)), (repeatRows 663 (((((((((((7547 * 1000000000000000 + 924849643079352) * 1000000000000000 + 531126676328751) * 1000000000000000 + 454034950292283) * 1000000000000000 + 194002069512085) * 1000000000000000 + 679260151400494) * 1000000000000000 + 30816217016786) * 1000000000000000 + 974103352360247) * 1000000000000000 + 80335512586243) * 1000000000000000 + 790500564600482) * 1000000000000000 + 143118245445930) * 1000000000000000 + 793826204516352))),
    ((repeatRows 663 (((((((((((((38271 * 1000000000000000 + 941907753340927) * 1000000000000000 + 778359100261904) * 1000000000000000 + 103815765075722) * 1000000000000000 + 766499938949596) * 1000000000000000 + 473619568853395) * 1000000000000000 + 269364801319260) * 1000000000000000 + 268737701888283) * 1000000000000000 + 60410180263253) * 1000000000000000 + 458402839805536) * 1000000000000000 + 883322385589864) * 1000000000000000 + 688947005674281) * 1000000000000000 + 909881285053994) * 1000000000000000 + 15885415677824)), (repeatRows 663 (((((((((((7547 * 1000000000000000 + 924849643082704) * 1000000000000000 + 483109161975049) * 1000000000000000 + 216126485037921) * 1000000000000000 + 35841593857967) * 1000000000000000 + 204892067277610) * 1000000000000000 + 76784796958427) * 1000000000000000 + 395585820880511) * 1000000000000000 + 114555650527679) * 1000000000000000 + 381477581143620) * 1000000000000000 + 873235370457513) * 1000000000000000 + 223163387838464))),
    ((repeatRows 663 (((((((((((((38272 * 1000000000000000 + 525828866437459) * 1000000000000000 + 897435422725167) * 1000000000000000 + 953771453166092) * 1000000000000000 + 170742994026832) * 1000000000000000 + 662055705439568) * 1000000000000000 + 584685109951323) * 1000000000000000 + 976138265742968) * 1000000000000000 + 805742554171022) * 1000000000000000 + 744453356939352) * 1000000000000000 + 402479562957813) * 1000000000000000 + 812838861834301) * 1000000000000000 + 108974133785275) * 1000000000000000 + 544972795314176)), (repeatRows 663 (((((((((((((38272 * 1000000000000000 + 525864510487788) * 1000000000000000 + 655081260942761) * 1000000000000000 + 485480292719028) * 1000000000000000 + 844712974082451) * 1000000000000000 + 408169019407215) * 1000000000000000 + 913005839843718) * 1000000000000000 + 901014829532809) * 1000000000000000 + 523358380471346) * 1000000000000000 + 436400284833445) * 1000000000000000 + 584733078112782) * 1000000000000000 + 548024338956030) * 1000000000000000 + 790573881933719) * 1000000000000000 + 986099617529856))),
    (0x0, 0x0)]
def g63C : List ColumnInfo := [(0,4,42,17,6), (0,8,21,34,6), (1,0,62,0,7), (1,4,42,16,5), (2,0,61,0,7), (2,8,21,32,5), (3,0,60,0,4), (4,0,59,0,7), (5,0,58,0,5), (6,0,57,0,5), (8,0,55,0,7), (12,0,51,0,5), (13,0,50,0,4), (14,0,49,0,4), (16,0,47,0,7), (16,4,42,1,5), (17,0,42,0,4), (17,4,42,0,4), (18,0,45,0,4), (20,0,43,0,5), (21,0,42,0,4), (24,0,39,0,4), (32,0,31,0,7), (32,8,21,2,5), (33,0,30,0,4), (34,0,21,0,4), (34,8,21,0,4), (36,0,27,0,4), (40,0,23,0,5), (42,0,21,0,4)]
def g63D5 (j : Nat) : Nat := if j = 0 then ((((((((579 * 1000000000000000 + 76724850717208) * 1000000000000000 + 45675117284592) * 1000000000000000 + 733486862294223) * 1000000000000000 + 698405248917024) * 1000000000000000 + 153042371569642) * 1000000000000000 + 396331841063306) * 1000000000000000 + 481758701048553) * 1000000000000000 + 904538427592961) else 0
def g63D6 (j : Nat) : Nat := if j = 0 then ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((165013648 * 1000000000000000 + 549017451181756) * 1000000000000000 + 804518255183377) * 1000000000000000 + 940254691112064) * 1000000000000000 + 129095253855828) * 1000000000000000 + 616543971313345) * 1000000000000000 + 258480951730452) * 1000000000000000 + 390038563561512) * 1000000000000000 + 785787560825755) * 1000000000000000 + 186883336556171) * 1000000000000000 + 258524186192136) * 1000000000000000 + 192223148080043) * 1000000000000000 + 104547301216876) * 1000000000000000 + 772650406758670) * 1000000000000000 + 318370341097274) * 1000000000000000 + 730170736381942) * 1000000000000000 + 703248861715934) * 1000000000000000 + 238200362113228) * 1000000000000000 + 444410640211288) * 1000000000000000 + 829070003935199) * 1000000000000000 + 484327595830114) * 1000000000000000 + 421675504596743) * 1000000000000000 + 330080096723954) * 1000000000000000 + 452268962283856) * 1000000000000000 + 67950231530542) * 1000000000000000 + 894344184220992) * 1000000000000000 + 55763935185510) * 1000000000000000 + 415605265991594) * 1000000000000000 + 584420445789510) * 1000000000000000 + 564784203599529) * 1000000000000000 + 48926811344859) * 1000000000000000 + 510149930664949) * 1000000000000000 + 800011610058289) * 1000000000000000 + 219849080031372) * 1000000000000000 + 926418377535345) * 1000000000000000 + 85456357263250) * 1000000000000000 + 618373991532889) * 1000000000000000 + 794411672066351) * 1000000000000000 + 805076896764516) * 1000000000000000 + 853273375071969) * 1000000000000000 + 515184405933703) * 1000000000000000 + 88339243200951) * 1000000000000000 + 875490393538538) * 1000000000000000 + 392906234013343) * 1000000000000000 + 751776338603862) * 1000000000000000 + 595153894540269) * 1000000000000000 + 548356189744980) * 1000000000000000 + 885336525339815) * 1000000000000000 + 685601969943516) * 1000000000000000 + 10545447311759) * 1000000000000000 + 684996696416250) * 1000000000000000 + 831204358004146) * 1000000000000000 + 852459329007947) * 1000000000000000 + 758855092942960) * 1000000000000000 + 571668332770049) * 1000000000000000 + 207018911023124) * 1000000000000000 + 790576795248304) * 1000000000000000 + 558944091490804) * 1000000000000000 + 285886786471410) * 1000000000000000 + 716207747216899) * 1000000000000000 + 477911009377451) * 1000000000000000 + 445209319345077) * 1000000000000000 + 499199167519554) * 1000000000000000 + 517990324878767) * 1000000000000000 + 641348289924955) * 1000000000000000 + 895220224506130) * 1000000000000000 + 59935394789188) * 1000000000000000 + 846666313379813) * 1000000000000000 + 828916929496067) * 1000000000000000 + 375165414092077) * 1000000000000000 + 389476055486721) else 0
def g63D7 (j : Nat) : Nat := if j = 0 then ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((4780312463 * 1000000000000000 + 496179245002682) * 1000000000000000 + 531090764783826) * 1000000000000000 + 987365264119719) * 1000000000000000 + 670612442964834) * 1000000000000000 + 703230511927493) * 1000000000000000 + 196084477344800) * 1000000000000000 + 167355978095146) * 1000000000000000 + 605022907183010) * 1000000000000000 + 13476781567736) * 1000000000000000 + 130727679192161) * 1000000000000000 + 920114512127487) * 1000000000000000 + 777521104799879) * 1000000000000000 + 492708453238095) * 1000000000000000 + 990792926825754) * 1000000000000000 + 618003239903799) * 1000000000000000 + 26307880400618) * 1000000000000000 + 225714965641981) * 1000000000000000 + 86159162465836) * 1000000000000000 + 927700298387157) * 1000000000000000 + 212277980392122) * 1000000000000000 + 871843181850731) * 1000000000000000 + 234594983236244) * 1000000000000000 + 427380083083263) * 1000000000000000 + 42020182326581) * 1000000000000000 + 529205529246860) * 1000000000000000 + 917606671260103) * 1000000000000000 + 90398277814988) * 1000000000000000 + 109206177226269) * 1000000000000000 + 353038476009716) * 1000000000000000 + 548376703352774) * 1000000000000000 + 620199700388998) * 1000000000000000 + 560938603151526) * 1000000000000000 + 856607652118032) * 1000000000000000 + 388831825441207) * 1000000000000000 + 821105169549076) * 1000000000000000 + 187603295251075) * 1000000000000000 + 62690545114547) * 1000000000000000 + 861021063055728) * 1000000000000000 + 271358959464589) * 1000000000000000 + 74597668312115) * 1000000000000000 + 32501164403102) * 1000000000000000 + 27738737148124) * 1000000000000000 + 969111973958102) * 1000000000000000 + 392126528633137) * 1000000000000000 + 538554693485696) * 1000000000000000 + 89577856484892) * 1000000000000000 + 511210835185154) * 1000000000000000 + 373891846041277) * 1000000000000000 + 321289732962711) * 1000000000000000 + 671755688784699) * 1000000000000000 + 90050783364200) * 1000000000000000 + 742222799604656) * 1000000000000000 + 114679273824376) * 1000000000000000 + 552933321284451) * 1000000000000000 + 296456247745457) * 1000000000000000 + 869493711026673) * 1000000000000000 + 987386274094659) * 1000000000000000 + 739010108567420) * 1000000000000000 + 96507576322621) * 1000000000000000 + 372406038908078) * 1000000000000000 + 775540406594335) * 1000000000000000 + 210853242024971) * 1000000000000000 + 507308399831663) * 1000000000000000 + 279113613115065) * 1000000000000000 + 270349130719916) * 1000000000000000 + 788455162917750) * 1000000000000000 + 57252025352767) * 1000000000000000 + 528511517637479) * 1000000000000000 + 83354039250808) * 1000000000000000 + 627893961804775) * 1000000000000000 + 145646259652309) * 1000000000000000 + 959821632839708) * 1000000000000000 + 837239482627867) * 1000000000000000 + 977390094934096) * 1000000000000000 + 915627011655959) * 1000000000000000 + 308206843316954) * 1000000000000000 + 871395164530573) * 1000000000000000 + 359035525922267) * 1000000000000000 + 216499594078955) * 1000000000000000 + 842820972482817) else 0
def g63D8 (j : Nat) : Nat := if j = 0 then ((((((((((((((((((((((((((16307 * 1000000000000000 + 377726855220671) * 1000000000000000 + 81510766557428) * 1000000000000000 + 634015145438126) * 1000000000000000 + 402282461781784) * 1000000000000000 + 922640317913179) * 1000000000000000 + 388079761838788) * 1000000000000000 + 226274935892448) * 1000000000000000 + 351071434750599) * 1000000000000000 + 567857828414634) * 1000000000000000 + 75678126633772) * 1000000000000000 + 257205644597918) * 1000000000000000 + 761015673873795) * 1000000000000000 + 838538017918939) * 1000000000000000 + 635798580864350) * 1000000000000000 + 849926252759363) * 1000000000000000 + 968547393330123) * 1000000000000000 + 984038734324420) * 1000000000000000 + 290455379241896) * 1000000000000000 + 826766753439867) * 1000000000000000 + 749123912189282) * 1000000000000000 + 908177647035821) * 1000000000000000 + 953138082908338) * 1000000000000000 + 89456939513500) * 1000000000000000 + 638861641803102) * 1000000000000000 + 66906733232305) * 1000000000000000 + 464098811149569) else 0
def g63D9 (j : Nat) : Nat := if j = 0 then 0x59ca390433f else 0
def g63L : Nat → Packing
  | 5 => (7, 4, 5, 0, 0, 6, 0, g63D5)
  | 6 => (47, 3, 5, 0, 0, 11, 0, g63D6)
  | 7 => (34, 2, 5, 0, 0, 12, 0, g63D7)
  | 8 => (11, 1, 5, 0, 0, 10, 0, g63D8)
  | 9 => (1, 0, 5, 0, 0, 1, 0, g63D9)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 6, tag => lookupShort 6 17 3 6 3 1 (fun j => if j=0 then ((193912 * 1000000000000000 + 414519861654499) * 1000000000000000 + 283010844151816) else 0) tag
  | 7, tag => lookupShort 31 92 4 9 6 1 (fun j => if j=0 then (((((((((((((((((((2 * 1000000000000000 + 308364523905443) * 1000000000000000 + 274147292073915) * 1000000000000000 + 627728886630708) * 1000000000000000 + 171267218169564) * 1000000000000000 + 19945269414996) * 1000000000000000 + 797400749173131) * 1000000000000000 + 328752167334816) * 1000000000000000 + 894320439757383) * 1000000000000000 + 767880590731236) * 1000000000000000 + 333760686878849) * 1000000000000000 + 880124458660697) * 1000000000000000 + 163319638245952) * 1000000000000000 + 665069837689008) * 1000000000000000 + 921744566635594) * 1000000000000000 + 987001705152398) * 1000000000000000 + 559623096662479) * 1000000000000000 + 66933866437999) * 1000000000000000 + 402883424242614) * 1000000000000000 + 760529299857824) else 0) tag
  | 8, tag => lookupShort 27 82 4 9 6 1 (fun j => if j=0 then ((((((((((((((((515500270532 * 1000000000000000 + 961219717361494) * 1000000000000000 + 558158376805968) * 1000000000000000 + 455818396587244) * 1000000000000000 + 159823422707234) * 1000000000000000 + 462680730992062) * 1000000000000000 + 466921382132706) * 1000000000000000 + 163917752038458) * 1000000000000000 + 884217366981144) * 1000000000000000 + 283754731681443) * 1000000000000000 + 635031523049075) * 1000000000000000 + 478903395162911) * 1000000000000000 + 680315879679466) * 1000000000000000 + 979378255797300) * 1000000000000000 + 221565835432581) * 1000000000000000 + 258450804111459) * 1000000000000000 + 943873813610502) else 0) tag
  | 9, tag => lookupShort 10 29 3 7 4 1 (fun j => if j=0 then ((((3606735367 * 1000000000000000 + 93832656907951) * 1000000000000000 + 257482566703552) * 1000000000000000 + 909423606516292) * 1000000000000000 + 922984819066368) else 0) tag
  | _, _ => none
def g63 : Forest := ⟨63, 9, fun i => (g63Y[i]?).getD (0,0), g63C, [[], [16, 50, 84]], g63L, g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5n0 : block g63 5 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5n2 : block g63 5 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5n4 : block g63 5 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5n6 : block g63 5 6 1 = true := by decide +kernel
theorem g63B5 : block g63 5 0 7 = true := (@block_merge g63 5 0 4 3 (@block_merge g63 5 0 2 2 g63P5n0 g63P5n2) (@block_merge g63 5 4 2 1 g63P5n4 g63P5n6))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n0 : block g63 6 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n2 : block g63 6 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n4 : block g63 6 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n6 : block g63 6 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n8 : block g63 6 8 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n10 : block g63 6 10 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n12 : block g63 6 12 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n14 : block g63 6 14 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n16 : block g63 6 16 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n18 : block g63 6 18 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n20 : block g63 6 20 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n22 : block g63 6 22 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n24 : block g63 6 24 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n26 : block g63 6 26 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n28 : block g63 6 28 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n30 : block g63 6 30 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n32 : block g63 6 32 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n34 : block g63 6 34 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n36 : block g63 6 36 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n38 : block g63 6 38 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n40 : block g63 6 40 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n42 : block g63 6 42 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n44 : block g63 6 44 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6n46 : block g63 6 46 1 = true := by decide +kernel
theorem g63B6 : block g63 6 0 47 = true := (@block_merge g63 6 0 24 23 (@block_merge g63 6 0 12 12 (@block_merge g63 6 0 6 6 (@block_merge g63 6 0 2 4 g63P6n0 (@block_merge g63 6 2 2 2 g63P6n2 g63P6n4)) (@block_merge g63 6 6 2 4 g63P6n6 (@block_merge g63 6 8 2 2 g63P6n8 g63P6n10))) (@block_merge g63 6 12 6 6 (@block_merge g63 6 12 2 4 g63P6n12 (@block_merge g63 6 14 2 2 g63P6n14 g63P6n16)) (@block_merge g63 6 18 2 4 g63P6n18 (@block_merge g63 6 20 2 2 g63P6n20 g63P6n22)))) (@block_merge g63 6 24 12 11 (@block_merge g63 6 24 6 6 (@block_merge g63 6 24 2 4 g63P6n24 (@block_merge g63 6 26 2 2 g63P6n26 g63P6n28)) (@block_merge g63 6 30 2 4 g63P6n30 (@block_merge g63 6 32 2 2 g63P6n32 g63P6n34))) (@block_merge g63 6 36 6 5 (@block_merge g63 6 36 2 4 g63P6n36 (@block_merge g63 6 38 2 2 g63P6n38 g63P6n40)) (@block_merge g63 6 42 2 3 g63P6n42 (@block_merge g63 6 44 2 1 g63P6n44 g63P6n46)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n0 : block g63 7 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n2 : block g63 7 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n4 : block g63 7 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n6 : block g63 7 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n8 : block g63 7 8 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n10 : block g63 7 10 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n12 : block g63 7 12 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n14 : block g63 7 14 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n16 : block g63 7 16 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n18 : block g63 7 18 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n20 : block g63 7 20 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n22 : block g63 7 22 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n24 : block g63 7 24 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n26 : block g63 7 26 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n28 : block g63 7 28 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n30 : block g63 7 30 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7n32 : block g63 7 32 2 = true := by decide +kernel
theorem g63B7 : block g63 7 0 34 = true := (@block_merge g63 7 0 16 18 (@block_merge g63 7 0 8 8 (@block_merge g63 7 0 4 4 (@block_merge g63 7 0 2 2 g63P7n0 g63P7n2) (@block_merge g63 7 4 2 2 g63P7n4 g63P7n6)) (@block_merge g63 7 8 4 4 (@block_merge g63 7 8 2 2 g63P7n8 g63P7n10) (@block_merge g63 7 12 2 2 g63P7n12 g63P7n14))) (@block_merge g63 7 16 8 10 (@block_merge g63 7 16 4 4 (@block_merge g63 7 16 2 2 g63P7n16 g63P7n18) (@block_merge g63 7 20 2 2 g63P7n20 g63P7n22)) (@block_merge g63 7 24 4 6 (@block_merge g63 7 24 2 2 g63P7n24 g63P7n26) (@block_merge g63 7 28 2 4 g63P7n28 (@block_merge g63 7 30 2 2 g63P7n30 g63P7n32)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8n0 : block g63 8 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8n2 : block g63 8 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8n4 : block g63 8 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8n6 : block g63 8 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8n8 : block g63 8 8 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8n10 : block g63 8 10 1 = true := by decide +kernel
theorem g63B8 : block g63 8 0 11 = true := (@block_merge g63 8 0 6 5 (@block_merge g63 8 0 2 4 g63P8n0 (@block_merge g63 8 2 2 2 g63P8n2 g63P8n4)) (@block_merge g63 8 6 2 3 g63P8n6 (@block_merge g63 8 8 2 1 g63P8n8 g63P8n10)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9n0 : block g63 9 0 1 = true := by decide +kernel
theorem g63B9 : block g63 9 0 1 = true := g63P9n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63T : checkedTables g63 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g63 0 0 0 = true)
  · exact (rfl : block g63 1 0 0 = true)
  · exact (rfl : block g63 2 0 0 = true)
  · exact (rfl : block g63 3 0 0 = true)
  · exact (rfl : block g63 4 0 0 = true)
  · exact g63B5
  · exact g63B6
  · exact g63B7
  · exact g63B8
  · exact g63B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63G : graphValid g63 (boundsBefore K124) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low63 : Lower true (varsX 63) (graphGoal 63) 10 := lower_forest (g:=g63) (i:=0) (hints:=4146) (before_sound K124 V124) g63G g63T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K63 := extendKnown K124 10 [(63,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V63 : Known true K63 := extend_ok (m:=63) V124 low63 (by decide +kernel)

def g95Y : Array (Bits × Bits) := #[((repeatRows 663 (((((((((((((25515 * 1000000000000000 + 17278744715100) * 1000000000000000 + 642179277361636) * 1000000000000000 + 499787512296194) * 1000000000000000 + 830649013324344) * 1000000000000000 + 541374334794626) * 1000000000000000 + 74683272289963) * 1000000000000000 + 234181916352337) * 1000000000000000 + 874809827990657) * 1000000000000000 + 792869154703068) * 1000000000000000 + 674328887631136) * 1000000000000000 + 918715735402554) * 1000000000000000 + 953203415928832) * 1000000000000000 + 816380093229787)), (repeatRows 663 ((((((((661 * 1000000000000000 + 55968790248305) * 1000000000000000 + 384092461303617) * 1000000000000000 + 553643330084297) * 1000000000000000 + 152797324330207) * 1000000000000000 + 445430660968772) * 1000000000000000 + 894988912900898) * 1000000000000000 + 283628353621633) * 1000000000000000 + 846716781297664))),
    ((repeatRows 663 (((((((((((((30618 * 1000000000000000 + 20677463163997) * 1000000000000000 + 625765682429972) * 1000000000000000 + 675913640326365) * 1000000000000000 + 937741286822109) * 1000000000000000 + 994861886213351) * 1000000000000000 + 173636388485126) * 1000000000000000 + 284546183491473) * 1000000000000000 + 178544396701293) * 1000000000000000 + 39920381320450) * 1000000000000000 + 249022607242863) * 1000000000000000 + 818423256190775) * 1000000000000000 + 716057697989611) * 1000000000000000 + 205629488771950)), (repeatRows 663 (((((((((((((38272 * 1000000000000000 + 525864510470792) * 1000000000000000 + 239311124403151) * 1000000000000000 + 343507326122737) * 1000000000000000 + 253275156291724) * 1000000000000000 + 168460479635626) * 1000000000000000 + 380948676709047) * 1000000000000000 + 624609954244750) * 1000000000000000 + 260691714870209) * 1000000000000000 + 819183240679233) * 1000000000000000 + 308986390897357) * 1000000000000000 + 687309667208610) * 1000000000000000 + 120676121923423) * 1000000000000000 + 954327117496320))),
    ((repeatRows 663 (((((((((((((36021 * 1000000000000000 + 200838949438960) * 1000000000000000 + 830585275781966) * 1000000000000000 + 736657975711960) * 1000000000000000 + 425159847841642) * 1000000000000000 + 433733455327731) * 1000000000000000 + 715633783331149) * 1000000000000000 + 838931684572783) * 1000000000000000 + 560504708366862) * 1000000000000000 + 214071779470369) * 1000000000000000 + 677013363824921) * 1000000000000000 + 783691104788026) * 1000000000000000 + 226841565876027) * 1000000000000000 + 560449416248435)), (repeatRows 663 (((((((((1488 * 1000000000000000 + 565707357402250) * 1000000000000000 + 789046368306034) * 1000000000000000 + 334440949474046) * 1000000000000000 + 957861537216073) * 1000000000000000 + 161910501465618) * 1000000000000000 + 163864833868900) * 1000000000000000 + 653205726466734) * 1000000000000000 + 691388332753619) * 1000000000000000 + 863622417121280))),
    ((repeatRows 663 (((((((((((((38123 * 1000000000000000 + 605556898713060) * 1000000000000000 + 653872386604289) * 1000000000000000 + 418590632485224) * 1000000000000000 + 606916560241549) * 1000000000000000 + 645125474158692) * 1000000000000000 + 7922049095450) * 1000000000000000 + 650095813556262) * 1000000000000000 + 684638689761013) * 1000000000000000 + 281268291701549) * 1000000000000000 + 187838648895547) * 1000000000000000 + 478215031935540) * 1000000000000000 + 175520303704627) * 1000000000000000 + 430136471339132)), (repeatRows 663 (((((((((((7547 * 1000000000000000 + 924849643079352) * 1000000000000000 + 531126676328751) * 1000000000000000 + 454034950292283) * 1000000000000000 + 194002069512085) * 1000000000000000 + 679260151400494) * 1000000000000000 + 30816217016786) * 1000000000000000 + 974103352360247) * 1000000000000000 + 80335512586243) * 1000000000000000 + 790500564600482) * 1000000000000000 + 143118245445930) * 1000000000000000 + 793826204516352))),
    ((repeatRows 663 (((((((((((((38271 * 1000000000000000 + 941907753340927) * 1000000000000000 + 778359100261904) * 1000000000000000 + 103815765075722) * 1000000000000000 + 766499938949596) * 1000000000000000 + 473619568853395) * 1000000000000000 + 269364801319260) * 1000000000000000 + 268737701888283) * 1000000000000000 + 60410180263253) * 1000000000000000 + 458402839805536) * 1000000000000000 + 883322385589864) * 1000000000000000 + 688947005674281) * 1000000000000000 + 909881285053994) * 1000000000000000 + 15885415677824)), (repeatRows 663 (((((((((((7547 * 1000000000000000 + 924849643082704) * 1000000000000000 + 483109161975049) * 1000000000000000 + 216126485037921) * 1000000000000000 + 35841593857967) * 1000000000000000 + 204892067277610) * 1000000000000000 + 76784796958427) * 1000000000000000 + 395585820880511) * 1000000000000000 + 114555650527679) * 1000000000000000 + 381477581143620) * 1000000000000000 + 873235370457513) * 1000000000000000 + 223163387838464))),
    (0x0, 0x0),
    ((repeatRows 663 (((((((((((((38272 * 1000000000000000 + 525828866437459) * 1000000000000000 + 897435422725167) * 1000000000000000 + 953771453166092) * 1000000000000000 + 170742994026832) * 1000000000000000 + 662055705439568) * 1000000000000000 + 584685109951323) * 1000000000000000 + 976138265742968) * 1000000000000000 + 805742554171022) * 1000000000000000 + 744453356939352) * 1000000000000000 + 402479562957813) * 1000000000000000 + 812838861834301) * 1000000000000000 + 108974133785275) * 1000000000000000 + 544972795314176)), (repeatRows 663 (((((((((((((38272 * 1000000000000000 + 525864510487788) * 1000000000000000 + 655081260942761) * 1000000000000000 + 485480292719028) * 1000000000000000 + 844712974082451) * 1000000000000000 + 408169019407215) * 1000000000000000 + 913005839843718) * 1000000000000000 + 901014829532809) * 1000000000000000 + 523358380471346) * 1000000000000000 + 436400284833445) * 1000000000000000 + 584733078112782) * 1000000000000000 + 548024338956030) * 1000000000000000 + 790573881933719) * 1000000000000000 + 986099617529856)))]
def g95C : List ColumnInfo := [(2,0,93,0,8)]
def g95D8 (j : Nat) : Nat := if j = 0 then 0xbf else 0
def g95L : Nat → Packing
  | 8 => (1, 0, 1, 0, 0, 1, 0, g95D8)
  | _ => emptyPacking
def g95I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g95 : Forest := ⟨95, 8, fun i => (g95Y[i]?).getD (0,0), g95C, [[], [49, 100], [32], [32, 49, 100]], g95L, g95I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P8n0 : block g95 8 0 1 = true := by decide +kernel
theorem g95B8 : block g95 8 0 1 = true := g95P8n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95T : checkedTables g95 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g95 0 0 0 = true)
  · exact (rfl : block g95 1 0 0 = true)
  · exact (rfl : block g95 2 0 0 = true)
  · exact (rfl : block g95 3 0 0 = true)
  · exact (rfl : block g95 4 0 0 = true)
  · exact (rfl : block g95 5 0 0 = true)
  · exact (rfl : block g95 6 0 0 = true)
  · exact (rfl : block g95 7 0 0 = true)
  · exact g95B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95G : graphValid g95 (boundsBefore K63) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low95 : Lower true (varsX 95) (graphGoal 95) 9 := lower_forest (g:=g95) (i:=0) (hints:=4146) (before_sound K63 V63) g95G g95T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K95 := extendKnown K63 9 [(95,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V95 : Known true K95 := extend_ok (m:=95) V63 low95 (by decide +kernel)

def g111Y : Array (Bits × Bits) := #[((repeatRows 663 (((((((((((((25515 * 1000000000000000 + 17278657693451) * 1000000000000000 + 899080117266959) * 1000000000000000 + 137853355227345) * 1000000000000000 + 480876753145080) * 1000000000000000 + 81436500351225) * 1000000000000000 + 757457193333606) * 1000000000000000 + 931497675003241) * 1000000000000000 + 129406394967321) * 1000000000000000 + 143992393852059) * 1000000000000000 + 892696969009460) * 1000000000000000 + 610852944371894) * 1000000000000000 + 875126597690570) * 1000000000000000 + 124268013967067)), (repeatRows 663 ((((((((661 * 1000000000000000 + 55968790248305) * 1000000000000000 + 384092461303617) * 1000000000000000 + 553643330084297) * 1000000000000000 + 152797324330207) * 1000000000000000 + 445430660968772) * 1000000000000000 + 894988912900898) * 1000000000000000 + 283628353621633) * 1000000000000000 + 846716781297664))),
    ((repeatRows 663 (((((((((((((30618 * 1000000000000000 + 20677358738019) * 1000000000000000 + 134046690316359) * 1000000000000000 + 841592651843746) * 1000000000000000 + 718014574606992) * 1000000000000000 + 642936484881270) * 1000000000000000 + 792965093737498) * 1000000000000000 + 721325093872557) * 1000000000000000 + 84060277073289) * 1000000000000000 + 61268268299239) * 1000000000000000 + 711064304896852) * 1000000000000000 + 248987906953983) * 1000000000000000 + 622365516103695) * 1000000000000000 + 975094993656686)), (repeatRows 663 (((((((((((((38272 * 1000000000000000 + 525864510470792) * 1000000000000000 + 239311124403151) * 1000000000000000 + 343507326122737) * 1000000000000000 + 253275156291724) * 1000000000000000 + 168460479635626) * 1000000000000000 + 380948676709047) * 1000000000000000 + 624609954244750) * 1000000000000000 + 260691714870209) * 1000000000000000 + 819183240679233) * 1000000000000000 + 308986390897357) * 1000000000000000 + 687309667208610) * 1000000000000000 + 120676121923423) * 1000000000000000 + 954327117496320))),
    ((repeatRows 663 (((((((((((((36021 * 1000000000000000 + 200838810204322) * 1000000000000000 + 841626619630482) * 1000000000000000 + 957563324401801) * 1000000000000000 + 465524231554819) * 1000000000000000 + 297832920218291) * 1000000000000000 + 208072057000979) * 1000000000000000 + 754636898414228) * 1000000000000000 + 767859215529523) * 1000000000000000 + 575868962108755) * 1000000000000000 + 626402294030239) * 1000000000000000 + 691110639138970) * 1000000000000000 + 101918656694807) * 1000000000000000 + 253070089428083)), (repeatRows 663 (((((((((((7547 * 1000000000000000 + 924849643079352) * 1000000000000000 + 531126676328751) * 1000000000000000 + 454034950291622) * 1000000000000000 + 138033279263486) * 1000000000000000 + 727344843367983) * 1000000000000000 + 731592783148041) * 1000000000000000 + 735245115827826) * 1000000000000000 + 499535601160477) * 1000000000000000 + 275844063338561) * 1000000000000000 + 343553848976525) * 1000000000000000 + 342508956254208))),
    ((repeatRows 663 (((((((((((((38123 * 1000000000000000 + 605557037947698) * 1000000000000000 + 642831042755773) * 1000000000000000 + 197685283795383) * 1000000000000000 + 566552176528372) * 1000000000000000 + 781026009268132) * 1000000000000000 + 515483775425620) * 1000000000000000 + 734390599714817) * 1000000000000000 + 477284182598351) * 1000000000000000 + 919471109063163) * 1000000000000000 + 238449718690229) * 1000000000000000 + 570795497584596) * 1000000000000000 + 300443212885847) * 1000000000000000 + 737515798159484)), (repeatRows 663 (((((((((1488 * 1000000000000000 + 565707357402911) * 1000000000000000 + 845015158554633) * 1000000000000000 + 286356257506557) * 1000000000000000 + 257084971084818) * 1000000000000000 + 400768737998038) * 1000000000000000 + 744664745294667) * 1000000000000000 + 167862227728655) * 1000000000000000 + 490952729223025) * 1000000000000000 + 314939665383424))),
    (0x0, 0x0),
    ((repeatRows 663 (((((((((((((38271 * 1000000000000000 + 941907753340927) * 1000000000000000 + 778359100261904) * 1000000000000000 + 103815765075722) * 1000000000000000 + 766499938949596) * 1000000000000000 + 473619568853395) * 1000000000000000 + 269364801319260) * 1000000000000000 + 268737701888283) * 1000000000000000 + 60410180263253) * 1000000000000000 + 458402839805536) * 1000000000000000 + 883322385589864) * 1000000000000000 + 688947005674281) * 1000000000000000 + 909881285053994) * 1000000000000000 + 15885415677824)), (repeatRows 663 (((((((((((7547 * 1000000000000000 + 924849643082704) * 1000000000000000 + 483109161975049) * 1000000000000000 + 216126485037921) * 1000000000000000 + 35841593857967) * 1000000000000000 + 204892067277610) * 1000000000000000 + 76784796958427) * 1000000000000000 + 395585820880511) * 1000000000000000 + 114555650527679) * 1000000000000000 + 381477581143620) * 1000000000000000 + 873235370457513) * 1000000000000000 + 223163387838464))),
    ((repeatRows 663 (((((((((((((38272 * 1000000000000000 + 525828866437459) * 1000000000000000 + 897435422725167) * 1000000000000000 + 953771453166092) * 1000000000000000 + 170742994026832) * 1000000000000000 + 662055705439568) * 1000000000000000 + 584685109951323) * 1000000000000000 + 976138265742968) * 1000000000000000 + 805742554171022) * 1000000000000000 + 744453356939352) * 1000000000000000 + 402479562957813) * 1000000000000000 + 812838861834301) * 1000000000000000 + 108974133785275) * 1000000000000000 + 544972795314176)), (repeatRows 663 (((((((((((((38272 * 1000000000000000 + 525864510487788) * 1000000000000000 + 655081260942761) * 1000000000000000 + 485480292719028) * 1000000000000000 + 844712974082451) * 1000000000000000 + 408169019407215) * 1000000000000000 + 913005839843718) * 1000000000000000 + 901014829532809) * 1000000000000000 + 523358380471346) * 1000000000000000 + 436400284833445) * 1000000000000000 + 584733078112782) * 1000000000000000 + 548024338956030) * 1000000000000000 + 790573881933719) * 1000000000000000 + 986099617529856)))]
def g111C : List ColumnInfo := [(0,2,69,40,6), (0,4,42,65,6), (1,0,110,0,7), (1,4,42,64,5), (2,0,109,0,7), (3,0,108,0,5), (4,0,107,0,7), (5,0,106,0,5), (6,0,105,0,5), (7,0,104,0,4), (8,0,103,0,7), (8,2,69,32,5), (9,0,102,0,4), (14,0,97,0,4), (32,0,79,0,7), (32,2,69,8,5), (33,0,78,0,4), (34,0,77,0,5), (36,0,75,0,4), (40,0,69,0,4), (40,2,69,0,4), (42,0,69,0,4), (64,0,47,0,7), (64,4,42,1,5), (65,0,42,0,4), (65,4,42,0,4), (66,0,45,0,4), (69,0,42,0,4), (72,0,39,0,4)]
def g111D5 (j : Nat) : Nat := if j = 0 then ((((((((2371868 * 1000000000000000 + 823209096205406) * 1000000000000000 + 34593984730983) * 1000000000000000 + 646525605248479) * 1000000000000000 + 4338324914906) * 1000000000000000 + 474687739166860) * 1000000000000000 + 149331755931928) * 1000000000000000 + 354630952650029) * 1000000000000000 + 650656338645251) else 0
def g111D6 (j : Nat) : Nat := if j = 0 then ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((257738 * 1000000000000000 + 69022506116951) * 1000000000000000 + 903893426474108) * 1000000000000000 + 60384699696981) * 1000000000000000 + 829432108987459) * 1000000000000000 + 862637971177774) * 1000000000000000 + 390263892211594) * 1000000000000000 + 623689676525851) * 1000000000000000 + 657284251832715) * 1000000000000000 + 647317764438767) * 1000000000000000 + 130816175377244) * 1000000000000000 + 355413687502677) * 1000000000000000 + 878825807501666) * 1000000000000000 + 408666349532638) * 1000000000000000 + 582631328970248) * 1000000000000000 + 887681333332280) * 1000000000000000 + 593515508743508) * 1000000000000000 + 858301282486347) * 1000000000000000 + 101741304014515) * 1000000000000000 + 642300315580244) * 1000000000000000 + 740868547169789) * 1000000000000000 + 349313336665177) * 1000000000000000 + 237048439316071) * 1000000000000000 + 139749233590300) * 1000000000000000 + 443818186860056) * 1000000000000000 + 204581009687460) * 1000000000000000 + 443359212443256) * 1000000000000000 + 937721400133723) * 1000000000000000 + 285142831876528) * 1000000000000000 + 611895352636270) * 1000000000000000 + 268512535019515) * 1000000000000000 + 726018645035148) * 1000000000000000 + 834930286458875) * 1000000000000000 + 629438158300476) * 1000000000000000 + 466318510879836) * 1000000000000000 + 942728063290596) * 1000000000000000 + 169983533347052) * 1000000000000000 + 876323402787202) * 1000000000000000 + 194334870650725) * 1000000000000000 + 406128428531364) * 1000000000000000 + 252286012290443) * 1000000000000000 + 18104055129400) * 1000000000000000 + 73185826371403) * 1000000000000000 + 247733782254337) * 1000000000000000 + 160102643345992) * 1000000000000000 + 13878312942613) * 1000000000000000 + 67261718825158) * 1000000000000000 + 592212792395521) * 1000000000000000 + 521294784774628) * 1000000000000000 + 810148330598756) * 1000000000000000 + 381236949711120) * 1000000000000000 + 896552156770537) * 1000000000000000 + 468121093391698) * 1000000000000000 + 432291654313679) * 1000000000000000 + 464585928008937) * 1000000000000000 + 953450669898948) * 1000000000000000 + 658661855460421) * 1000000000000000 + 502258282400525) * 1000000000000000 + 317839419025238) * 1000000000000000 + 784812995005079) * 1000000000000000 + 482606850661119) * 1000000000000000 + 520314460270071) * 1000000000000000 + 287178152043167) * 1000000000000000 + 224456981575564) * 1000000000000000 + 857671862876414) * 1000000000000000 + 22265384050298) * 1000000000000000 + 566765498488385) * 1000000000000000 + 921528532989447) * 1000000000000000 + 738488517467259) * 1000000000000000 + 392200770595544) * 1000000000000000 + 420656763687170) else 0
def g111D7 (j : Nat) : Nat := if j = 0 then ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((5436672645 * 1000000000000000 + 691376331451264) * 1000000000000000 + 914763674699514) * 1000000000000000 + 70854519152864) * 1000000000000000 + 813364750383153) * 1000000000000000 + 499455184770520) * 1000000000000000 + 962862802315105) * 1000000000000000 + 436219544097559) * 1000000000000000 + 300410696678869) * 1000000000000000 + 294019723280535) * 1000000000000000 + 981216154496685) * 1000000000000000 + 171822977136604) * 1000000000000000 + 544463795164290) * 1000000000000000 + 97219726357338) * 1000000000000000 + 1752970474791) * 1000000000000000 + 185126627372521) * 1000000000000000 + 895587799000454) * 1000000000000000 + 600470491917489) * 1000000000000000 + 821865817736543) * 1000000000000000 + 462751204689940) * 1000000000000000 + 927496253188855) * 1000000000000000 + 753829209173842) * 1000000000000000 + 316619114512238) * 1000000000000000 + 424518432099070) * 1000000000000000 + 679250497801046) * 1000000000000000 + 220599417107289) * 1000000000000000 + 688827112634944) * 1000000000000000 + 298175546993628) * 1000000000000000 + 718780364005998) * 1000000000000000 + 959250152599808) * 1000000000000000 + 302828553967545) * 1000000000000000 + 827879239725680) * 1000000000000000 + 516937170169814) * 1000000000000000 + 166189373545009) * 1000000000000000 + 54227880134424) * 1000000000000000 + 724419608091594) * 1000000000000000 + 160829411332949) * 1000000000000000 + 852886434114620) * 1000000000000000 + 742071265418166) * 1000000000000000 + 147177738531566) * 1000000000000000 + 231063532311205) * 1000000000000000 + 115659836903187) * 1000000000000000 + 532678164505188) * 1000000000000000 + 512738142529625) * 1000000000000000 + 198450747537799) * 1000000000000000 + 476327060108255) * 1000000000000000 + 184563239813664) * 1000000000000000 + 974741915806746) * 1000000000000000 + 557768268023217) * 1000000000000000 + 161857120184548) * 1000000000000000 + 554348189655406) * 1000000000000000 + 345584346645565) * 1000000000000000 + 681779410012416) * 1000000000000000 + 675936454804506) * 1000000000000000 + 541898552384025) * 1000000000000000 + 927851702086131) * 1000000000000000 + 479227599696822) * 1000000000000000 + 692784530482660) * 1000000000000000 + 452082986908367) * 1000000000000000 + 846539531292030) * 1000000000000000 + 831312163158067) * 1000000000000000 + 366330098694665) * 1000000000000000 + 28382919480338) * 1000000000000000 + 859847664443494) * 1000000000000000 + 728186986918680) * 1000000000000000 + 797672043191812) * 1000000000000000 + 320981847062999) * 1000000000000000 + 1332730062798) * 1000000000000000 + 676519751250117) * 1000000000000000 + 547403176083051) * 1000000000000000 + 269792714792283) * 1000000000000000 + 97935746167997) * 1000000000000000 + 358016357242410) * 1000000000000000 + 54755658816374) * 1000000000000000 + 730906342715742) * 1000000000000000 + 619693599001592) * 1000000000000000 + 889752494497740) * 1000000000000000 + 650941509130536) * 1000000000000000 + 275657070506459) * 1000000000000000 + 61871107401341) * 1000000000000000 + 349209631412482) else 0
def g111D8 (j : Nat) : Nat := if j = 0 then ((((((((((((((((((((((((((16307 * 1000000000000000 + 377726844897862) * 1000000000000000 + 355723641399527) * 1000000000000000 + 94614503642183) * 1000000000000000 + 363422729677274) * 1000000000000000 + 86535127392170) * 1000000000000000 + 209359231204141) * 1000000000000000 + 154560233320348) * 1000000000000000 + 883558069543612) * 1000000000000000 + 739521285352520) * 1000000000000000 + 550350847900308) * 1000000000000000 + 675533920189423) * 1000000000000000 + 806996976404504) * 1000000000000000 + 244869205257227) * 1000000000000000 + 869105869779139) * 1000000000000000 + 16635382022441) * 1000000000000000 + 431440326365020) * 1000000000000000 + 405082983283806) * 1000000000000000 + 827948976336332) * 1000000000000000 + 682896662519385) * 1000000000000000 + 561909194634113) * 1000000000000000 + 449650438097348) * 1000000000000000 + 604822681091927) * 1000000000000000 + 793185364616354) * 1000000000000000 + 109072792615970) * 1000000000000000 + 955400327403333) * 1000000000000000 + 786572710870273) else 0
def g111D9 (j : Nat) : Nat := if j = 0 then 0x59ca310433f else 0
def g111L : Nat → Packing
  | 5 => (7, 4, 5, 0, 0, 6, 0, g111D5)
  | 6 => (47, 3, 5, 0, 0, 11, 0, g111D6)
  | 7 => (34, 2, 5, 0, 0, 12, 0, g111D7)
  | 8 => (11, 1, 5, 0, 0, 10, 0, g111D8)
  | 9 => (1, 0, 5, 0, 0, 1, 0, g111D9)
  | _ => emptyPacking
def g111I : Nat → Nat → Option (Nat × Nat)
  | 6, tag => lookupShort 5 15 3 6 3 1 (fun j => if j=0 then ((11 * 1000000000000000 + 364388704362962) * 1000000000000000 + 818156747915360) else 0) tag
  | 7, tag => lookupShort 31 93 4 9 6 1 (fun j => if j=0 then ((((((((((((((((((60845782994617 * 1000000000000000 + 2358420401411) * 1000000000000000 + 597555902925534) * 1000000000000000 + 334928333340425) * 1000000000000000 + 910777456742580) * 1000000000000000 + 627795574551517) * 1000000000000000 + 651404955582305) * 1000000000000000 + 15118549774572) * 1000000000000000 + 366972232380948) * 1000000000000000 + 590885335927752) * 1000000000000000 + 543515732335085) * 1000000000000000 + 532121315998738) * 1000000000000000 + 206459547865778) * 1000000000000000 + 232384067176492) * 1000000000000000 + 307980634139904) * 1000000000000000 + 956360860502379) * 1000000000000000 + 916628136054563) * 1000000000000000 + 362971646477843) * 1000000000000000 + 919192765509632) else 0) tag
  | 8, tag => lookupShort 27 80 3 9 6 1 (fun j => if j=0 then ((((((((((((((((5 * 1000000000000000 + 831931921517810) * 1000000000000000 + 780506583680712) * 1000000000000000 + 342103599249692) * 1000000000000000 + 348841570267778) * 1000000000000000 + 362112874579703) * 1000000000000000 + 946055159671959) * 1000000000000000 + 860603557259990) * 1000000000000000 + 435216191174358) * 1000000000000000 + 717722511317743) * 1000000000000000 + 905351482810232) * 1000000000000000 + 996836642319272) * 1000000000000000 + 67802431829671) * 1000000000000000 + 719986692077289) * 1000000000000000 + 736104269570187) * 1000000000000000 + 234439728343197) * 1000000000000000 + 517702223630338) else 0) tag
  | 9, tag => lookupShort 10 29 2 7 4 1 (fun j => if j=0 then ((((73455 * 1000000000000000 + 625699504614064) * 1000000000000000 + 492984835379694) * 1000000000000000 + 869314118740284) * 1000000000000000 + 922208372990979) else 0) tag
  | _, _ => none
def g111 : Forest := ⟨111, 9, fun i => (g111Y[i]?).getD (0,0), g111C, [[], [48, 33, 101]], g111L, g111I⟩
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
theorem g111P5n6 : block g111 5 6 1 = true := by decide +kernel
theorem g111B5 : block g111 5 0 7 = true := (@block_merge g111 5 0 4 3 (@block_merge g111 5 0 2 2 g111P5n0 g111P5n2) (@block_merge g111 5 4 2 1 g111P5n4 g111P5n6))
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
theorem g111P6n46 : block g111 6 46 1 = true := by decide +kernel
theorem g111B6 : block g111 6 0 47 = true := (@block_merge g111 6 0 24 23 (@block_merge g111 6 0 12 12 (@block_merge g111 6 0 6 6 (@block_merge g111 6 0 2 4 g111P6n0 (@block_merge g111 6 2 2 2 g111P6n2 g111P6n4)) (@block_merge g111 6 6 2 4 g111P6n6 (@block_merge g111 6 8 2 2 g111P6n8 g111P6n10))) (@block_merge g111 6 12 6 6 (@block_merge g111 6 12 2 4 g111P6n12 (@block_merge g111 6 14 2 2 g111P6n14 g111P6n16)) (@block_merge g111 6 18 2 4 g111P6n18 (@block_merge g111 6 20 2 2 g111P6n20 g111P6n22)))) (@block_merge g111 6 24 12 11 (@block_merge g111 6 24 6 6 (@block_merge g111 6 24 2 4 g111P6n24 (@block_merge g111 6 26 2 2 g111P6n26 g111P6n28)) (@block_merge g111 6 30 2 4 g111P6n30 (@block_merge g111 6 32 2 2 g111P6n32 g111P6n34))) (@block_merge g111 6 36 6 5 (@block_merge g111 6 36 2 4 g111P6n36 (@block_merge g111 6 38 2 2 g111P6n38 g111P6n40)) (@block_merge g111 6 42 2 3 g111P6n42 (@block_merge g111 6 44 2 1 g111P6n44 g111P6n46)))))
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
theorem g111B7 : block g111 7 0 34 = true := (@block_merge g111 7 0 16 18 (@block_merge g111 7 0 8 8 (@block_merge g111 7 0 4 4 (@block_merge g111 7 0 2 2 g111P7n0 g111P7n2) (@block_merge g111 7 4 2 2 g111P7n4 g111P7n6)) (@block_merge g111 7 8 4 4 (@block_merge g111 7 8 2 2 g111P7n8 g111P7n10) (@block_merge g111 7 12 2 2 g111P7n12 g111P7n14))) (@block_merge g111 7 16 8 10 (@block_merge g111 7 16 4 4 (@block_merge g111 7 16 2 2 g111P7n16 g111P7n18) (@block_merge g111 7 20 2 2 g111P7n20 g111P7n22)) (@block_merge g111 7 24 4 6 (@block_merge g111 7 24 2 2 g111P7n24 g111P7n26) (@block_merge g111 7 28 2 4 g111P7n28 (@block_merge g111 7 30 2 2 g111P7n30 g111P7n32)))))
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
theorem g111P8n10 : block g111 8 10 1 = true := by decide +kernel
theorem g111B8 : block g111 8 0 11 = true := (@block_merge g111 8 0 6 5 (@block_merge g111 8 0 2 4 g111P8n0 (@block_merge g111 8 2 2 2 g111P8n2 g111P8n4)) (@block_merge g111 8 6 2 3 g111P8n6 (@block_merge g111 8 8 2 1 g111P8n8 g111P8n10)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P9n0 : block g111 9 0 1 = true := by decide +kernel
theorem g111B9 : block g111 9 0 1 = true := g111P9n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111T : checkedTables g111 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g111 0 0 0 = true)
  · exact (rfl : block g111 1 0 0 = true)
  · exact (rfl : block g111 2 0 0 = true)
  · exact (rfl : block g111 3 0 0 = true)
  · exact (rfl : block g111 4 0 0 = true)
  · exact g111B5
  · exact g111B6
  · exact g111B7
  · exact g111B8
  · exact g111B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111G : graphValid g111 (boundsBefore K95) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low111 : Lower true (varsX 111) (graphGoal 111) 10 := lower_forest (g:=g111) (i:=0) (hints:=4146) (before_sound K95 V95) g111G g111T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K111 := extendKnown K95 10 [(111,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V111 : Known true K111 := extend_ok (m:=111) V95 low111 (by decide +kernel)

def g119Y : Array (Bits × Bits) := #[((repeatRows 583 (((((((((((21105527621 * 1000000000000000 + 861075248112900) * 1000000000000000 + 20415711652685) * 1000000000000000 + 516486416688414) * 1000000000000000 + 825626712282064) * 1000000000000000 + 523485709777092) * 1000000000000000 + 942356097470011) * 1000000000000000 + 827103808723651) * 1000000000000000 + 613198670661543) * 1000000000000000 + 673266531267835) * 1000000000000000 + 1724609191783) * 1000000000000000 + 353243351210839)), (repeatRows 583 ((((6582 * 1000000000000000 + 18229284823437) * 1000000000000000 + 869058064778024) * 1000000000000000 + 47726941711065) * 1000000000000000 + 498215178567680))),
    ((repeatRows 583 (((((((((((25326633099 * 1000000000000000 + 58754363823964) * 1000000000000000 + 705058346224158) * 1000000000000000 + 487349162642783) * 1000000000000000 + 929230557568036) * 1000000000000000 + 95262949034829) * 1000000000000000 + 758816059258537) * 1000000000000000 + 813983756738109) * 1000000000000000 + 135714391873026) * 1000000000000000 + 896479334607856) * 1000000000000000 + 736718018740057) * 1000000000000000 + 364199652093338)), (repeatRows 583 (((((((((((31658291388 * 1000000000000000 + 557376844967920) * 1000000000000000 + 703642666253763) * 1000000000000000 + 603555281788267) * 1000000000000000 + 49197506518475) * 1000000000000000 + 203670788428799) * 1000000000000000 + 148416466672385) * 1000000000000000 + 123702960367887) * 1000000000000000 + 487622354257076) * 1000000000000000 + 56329127870520) * 1000000000000000 + 474556465188401) * 1000000000000000 + 259666659606528))),
    ((repeatRows 583 (((((((((((29796038974 * 1000000000000000 + 742730025359118) * 1000000000000000 + 1879231127763) * 1000000000000000 + 16546258473598) * 1000000000000000 + 414064819292730) * 1000000000000000 + 772671273533827) * 1000000000000000 + 449773382383978) * 1000000000000000 + 454225357358962) * 1000000000000000 + 923375058195633) * 1000000000000000 + 897089583088707) * 1000000000000000 + 503651998489556) * 1000000000000000 + 29964285407715)), (repeatRows 583 (((((((((390218568 * 1000000000000000 + 789498985599735) * 1000000000000000 + 683086413607305) * 1000000000000000 + 853140597972524) * 1000000000000000 + 422045544726636) * 1000000000000000 + 235740269636858) * 1000000000000000 + 212775265801130) * 1000000000000000 + 967988301185548) * 1000000000000000 + 455090695023291) * 1000000000000000 + 166512962863104))),
    (0x0, 0x0),
    ((repeatRows 583 (((((((((((31535107397 * 1000000000000000 + 400691097526909) * 1000000000000000 + 208400081287696) * 1000000000000000 + 691671224885308) * 1000000000000000 + 620040631249392) * 1000000000000000 + 231305675752760) * 1000000000000000 + 46539634644792) * 1000000000000000 + 640575681024453) * 1000000000000000 + 937573371306235) * 1000000000000000 + 334000453787210) * 1000000000000000 + 319147645843185) * 1000000000000000 + 519972944151036)), (repeatRows 583 (((((((4809815 * 1000000000000000 + 209520809916720) * 1000000000000000 + 897281997041633) * 1000000000000000 + 309971317776210) * 1000000000000000 + 444532401320534) * 1000000000000000 + 771596674316136) * 1000000000000000 + 658724103531868) * 1000000000000000 + 798068881096704))),
    ((repeatRows 583 (((((((((((31657808350 * 1000000000000000 + 849288595574484) * 1000000000000000 + 335706104658518) * 1000000000000000 + 1243469003428) * 1000000000000000 + 322138323992512) * 1000000000000000 + 812851791311246) * 1000000000000000 + 228315061972874) * 1000000000000000 + 548951515281514) * 1000000000000000 + 106876716487958) * 1000000000000000 + 10452885231271) * 1000000000000000 + 764930746347655) * 1000000000000000 + 701912610668032)), (repeatRows 583 (((((((((390218568 * 1000000000000000 + 789499028922699) * 1000000000000000 + 653724140978403) * 1000000000000000 + 365247022670676) * 1000000000000000 + 201132395390939) * 1000000000000000 + 401954610538275) * 1000000000000000 + 943054351026798) * 1000000000000000 + 430894931672083) * 1000000000000000 + 614206382304953) * 1000000000000000 + 607226260455424))),
    ((repeatRows 583 (((((((((((31658291359 * 1000000000000000 + 73302430602429) * 1000000000000000 + 589609651553685) * 1000000000000000 + 727170860396748) * 1000000000000000 + 987091356461951) * 1000000000000000 + 212323481595694) * 1000000000000000 + 545560752526053) * 1000000000000000 + 82796216479159) * 1000000000000000 + 889422124731403) * 1000000000000000 + 203571143874963) * 1000000000000000 + 220882172849337) * 1000000000000000 + 445003944787968)), (repeatRows 583 (((((((((((31658291388 * 1000000000000000 + 557380359744322) * 1000000000000000 + 690514450105928) * 1000000000000000 + 23185926192809) * 1000000000000000 + 346347034102626) * 1000000000000000 + 238868245876406) * 1000000000000000 + 641941219156587) * 1000000000000000 + 201149471827550) * 1000000000000000 + 797174091787894) * 1000000000000000 + 869176509455732) * 1000000000000000 + 25180394496365) * 1000000000000000 + 755799370203136)))]
def g119C : List ColumnInfo := [(0,2,69,48,6), (1,0,118,0,7), (2,0,117,0,8), (3,0,116,0,5), (4,0,115,0,8), (16,0,103,0,7), (16,2,69,32,5), (17,0,102,0,4), (32,0,87,0,8), (64,0,55,0,7), (65,0,54,0,5), (66,0,53,0,5), (80,0,39,0,4)]
def g119D5 (j : Nat) : Nat := if j = 0 then 0x2f88a17540d01 else 0
def g119D6 (j : Nat) : Nat := if j = 0 then ((((((((((((1 * 1000000000000000 + 44278642843640) * 1000000000000000 + 257752830416548) * 1000000000000000 + 721195246024360) * 1000000000000000 + 611801493363180) * 1000000000000000 + 150828074466602) * 1000000000000000 + 750610688292407) * 1000000000000000 + 814425084138592) * 1000000000000000 + 468240718400295) * 1000000000000000 + 713527262212881) * 1000000000000000 + 995681502041827) * 1000000000000000 + 147834290585575) * 1000000000000000 + 876812971707649) else 0
def g119D7 (j : Nat) : Nat := if j = 0 then (((((((((((((((((((61 * 1000000000000000 + 567215730998231) * 1000000000000000 + 538855838366732) * 1000000000000000 + 840993390090120) * 1000000000000000 + 2413178482009) * 1000000000000000 + 989999202125403) * 1000000000000000 + 8232878128211) * 1000000000000000 + 317715742962274) * 1000000000000000 + 792631284786934) * 1000000000000000 + 496642232294271) * 1000000000000000 + 842847768522500) * 1000000000000000 + 917771248514430) * 1000000000000000 + 578000607618341) * 1000000000000000 + 699792790556998) * 1000000000000000 + 584035253763288) * 1000000000000000 + 127848026057858) * 1000000000000000 + 744026417683828) * 1000000000000000 + 221033739077598) * 1000000000000000 + 55461131200087) * 1000000000000000 + 66821794204929) else 0
def g119D8 (j : Nat) : Nat := if j = 0 then ((((568977309479 * 1000000000000000 + 241183781109350) * 1000000000000000 + 808272164190660) * 1000000000000000 + 966476261850336) * 1000000000000000 + 109256021374209) else 0
def g119D9 (j : Nat) : Nat := if j = 0 then 0x130a84233f else 0
def g119L : Nat → Packing
  | 5 => (1, 4, 4, 0, 0, 1, 0, g119D5)
  | 6 => (7, 3, 4, 0, 0, 9, 0, g119D6)
  | 7 => (9, 2, 4, 0, 0, 10, 0, g119D7)
  | 8 => (3, 1, 4, 0, 0, 7, 0, g119D8)
  | 9 => (1, 0, 4, 0, 0, 1, 0, g119D9)
  | _ => emptyPacking
def g119I : Nat → Nat → Option (Nat × Nat)
  | 6, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x8 else 0) tag
  | 7, tag => lookupShort 4 13 1 6 3 1 (fun j => if j=0 then 0x485000009016d13c214 else 0) tag
  | 8, tag => lookupShort 6 17 3 7 4 1 (fun j => if j=0 then ((43625629464 * 1000000000000000 + 442288074456874) * 1000000000000000 + 149779559956616) else 0) tag
  | 9, tag => lookupShort 3 8 1 5 2 1 (fun j => if j=0 then 0x8a1e001000 else 0) tag
  | _, _ => none
def g119 : Forest := ⟨119, 9, fun i => (g119Y[i]?).getD (0,0), g119C, [[], [96]], g119L, g119I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P5n0 : block g119 5 0 1 = true := by decide +kernel
theorem g119B5 : block g119 5 0 1 = true := g119P5n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P6n0 : block g119 6 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P6n2 : block g119 6 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P6n4 : block g119 6 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P6n6 : block g119 6 6 1 = true := by decide +kernel
theorem g119B6 : block g119 6 0 7 = true := (@block_merge g119 6 0 4 3 (@block_merge g119 6 0 2 2 g119P6n0 g119P6n2) (@block_merge g119 6 4 2 1 g119P6n4 g119P6n6))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P7n0 : block g119 7 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P7n2 : block g119 7 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P7n4 : block g119 7 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P7n6 : block g119 7 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P7n8 : block g119 7 8 1 = true := by decide +kernel
theorem g119B7 : block g119 7 0 9 = true := (@block_merge g119 7 0 4 5 (@block_merge g119 7 0 2 2 g119P7n0 g119P7n2) (@block_merge g119 7 4 2 3 g119P7n4 (@block_merge g119 7 6 2 1 g119P7n6 g119P7n8)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P8n0 : block g119 8 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P8n2 : block g119 8 2 1 = true := by decide +kernel
theorem g119B8 : block g119 8 0 3 = true := (@block_merge g119 8 0 2 1 g119P8n0 g119P8n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P9n0 : block g119 9 0 1 = true := by decide +kernel
theorem g119B9 : block g119 9 0 1 = true := g119P9n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119T : checkedTables g119 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g119 0 0 0 = true)
  · exact (rfl : block g119 1 0 0 = true)
  · exact (rfl : block g119 2 0 0 = true)
  · exact (rfl : block g119 3 0 0 = true)
  · exact (rfl : block g119 4 0 0 = true)
  · exact g119B5
  · exact g119B6
  · exact g119B7
  · exact g119B8
  · exact g119B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119G : graphValid g119 (boundsBefore K111) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low119 : Lower true (varsX 119) (graphGoal 119) 10 := lower_forest (g:=g119) (i:=0) (hints:=66) (before_sound K111 V111) g119G g119T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K119 := extendKnown K111 10 [(119,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V119 : Known true K119 := extend_ok (m:=119) V111 low119 (by decide +kernel)

def g123Y : Array (Bits × Bits) := #[((repeatRows 583 (((((((((((21105527621 * 1000000000000000 + 856010455317636) * 1000000000000000 + 937050570768505) * 1000000000000000 + 492464046131480) * 1000000000000000 + 911190298235541) * 1000000000000000 + 538718454444609) * 1000000000000000 + 678486495532554) * 1000000000000000 + 616419245487915) * 1000000000000000 + 411053522200203) * 1000000000000000 + 203293948077590) * 1000000000000000 + 169511711057449) * 1000000000000000 + 489822683321782)), (repeatRows 583 ((((((533996 * 1000000000000000 + 758980227461313) * 1000000000000000 + 205737036502553) * 1000000000000000 + 800561090964392) * 1000000000000000 + 240670593031171) * 1000000000000000 + 633870184588190) * 1000000000000000 + 952433324654592))),
    ((repeatRows 583 (((((((((((25326633099 * 1000000000000000 + 52684344977733) * 1000000000000000 + 376139818599606) * 1000000000000000 + 855505558234855) * 1000000000000000 + 497425084245103) * 1000000000000000 + 968480818598189) * 1000000000000000 + 511277681364028) * 1000000000000000 + 27132791638791) * 1000000000000000 + 702609137610199) * 1000000000000000 + 4985475364586) * 1000000000000000 + 212615537769901) * 1000000000000000 + 512619156989659)), (repeatRows 583 (((((((((((31658291388 * 1000000000000000 + 557376844967920) * 1000000000000000 + 703642666253763) * 1000000000000000 + 603555281788267) * 1000000000000000 + 49197506518475) * 1000000000000000 + 203670787894802) * 1000000000000000 + 389436239211071) * 1000000000000000 + 917965923871915) * 1000000000000000 + 705290548116121) * 1000000000000000 + 684716599617372) * 1000000000000000 + 888413222311275) * 1000000000000000 + 805448513519616))),
    (0x0, 0x0),
    ((repeatRows 583 (((((((((((29796038974 * 1000000000000000 + 749028504671478) * 1000000000000000 + 477514437556944) * 1000000000000000 + 559258325120389) * 1000000000000000 + 236181442451210) * 1000000000000000 + 431729511948685) * 1000000000000000 + 193600118450545) * 1000000000000000 + 644750504700003) * 1000000000000000 + 363516700140618) * 1000000000000000 + 20747368707665) * 1000000000000000 + 685002111922398) * 1000000000000000 + 697035650332899)), (repeatRows 583 ((((((((43322963 * 1000000000000000 + 970637727371097) * 1000000000000000 + 512106425766145) * 1000000000000000 + 297047305705500) * 1000000000000000 + 677067425664310) * 1000000000000000 + 995172776755656) * 1000000000000000 + 608126690831642) * 1000000000000000 + 229116690676868) * 1000000000000000 + 813287552188416))),
    ((repeatRows 583 (((((((((((31535107397 * 1000000000000000 + 399791314768000) * 1000000000000000 + 569023623226385) * 1000000000000000 + 42712358221481) * 1000000000000000 + 359738256512466) * 1000000000000000 + 565725927407780) * 1000000000000000 + 368850100920997) * 1000000000000000 + 327643517118591) * 1000000000000000 + 17553136742666) * 1000000000000000 + 173477912984502) * 1000000000000000 + 7526201067065) * 1000000000000000 + 138962749161724)), (repeatRows 583 ((((((((43322963 * 1000000000000000 + 970637732180912) * 1000000000000000 + 721627235148869) * 1000000000000000 + 435349075226535) * 1000000000000000 + 231612201059074) * 1000000000000000 + 807258332311196) * 1000000000000000 + 807113334975225) * 1000000000000000 + 352840292511134) * 1000000000000000 + 425069305987072))),
    ((repeatRows 583 (((((((((((31657808350 * 1000000000000000 + 850188378333392) * 1000000000000000 + 975082562719829) * 1000000000000000 + 650202335667255) * 1000000000000000 + 582440698729438) * 1000000000000000 + 478431539656225) * 1000000000000000 + 906004595696669) * 1000000000000000 + 861883679187377) * 1000000000000000 + 26896951051527) * 1000000000000000 + 170975426033980) * 1000000000000000 + 76552191123776) * 1000000000000000 + 82922805657344)), (repeatRows 583 (((((((((390218568 * 1000000000000000 + 789498985599735) * 1000000000000000 + 683086413607305) * 1000000000000000 + 853140597438527) * 1000000000000000 + 663065317206037) * 1000000000000000 + 480313727255411) * 1000000000000000 + 580328420036136) * 1000000000000000 + 395378271012994) * 1000000000000000 + 920090193325687) * 1000000000000000 + 980225835565056))),
    ((repeatRows 583 (((((((((((31658291359 * 1000000000000000 + 73302430602429) * 1000000000000000 + 589609651553685) * 1000000000000000 + 727170860396748) * 1000000000000000 + 987091356461951) * 1000000000000000 + 212323481595694) * 1000000000000000 + 545560752526053) * 1000000000000000 + 82796216479159) * 1000000000000000 + 889422124731403) * 1000000000000000 + 203571143874963) * 1000000000000000 + 220882172849337) * 1000000000000000 + 445003944787968)), (repeatRows 583 (((((((((((31658291388 * 1000000000000000 + 557380359744322) * 1000000000000000 + 690514450105928) * 1000000000000000 + 23185926192809) * 1000000000000000 + 346347034102626) * 1000000000000000 + 238868245876406) * 1000000000000000 + 641941219156587) * 1000000000000000 + 201149471827550) * 1000000000000000 + 797174091787894) * 1000000000000000 + 869176509455732) * 1000000000000000 + 25180394496365) * 1000000000000000 + 755799370203136)))]
def g123C : List ColumnInfo := [(1,0,122,0,6), (2,0,121,0,8), (3,0,120,0,5), (8,0,115,0,8), (9,0,114,0,5), (10,0,113,0,7), (16,0,107,0,7), (17,0,106,0,5), (24,0,99,0,5), (26,0,97,0,4), (32,0,91,0,6), (34,0,89,0,5), (40,0,83,0,5), (48,0,75,0,4), (64,0,59,0,7), (65,0,58,0,5), (66,0,57,0,5), (72,0,51,0,5), (74,0,49,0,4), (80,0,43,0,5), (81,0,42,0,4), (96,0,27,0,4)]
def g123D4 (j : Nat) : Nat := if j = 0 then ((((((((((2024621312489 * 1000000000000000 + 347184793736470) * 1000000000000000 + 847538877090948) * 1000000000000000 + 853945446155004) * 1000000000000000 + 86310406278622) * 1000000000000000 + 730518614819119) * 1000000000000000 + 742633806403254) * 1000000000000000 + 597552970286414) * 1000000000000000 + 522487249025114) * 1000000000000000 + 892685412779832) * 1000000000000000 + 246524552991011) else 0
def g123D5 (j : Nat) : Nat := if j = 0 then ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((6544334857 * 1000000000000000 + 545577080436900) * 1000000000000000 + 898630581445068) * 1000000000000000 + 772102036441625) * 1000000000000000 + 145424503465709) * 1000000000000000 + 420294032156176) * 1000000000000000 + 999352571132896) * 1000000000000000 + 291227388329430) * 1000000000000000 + 886980818774639) * 1000000000000000 + 284253820221988) * 1000000000000000 + 977171253052599) * 1000000000000000 + 339715102229333) * 1000000000000000 + 380702801597341) * 1000000000000000 + 423533212558925) * 1000000000000000 + 273323712631847) * 1000000000000000 + 639573202144295) * 1000000000000000 + 519327390792017) * 1000000000000000 + 308255196725416) * 1000000000000000 + 928395886690311) * 1000000000000000 + 675684145174817) * 1000000000000000 + 894196157263724) * 1000000000000000 + 446357350007236) * 1000000000000000 + 662075481234930) * 1000000000000000 + 797939784593275) * 1000000000000000 + 440698364307739) * 1000000000000000 + 853681642623056) * 1000000000000000 + 257980092009089) * 1000000000000000 + 509755337869977) * 1000000000000000 + 308033311025699) * 1000000000000000 + 860267690581714) * 1000000000000000 + 845367073784036) * 1000000000000000 + 362672809622874) * 1000000000000000 + 983753142877227) * 1000000000000000 + 744752211779339) * 1000000000000000 + 334939671268443) * 1000000000000000 + 79488580393826) * 1000000000000000 + 865331659435760) * 1000000000000000 + 186112549498399) * 1000000000000000 + 143889092148320) * 1000000000000000 + 161902055198019) * 1000000000000000 + 700324920897785) * 1000000000000000 + 207636015789300) * 1000000000000000 + 421511076112220) * 1000000000000000 + 91498182663046) * 1000000000000000 + 694961069030238) * 1000000000000000 + 619366661289433) * 1000000000000000 + 581516633900925) * 1000000000000000 + 69038857637870) * 1000000000000000 + 521361526157606) * 1000000000000000 + 143904664832247) * 1000000000000000 + 999618556205762) * 1000000000000000 + 827428661325053) * 1000000000000000 + 907990000536503) * 1000000000000000 + 700019687807701) * 1000000000000000 + 22467476461357) * 1000000000000000 + 29688812153879) * 1000000000000000 + 161404062540695) * 1000000000000000 + 989549660575206) * 1000000000000000 + 135902115362004) * 1000000000000000 + 689537824182212) * 1000000000000000 + 469339047874257) * 1000000000000000 + 806007438589592) * 1000000000000000 + 30519742467843) else 0
def g123D6 (j : Nat) : Nat := if j = 0 then (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((5398 * 1000000000000000 + 571468822565258) * 1000000000000000 + 373800792119889) * 1000000000000000 + 313835688947310) * 1000000000000000 + 72875056362559) * 1000000000000000 + 839904125386950) * 1000000000000000 + 488680035362381) * 1000000000000000 + 387510621593348) * 1000000000000000 + 968101168354620) * 1000000000000000 + 554912330861574) * 1000000000000000 + 616108644757203) * 1000000000000000 + 718480163281256) * 1000000000000000 + 659256705537649) * 1000000000000000 + 154477085726841) * 1000000000000000 + 50363584331960) * 1000000000000000 + 374803137899751) * 1000000000000000 + 569480576222322) * 1000000000000000 + 755711709326899) * 1000000000000000 + 446718679840439) * 1000000000000000 + 289641974462879) * 1000000000000000 + 83943735057188) * 1000000000000000 + 366596168448509) * 1000000000000000 + 12765549597031) * 1000000000000000 + 609825138577607) * 1000000000000000 + 878469795814512) * 1000000000000000 + 308981275100649) * 1000000000000000 + 904270221602621) * 1000000000000000 + 463634876545571) * 1000000000000000 + 128479639343049) * 1000000000000000 + 371440332192165) * 1000000000000000 + 655979333583715) * 1000000000000000 + 165339137190262) * 1000000000000000 + 351430108210139) * 1000000000000000 + 728784219864172) * 1000000000000000 + 29633339593602) * 1000000000000000 + 266128238202444) * 1000000000000000 + 195608781891125) * 1000000000000000 + 487908431264543) * 1000000000000000 + 209644314484917) * 1000000000000000 + 998690072766443) * 1000000000000000 + 28113823830356) * 1000000000000000 + 108778870274806) * 1000000000000000 + 146198667051954) * 1000000000000000 + 867378852172808) * 1000000000000000 + 542167977747274) * 1000000000000000 + 56962711740654) * 1000000000000000 + 554219970200576) * 1000000000000000 + 204968624610197) * 1000000000000000 + 220902852177962) * 1000000000000000 + 853512365021423) * 1000000000000000 + 349144032326969) * 1000000000000000 + 952363803054354) * 1000000000000000 + 549990619504002) * 1000000000000000 + 102531245512426) * 1000000000000000 + 929724265429912) * 1000000000000000 + 388330127497025) * 1000000000000000 + 7689181035652) * 1000000000000000 + 259728474348052) * 1000000000000000 + 567657832827881) * 1000000000000000 + 834948606051047) * 1000000000000000 + 645112038965674) * 1000000000000000 + 782097524388601) * 1000000000000000 + 157475851949499) * 1000000000000000 + 262847395812049) * 1000000000000000 + 835363410985346) * 1000000000000000 + 691276958977817) * 1000000000000000 + 454797731798684) * 1000000000000000 + 610495605096757) * 1000000000000000 + 275142546071820) * 1000000000000000 + 176147950006634) * 1000000000000000 + 465682224695199) * 1000000000000000 + 150869265204335) * 1000000000000000 + 611629760151890) * 1000000000000000 + 849219328936804) * 1000000000000000 + 860703452384181) * 1000000000000000 + 824753119655101) * 1000000000000000 + 274655990732881) * 1000000000000000 + 104150736837557) * 1000000000000000 + 423383813559346) * 1000000000000000 + 34471435434670) * 1000000000000000 + 820783078118386) * 1000000000000000 + 544912634947339) * 1000000000000000 + 913002981621521) * 1000000000000000 + 897256665745536) * 1000000000000000 + 560241072111077) * 1000000000000000 + 993143672122341) * 1000000000000000 + 108820254273364) * 1000000000000000 + 599368054850087) * 1000000000000000 + 902725397499844) * 1000000000000000 + 34545333181369) * 1000000000000000 + 95286277263959) * 1000000000000000 + 558302496437261) * 1000000000000000 + 355861417032631) * 1000000000000000 + 588924465240427) * 1000000000000000 + 719429414380191) * 1000000000000000 + 580320933448583) * 1000000000000000 + 424953459679645) * 1000000000000000 + 130802626993263) * 1000000000000000 + 496073465717738) * 1000000000000000 + 980114779650936) * 1000000000000000 + 885125891655116) * 1000000000000000 + 778225244725370) * 1000000000000000 + 610536479145271) * 1000000000000000 + 3836199307250) * 1000000000000000 + 263840082871365) * 1000000000000000 + 661846651455128) * 1000000000000000 + 981083386935264) * 1000000000000000 + 532880369305021) * 1000000000000000 + 619035007274778) * 1000000000000000 + 195108915581187) else 0
def g123D7 (j : Nat) : Nat := if j = 0 then (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((15911615771 * 1000000000000000 + 455667934982468) * 1000000000000000 + 607422442398403) * 1000000000000000 + 222728166101922) * 1000000000000000 + 19817871097078) * 1000000000000000 + 285974077589802) * 1000000000000000 + 829906948039753) * 1000000000000000 + 352938840432090) * 1000000000000000 + 177912263781847) * 1000000000000000 + 62377407924129) * 1000000000000000 + 473058232524029) * 1000000000000000 + 629739076153395) * 1000000000000000 + 539709946938004) * 1000000000000000 + 875829225894253) * 1000000000000000 + 596918684717851) * 1000000000000000 + 482231955970430) * 1000000000000000 + 565019327251943) * 1000000000000000 + 492517381611498) * 1000000000000000 + 494545327916719) * 1000000000000000 + 889293686018624) * 1000000000000000 + 876720962035461) * 1000000000000000 + 19211660923041) * 1000000000000000 + 198777831864655) * 1000000000000000 + 142142786248266) * 1000000000000000 + 27801055085144) * 1000000000000000 + 46341516094621) * 1000000000000000 + 781392159055776) * 1000000000000000 + 903946644269849) * 1000000000000000 + 69637354937432) * 1000000000000000 + 244032629922998) * 1000000000000000 + 478746003756964) * 1000000000000000 + 763938464308218) * 1000000000000000 + 621002440452514) * 1000000000000000 + 578721877636294) * 1000000000000000 + 37337719117949) * 1000000000000000 + 416542620800225) * 1000000000000000 + 268084986684798) * 1000000000000000 + 194389063481427) * 1000000000000000 + 791434059097817) * 1000000000000000 + 323980786621195) * 1000000000000000 + 838586861086486) * 1000000000000000 + 161934190768591) * 1000000000000000 + 817856080119796) * 1000000000000000 + 468971827622182) * 1000000000000000 + 356904720049514) * 1000000000000000 + 511567943394847) * 1000000000000000 + 615417519280731) * 1000000000000000 + 875396237802259) * 1000000000000000 + 356930542551164) * 1000000000000000 + 40584064402682) * 1000000000000000 + 238003777888733) * 1000000000000000 + 944798618724732) * 1000000000000000 + 159546295301466) * 1000000000000000 + 322456328117724) * 1000000000000000 + 180359289014161) * 1000000000000000 + 100077402765698) * 1000000000000000 + 167778850931024) * 1000000000000000 + 661720850913840) * 1000000000000000 + 199940581304053) * 1000000000000000 + 74028361379208) * 1000000000000000 + 46367092997819) * 1000000000000000 + 401559123022408) * 1000000000000000 + 935041806059201) * 1000000000000000 + 667896832971585) * 1000000000000000 + 348884613607849) * 1000000000000000 + 504245069987590) * 1000000000000000 + 14366480588178) * 1000000000000000 + 466177134838231) * 1000000000000000 + 686731889971344) * 1000000000000000 + 672650198344095) * 1000000000000000 + 621934317904136) * 1000000000000000 + 884149288399288) * 1000000000000000 + 469894867893118) * 1000000000000000 + 311113705496518) * 1000000000000000 + 283052435612311) * 1000000000000000 + 522710829964330) * 1000000000000000 + 526556932189939) * 1000000000000000 + 603124546227222) * 1000000000000000 + 576814507029672) * 1000000000000000 + 809052262498758) * 1000000000000000 + 337733803903836) * 1000000000000000 + 631865729846673) * 1000000000000000 + 297091683021198) * 1000000000000000 + 379767366995570) * 1000000000000000 + 815714530677402) * 1000000000000000 + 823494673371395) else 0
def g123D8 (j : Nat) : Nat := if j = 0 then ((((((((((((((((((((13 * 1000000000000000 + 594987483018982) * 1000000000000000 + 449045720058212) * 1000000000000000 + 244892113035352) * 1000000000000000 + 310326236935998) * 1000000000000000 + 810080665426056) * 1000000000000000 + 483821607899179) * 1000000000000000 + 550572755527414) * 1000000000000000 + 660718875822480) * 1000000000000000 + 104129279128053) * 1000000000000000 + 968434399467695) * 1000000000000000 + 926432823530583) * 1000000000000000 + 189241117161428) * 1000000000000000 + 779080854536954) * 1000000000000000 + 410904551165706) * 1000000000000000 + 429582334320554) * 1000000000000000 + 401328521246964) * 1000000000000000 + 804329780225321) * 1000000000000000 + 120747717014998) * 1000000000000000 + 721016277619123) * 1000000000000000 + 301000849915139) else 0
def g123D9 (j : Nat) : Nat := if j = 0 then 0xe30c223f else 0
def g123L : Nat → Packing
  | 4 => (7, 5, 5, 0, 0, 6, 0, g123D4)
  | 5 => (45, 4, 5, 0, 0, 9, 0, g123D5)
  | 6 => (63, 3, 5, 0, 0, 12, 0, g123D6)
  | 7 => (39, 2, 5, 0, 0, 12, 0, g123D7)
  | 8 => (10, 1, 5, 0, 0, 10, 0, g123D8)
  | 9 => (1, 0, 5, 0, 0, 1, 0, g123D9)
  | _ => emptyPacking
def g123I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => lookupShort 5 17 1 6 3 1 (fun j => if j=0 then (16712190561211 * 1000000000000000 + 375874495850329) else 0) tag
  | 6, tag => lookupShort 27 81 4 9 6 1 (fun j => if j=0 then ((((((((((((((((534881883 * 1000000000000000 + 466572211979475) * 1000000000000000 + 427190167847357) * 1000000000000000 + 58508998242712) * 1000000000000000 + 881501792787567) * 1000000000000000 + 234593292594447) * 1000000000000000 + 53849280405506) * 1000000000000000 + 801476193563980) * 1000000000000000 + 136660588615276) * 1000000000000000 + 800634235641811) * 1000000000000000 + 82344524738945) * 1000000000000000 + 983084053358276) * 1000000000000000 + 379506280503468) * 1000000000000000 + 933691129459396) * 1000000000000000 + 754350376332806) * 1000000000000000 + 329417651426385) * 1000000000000000 + 738192071630880) else 0) tag
  | 7, tag => lookupShort 37 110 4 9 6 1 (fun j => if j=0 then ((((((((((((((((((((((169849885500 * 1000000000000000 + 930711119962133) * 1000000000000000 + 145316868220341) * 1000000000000000 + 116114210640788) * 1000000000000000 + 127474157429310) * 1000000000000000 + 281337396975373) * 1000000000000000 + 793314412461254) * 1000000000000000 + 805786438144106) * 1000000000000000 + 452107444494682) * 1000000000000000 + 211788368845991) * 1000000000000000 + 805099765081487) * 1000000000000000 + 602514278889820) * 1000000000000000 + 962554287300996) * 1000000000000000 + 681731436939378) * 1000000000000000 + 23622566162607) * 1000000000000000 + 632457624353242) * 1000000000000000 + 492452186256783) * 1000000000000000 + 583239645617256) * 1000000000000000 + 302401490512770) * 1000000000000000 + 346176106979324) * 1000000000000000 + 956195967417467) * 1000000000000000 + 167052989553951) * 1000000000000000 + 633857841266690) else 0) tag
  | 8, tag => lookupShort 30 89 4 9 6 1 (fun j => if j=0 then ((((((((((((((((((14628991 * 1000000000000000 + 350023020693651) * 1000000000000000 + 863544728378559) * 1000000000000000 + 104465303970032) * 1000000000000000 + 793300405015757) * 1000000000000000 + 14874792771534) * 1000000000000000 + 328123380501175) * 1000000000000000 + 294960328664446) * 1000000000000000 + 516918017703984) * 1000000000000000 + 5907839834461) * 1000000000000000 + 722368540562523) * 1000000000000000 + 225021817543071) * 1000000000000000 + 842424212114606) * 1000000000000000 + 844043791058128) * 1000000000000000 + 381900348347232) * 1000000000000000 + 755152736314913) * 1000000000000000 + 30468353685048) * 1000000000000000 + 413513747863334) * 1000000000000000 + 806716010266624) else 0) tag
  | 9, tag => lookupShort 8 23 3 7 4 1 (fun j => if j=0 then (((39007582490 * 1000000000000000 + 249225445480373) * 1000000000000000 + 783625519734269) * 1000000000000000 + 499594160238872) else 0) tag
  | _, _ => none
def g123 : Forest := ⟨123, 9, fun i => (g123Y[i]?).getD (0,0), g123C, [[], [49, 100]], g123L, g123I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P4n0 : block g123 4 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P4n2 : block g123 4 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P4n4 : block g123 4 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P4n6 : block g123 4 6 1 = true := by decide +kernel
theorem g123B4 : block g123 4 0 7 = true := (@block_merge g123 4 0 4 3 (@block_merge g123 4 0 2 2 g123P4n0 g123P4n2) (@block_merge g123 4 4 2 1 g123P4n4 g123P4n6))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n0 : block g123 5 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n2 : block g123 5 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n4 : block g123 5 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n6 : block g123 5 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n8 : block g123 5 8 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n10 : block g123 5 10 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n12 : block g123 5 12 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n14 : block g123 5 14 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n16 : block g123 5 16 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n18 : block g123 5 18 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n20 : block g123 5 20 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n22 : block g123 5 22 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n24 : block g123 5 24 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n26 : block g123 5 26 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n28 : block g123 5 28 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n30 : block g123 5 30 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n32 : block g123 5 32 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n34 : block g123 5 34 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n36 : block g123 5 36 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n38 : block g123 5 38 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n40 : block g123 5 40 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n42 : block g123 5 42 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5n44 : block g123 5 44 1 = true := by decide +kernel
theorem g123B5 : block g123 5 0 45 = true := (@block_merge g123 5 0 22 23 (@block_merge g123 5 0 10 12 (@block_merge g123 5 0 4 6 (@block_merge g123 5 0 2 2 g123P5n0 g123P5n2) (@block_merge g123 5 4 2 4 g123P5n4 (@block_merge g123 5 6 2 2 g123P5n6 g123P5n8))) (@block_merge g123 5 10 6 6 (@block_merge g123 5 10 2 4 g123P5n10 (@block_merge g123 5 12 2 2 g123P5n12 g123P5n14)) (@block_merge g123 5 16 2 4 g123P5n16 (@block_merge g123 5 18 2 2 g123P5n18 g123P5n20)))) (@block_merge g123 5 22 12 11 (@block_merge g123 5 22 6 6 (@block_merge g123 5 22 2 4 g123P5n22 (@block_merge g123 5 24 2 2 g123P5n24 g123P5n26)) (@block_merge g123 5 28 2 4 g123P5n28 (@block_merge g123 5 30 2 2 g123P5n30 g123P5n32))) (@block_merge g123 5 34 6 5 (@block_merge g123 5 34 2 4 g123P5n34 (@block_merge g123 5 36 2 2 g123P5n36 g123P5n38)) (@block_merge g123 5 40 2 3 g123P5n40 (@block_merge g123 5 42 2 1 g123P5n42 g123P5n44)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n0 : block g123 6 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n2 : block g123 6 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n4 : block g123 6 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n6 : block g123 6 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n8 : block g123 6 8 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n10 : block g123 6 10 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n12 : block g123 6 12 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n14 : block g123 6 14 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n16 : block g123 6 16 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n18 : block g123 6 18 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n20 : block g123 6 20 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n22 : block g123 6 22 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n24 : block g123 6 24 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n26 : block g123 6 26 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n28 : block g123 6 28 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n30 : block g123 6 30 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n32 : block g123 6 32 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n34 : block g123 6 34 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n36 : block g123 6 36 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n38 : block g123 6 38 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n40 : block g123 6 40 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n42 : block g123 6 42 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n44 : block g123 6 44 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n46 : block g123 6 46 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n48 : block g123 6 48 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n50 : block g123 6 50 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n52 : block g123 6 52 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n54 : block g123 6 54 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n56 : block g123 6 56 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n58 : block g123 6 58 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n60 : block g123 6 60 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6n62 : block g123 6 62 1 = true := by decide +kernel
theorem g123B6 : block g123 6 0 63 = true := (@block_merge g123 6 0 32 31 (@block_merge g123 6 0 16 16 (@block_merge g123 6 0 8 8 (@block_merge g123 6 0 4 4 (@block_merge g123 6 0 2 2 g123P6n0 g123P6n2) (@block_merge g123 6 4 2 2 g123P6n4 g123P6n6)) (@block_merge g123 6 8 4 4 (@block_merge g123 6 8 2 2 g123P6n8 g123P6n10) (@block_merge g123 6 12 2 2 g123P6n12 g123P6n14))) (@block_merge g123 6 16 8 8 (@block_merge g123 6 16 4 4 (@block_merge g123 6 16 2 2 g123P6n16 g123P6n18) (@block_merge g123 6 20 2 2 g123P6n20 g123P6n22)) (@block_merge g123 6 24 4 4 (@block_merge g123 6 24 2 2 g123P6n24 g123P6n26) (@block_merge g123 6 28 2 2 g123P6n28 g123P6n30)))) (@block_merge g123 6 32 16 15 (@block_merge g123 6 32 8 8 (@block_merge g123 6 32 4 4 (@block_merge g123 6 32 2 2 g123P6n32 g123P6n34) (@block_merge g123 6 36 2 2 g123P6n36 g123P6n38)) (@block_merge g123 6 40 4 4 (@block_merge g123 6 40 2 2 g123P6n40 g123P6n42) (@block_merge g123 6 44 2 2 g123P6n44 g123P6n46))) (@block_merge g123 6 48 8 7 (@block_merge g123 6 48 4 4 (@block_merge g123 6 48 2 2 g123P6n48 g123P6n50) (@block_merge g123 6 52 2 2 g123P6n52 g123P6n54)) (@block_merge g123 6 56 4 3 (@block_merge g123 6 56 2 2 g123P6n56 g123P6n58) (@block_merge g123 6 60 2 1 g123P6n60 g123P6n62)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n0 : block g123 7 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n2 : block g123 7 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n4 : block g123 7 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n6 : block g123 7 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n8 : block g123 7 8 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n10 : block g123 7 10 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n12 : block g123 7 12 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n14 : block g123 7 14 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n16 : block g123 7 16 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n18 : block g123 7 18 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n20 : block g123 7 20 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n22 : block g123 7 22 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n24 : block g123 7 24 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n26 : block g123 7 26 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n28 : block g123 7 28 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n30 : block g123 7 30 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n32 : block g123 7 32 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n34 : block g123 7 34 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n36 : block g123 7 36 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7n38 : block g123 7 38 1 = true := by decide +kernel
theorem g123B7 : block g123 7 0 39 = true := (@block_merge g123 7 0 20 19 (@block_merge g123 7 0 10 10 (@block_merge g123 7 0 4 6 (@block_merge g123 7 0 2 2 g123P7n0 g123P7n2) (@block_merge g123 7 4 2 4 g123P7n4 (@block_merge g123 7 6 2 2 g123P7n6 g123P7n8))) (@block_merge g123 7 10 4 6 (@block_merge g123 7 10 2 2 g123P7n10 g123P7n12) (@block_merge g123 7 14 2 4 g123P7n14 (@block_merge g123 7 16 2 2 g123P7n16 g123P7n18)))) (@block_merge g123 7 20 10 9 (@block_merge g123 7 20 4 6 (@block_merge g123 7 20 2 2 g123P7n20 g123P7n22) (@block_merge g123 7 24 2 4 g123P7n24 (@block_merge g123 7 26 2 2 g123P7n26 g123P7n28))) (@block_merge g123 7 30 4 5 (@block_merge g123 7 30 2 2 g123P7n30 g123P7n32) (@block_merge g123 7 34 2 3 g123P7n34 (@block_merge g123 7 36 2 1 g123P7n36 g123P7n38)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P8n0 : block g123 8 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P8n2 : block g123 8 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P8n4 : block g123 8 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P8n6 : block g123 8 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P8n8 : block g123 8 8 2 = true := by decide +kernel
theorem g123B8 : block g123 8 0 10 = true := (@block_merge g123 8 0 4 6 (@block_merge g123 8 0 2 2 g123P8n0 g123P8n2) (@block_merge g123 8 4 2 4 g123P8n4 (@block_merge g123 8 6 2 2 g123P8n6 g123P8n8)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P9n0 : block g123 9 0 1 = true := by decide +kernel
theorem g123B9 : block g123 9 0 1 = true := g123P9n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123T : checkedTables g123 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g123 0 0 0 = true)
  · exact (rfl : block g123 1 0 0 = true)
  · exact (rfl : block g123 2 0 0 = true)
  · exact (rfl : block g123 3 0 0 = true)
  · exact g123B4
  · exact g123B5
  · exact g123B6
  · exact g123B7
  · exact g123B8
  · exact g123B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123G : graphValid g123 (boundsBefore K119) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low123 : Lower true (varsX 123) (graphGoal 123) 10 := lower_forest (g:=g123) (i:=0) (hints:=4148) (before_sound K119 V119) g123G g123T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K123 := extendKnown K119 10 [(123,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V123 : Known true K123 := extend_ok (m:=123) V119 low123 (by decide +kernel)

def g125Y : Array (Bits × Bits) := #[((repeatRows 583 (((((((((((21105527597 * 1000000000000000 + 286545955334732) * 1000000000000000 + 110359312881921) * 1000000000000000 + 20279669237216) * 1000000000000000 + 669781287894633) * 1000000000000000 + 333991317321503) * 1000000000000000 + 264944608318848) * 1000000000000000 + 266192773260278) * 1000000000000000 + 615559858421969) * 1000000000000000 + 916828080499443) * 1000000000000000 + 613682925582982) * 1000000000000000 + 345676626242487)), (repeatRows 583 (((((59285 * 1000000000000000 + 549689505885474) * 1000000000000000 + 850115039624040) * 1000000000000000 + 200997501919487) * 1000000000000000 + 78495673427150) * 1000000000000000 + 420658731614208))),
    (0x0, 0x0),
    ((repeatRows 583 (((((((((((25326633116 * 1000000000000000 + 742413385121583) * 1000000000000000 + 517305303986625) * 1000000000000000 + 386824169078793) * 1000000000000000 + 42112412203689) * 1000000000000000 + 266333280898652) * 1000000000000000 + 887510691179880) * 1000000000000000 + 273475180903799) * 1000000000000000 + 300420657379894) * 1000000000000000 + 878137656609992) * 1000000000000000 + 690219836296592) * 1000000000000000 + 173052646863579)), (repeatRows 583 ((((((((((3514776401 * 1000000000000000 + 986871783852164) * 1000000000000000 + 419630644404542) * 1000000000000000 + 297149527584151) * 1000000000000000 + 35197458515601) * 1000000000000000 + 11485207406828) * 1000000000000000 + 488920584458188) * 1000000000000000 + 892444634637626) * 1000000000000000 + 926767833772205) * 1000000000000000 + 585406945669527) * 1000000000000000 + 842272353189888))),
    ((repeatRows 583 (((((((((((29796038960 * 1000000000000000 + 874374847523857) * 1000000000000000 + 305658567842015) * 1000000000000000 + 614905623331129) * 1000000000000000 + 798327442906131) * 1000000000000000 + 76128861470082) * 1000000000000000 + 644124122785711) * 1000000000000000 + 655341935028519) * 1000000000000000 + 374468400862898) * 1000000000000000 + 821134899770489) * 1000000000000000 + 902981392877466) * 1000000000000000 + 799590594067682)), (repeatRows 583 ((((((((43322963 * 1000000000000000 + 970637727371097) * 1000000000000000 + 512106425766145) * 1000000000000000 + 297047305705500) * 1000000000000000 + 677067425670893) * 1000000000000000 + 13402061579094) * 1000000000000000 + 477184755609585) * 1000000000000000 + 147205217781261) * 1000000000000000 + 622912980353024))),
    ((repeatRows 583 (((((((((((31535107382 * 1000000000000000 + 715336689379005) * 1000000000000000 + 945228062620274) * 1000000000000000 + 34008404560593) * 1000000000000000 + 224982549885604) * 1000000000000000 + 304232937339440) * 1000000000000000 + 475659728581490) * 1000000000000000 + 274728573435736) * 1000000000000000 + 287325059293966) * 1000000000000000 + 445612012784856) * 1000000000000000 + 345547454782447) * 1000000000000000 + 52580523589884)), (repeatRows 583 ((((((((43322963 * 1000000000000000 + 970637732180912) * 1000000000000000 + 721627235148869) * 1000000000000000 + 435349075226535) * 1000000000000000 + 231612201059074) * 1000000000000000 + 807258332311196) * 1000000000000000 + 807113334975225) * 1000000000000000 + 352840292511134) * 1000000000000000 + 425069305987072))),
    ((repeatRows 583 (((((((((((31657808336 * 1000000000000000 + 108147656374245) * 1000000000000000 + 431193686189773) * 1000000000000000 + 108130915521422) * 1000000000000000 + 788333008939333) * 1000000000000000 + 619834655509186) * 1000000000000000 + 640684065034262) * 1000000000000000 + 781310245529295) * 1000000000000000 + 415373861534401) * 1000000000000000 + 169666914461002) * 1000000000000000 + 470800979167453) * 1000000000000000 + 611888100769536)), (repeatRows 583 ((((((((((3514776401 * 1000000000000000 + 986872174070733) * 1000000000000000 + 209129630004277) * 1000000000000000 + 980235941191456) * 1000000000000000 + 888338055420131) * 1000000000000000 + 915570297151552) * 1000000000000000 + 763497275217628) * 1000000000000000 + 690441248532078) * 1000000000000000 + 199714911080674) * 1000000000000000 + 947149894366630) * 1000000000000000 + 554241081540608))),
    ((repeatRows 583 (((((((((((31658291373 * 1000000000000000 + 815343152561577) * 1000000000000000 + 133498528083742) * 1000000000000000 + 269242280542581) * 1000000000000000 + 781199046252056) * 1000000000000000 + 70920365742733) * 1000000000000000 + 810881283188460) * 1000000000000000 + 163369650137241) * 1000000000000000 + 500945214248529) * 1000000000000000 + 204879655447940) * 1000000000000000 + 826633384805659) * 1000000000000000 + 916038649675776)), (repeatRows 583 (((((((((((31658291388 * 1000000000000000 + 557376844967920) * 1000000000000000 + 703642666253763) * 1000000000000000 + 603555281788267) * 1000000000000000 + 49197506518475) * 1000000000000000 + 203670787894802) * 1000000000000000 + 389436239211071) * 1000000000000000 + 917965923865333) * 1000000000000000 + 687061263291953) * 1000000000000000 + 64839869388051) * 1000000000000000 + 998120693455423) * 1000000000000000 + 181784124227584)))]
def g125C : List ColumnInfo := [(0,8,21,96,6), (1,0,124,0,7), (4,0,121,0,8), (8,0,117,0,8), (9,0,116,0,5), (16,0,109,0,7), (17,0,108,0,5), (24,0,101,0,5), (32,0,93,0,8), (64,0,61,0,7), (64,8,21,32,5), (65,0,60,0,4), (80,0,45,0,4)]
def g125D5 (j : Nat) : Nat := if j = 0 then 0x2f88613741502 else 0
def g125D6 (j : Nat) : Nat := if j = 0 then (((((((((((526565906421202 * 1000000000000000 + 189252413529971) * 1000000000000000 + 514585679885054) * 1000000000000000 + 581323932106625) * 1000000000000000 + 559178040127083) * 1000000000000000 + 175965537484411) * 1000000000000000 + 390111469074823) * 1000000000000000 + 117056699180008) * 1000000000000000 + 429717239676389) * 1000000000000000 + 946727655696664) * 1000000000000000 + 103232641217199) * 1000000000000000 + 95863261891842) else 0
def g125D7 (j : Nat) : Nat := if j = 0 then (((((((((((((((((((27 * 1000000000000000 + 728294014438719) * 1000000000000000 + 82072955712505) * 1000000000000000 + 964097069145085) * 1000000000000000 + 990343263679624) * 1000000000000000 + 73198036130874) * 1000000000000000 + 252110518374552) * 1000000000000000 + 446983394857483) * 1000000000000000 + 927499563258180) * 1000000000000000 + 936179082779272) * 1000000000000000 + 724396020837106) * 1000000000000000 + 620557413723032) * 1000000000000000 + 607022094441636) * 1000000000000000 + 788033269540378) * 1000000000000000 + 696607380269378) * 1000000000000000 + 688836017588241) * 1000000000000000 + 20478482717690) * 1000000000000000 + 219630003436429) * 1000000000000000 + 40920922812232) * 1000000000000000 + 557778852744450) else 0
def g125D8 (j : Nat) : Nat := if j = 0 then ((((624191280200 * 1000000000000000 + 536738620040695) * 1000000000000000 + 754642891981663) * 1000000000000000 + 604672467267545) * 1000000000000000 + 901594103508226) else 0
def g125D9 (j : Nat) : Nat := if j = 0 then 0x130a64233f else 0
def g125L : Nat → Packing
  | 5 => (1, 4, 4, 0, 0, 1, 0, g125D5)
  | 6 => (7, 3, 4, 0, 0, 9, 0, g125D6)
  | 7 => (9, 2, 4, 0, 0, 10, 0, g125D7)
  | 8 => (3, 1, 4, 0, 0, 7, 0, g125D8)
  | 9 => (1, 0, 4, 0, 0, 1, 0, g125D9)
  | _ => emptyPacking
def g125I : Nat → Nat → Option (Nat × Nat)
  | 6, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x20 else 0) tag
  | 7, tag => lookupShort 4 12 2 6 3 1 (fun j => if j=0 then 0x5226404c0800d85c40c0 else 0) tag
  | 8, tag => lookupShort 6 17 3 7 4 1 (fun j => if j=0 then ((54130549534 * 1000000000000000 + 632143978914694) * 1000000000000000 + 519583184883079) else 0) tag
  | 9, tag => lookupShort 3 8 1 5 2 1 (fun j => if j=0 then 0x1407241060 else 0) tag
  | _, _ => none
def g125 : Forest := ⟨125, 9, fun i => (g125Y[i]?).getD (0,0), g125C, [[], [64]], g125L, g125I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P5n0 : block g125 5 0 1 = true := by decide +kernel
theorem g125B5 : block g125 5 0 1 = true := g125P5n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P6n0 : block g125 6 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P6n2 : block g125 6 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P6n4 : block g125 6 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P6n6 : block g125 6 6 1 = true := by decide +kernel
theorem g125B6 : block g125 6 0 7 = true := (@block_merge g125 6 0 4 3 (@block_merge g125 6 0 2 2 g125P6n0 g125P6n2) (@block_merge g125 6 4 2 1 g125P6n4 g125P6n6))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P7n0 : block g125 7 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P7n2 : block g125 7 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P7n4 : block g125 7 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P7n6 : block g125 7 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P7n8 : block g125 7 8 1 = true := by decide +kernel
theorem g125B7 : block g125 7 0 9 = true := (@block_merge g125 7 0 4 5 (@block_merge g125 7 0 2 2 g125P7n0 g125P7n2) (@block_merge g125 7 4 2 3 g125P7n4 (@block_merge g125 7 6 2 1 g125P7n6 g125P7n8)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P8n0 : block g125 8 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P8n2 : block g125 8 2 1 = true := by decide +kernel
theorem g125B8 : block g125 8 0 3 = true := (@block_merge g125 8 0 2 1 g125P8n0 g125P8n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P9n0 : block g125 9 0 1 = true := by decide +kernel
theorem g125B9 : block g125 9 0 1 = true := g125P9n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125T : checkedTables g125 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g125 0 0 0 = true)
  · exact (rfl : block g125 1 0 0 = true)
  · exact (rfl : block g125 2 0 0 = true)
  · exact (rfl : block g125 3 0 0 = true)
  · exact (rfl : block g125 4 0 0 = true)
  · exact g125B5
  · exact g125B6
  · exact g125B7
  · exact g125B8
  · exact g125B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125G : graphValid g125 (boundsBefore K123) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low125 : Lower true (varsX 125) (graphGoal 125) 10 := lower_forest (g:=g125) (i:=0) (hints:=20482) (before_sound K123 V123) g125G g125T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K125 := extendKnown K123 10 [(125,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V125 : Known true K125 := extend_ok (m:=125) V123 low125 (by decide +kernel)

def g126Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((repeatRows 624 ((((((((((((46411545 * 1000000000000000 + 996323689682002) * 1000000000000000 + 570177065652764) * 1000000000000000 + 818496114543061) * 1000000000000000 + 204602006665465) * 1000000000000000 + 307027489746134) * 1000000000000000 + 278995397158401) * 1000000000000000 + 471733426854199) * 1000000000000000 + 639836397294085) * 1000000000000000 + 405962113468589) * 1000000000000000 + 431023866627502) * 1000000000000000 + 21843350101575) * 1000000000000000 + 142762374409143)), (repeatRows 624 ((((((((((((69617318 * 1000000000000000 + 994479281701291) * 1000000000000000 + 613340211789139) * 1000000000000000 + 936865398768151) * 1000000000000000 + 41888223256463) * 1000000000000000 + 300769140619354) * 1000000000000000 + 230938338666434) * 1000000000000000 + 786417595866730) * 1000000000000000 + 989531229043132) * 1000000000000000 + 312246264124989) * 1000000000000000 + 153374905972347) * 1000000000000000 + 868083448186971) * 1000000000000000 + 843588375183360))),
    ((repeatRows 624 ((((((((((((55693855 * 1000000000000000 + 234483779685344) * 1000000000000000 + 543048510335249) * 1000000000000000 + 112745523158136) * 1000000000000000 + 36903753103380) * 1000000000000000 + 640664563407913) * 1000000000000000 + 992210559525161) * 1000000000000000 + 273727762371061) * 1000000000000000 + 893629773358002) * 1000000000000000 + 561891489846037) * 1000000000000000 + 481389906825351) * 1000000000000000 + 288305948146040) * 1000000000000000 + 588958621184730)), (repeatRows 624 ((((((((((3432398 * 1000000000000000 + 830065304095345) * 1000000000000000 + 308232550405743) * 1000000000000000 + 986956470099410) * 1000000000000000 + 90293388313871) * 1000000000000000 + 248573041014086) * 1000000000000000 + 705383390202483) * 1000000000000000 + 974474925665420) * 1000000000000000 + 83880157955085) * 1000000000000000 + 838051781896329) * 1000000000000000 + 569755023278080))),
    ((repeatRows 624 ((((((((((((65522182 * 1000000000000000 + 628808646758950) * 1000000000000000 + 948697131620382) * 1000000000000000 + 344906854025729) * 1000000000000000 + 928483890057330) * 1000000000000000 + 873745790565105) * 1000000000000000 + 592066724449503) * 1000000000000000 + 617859783310410) * 1000000000000000 + 335318831537725) * 1000000000000000 + 107014996704771) * 1000000000000000 + 684232555432409) * 1000000000000000 + 46256248432229) * 1000000000000000 + 516257584233699)), (repeatRows 624 ((((((((169230 * 1000000000000000 + 328010303603755) * 1000000000000000 + 8994475066083) * 1000000000000000 + 663741116264472) * 1000000000000000 + 909679489033458) * 1000000000000000 + 701478724079105) * 1000000000000000 + 152044346030774) * 1000000000000000 + 946801919240340) * 1000000000000000 + 860292573429760))),
    ((repeatRows 624 ((((((((((((69346434 * 1000000000000000 + 533214002342598) * 1000000000000000 + 973128836461121) * 1000000000000000 + 850016909235097) * 1000000000000000 + 981092159698730) * 1000000000000000 + 292277979432335) * 1000000000000000 + 479878723139908) * 1000000000000000 + 276144991265208) * 1000000000000000 + 869475748740157) * 1000000000000000 + 233745341584457) * 1000000000000000 + 789192867075978) * 1000000000000000 + 302484313950071) * 1000000000000000 + 852324624515324)), (repeatRows 624 ((((((((169230 * 1000000000000000 + 328010303641331) * 1000000000000000 + 690318856381042) * 1000000000000000 + 496712532783846) * 1000000000000000 + 636583330366777) * 1000000000000000 + 300215741955248) * 1000000000000000 + 856365832241286) * 1000000000000000 + 557375179519651) * 1000000000000000 + 257452530237440))),
    ((repeatRows 624 ((((((((((((69616256 * 1000000000000000 + 783325902560500) * 1000000000000000 + 505350174381045) * 1000000000000000 + 11034141541730) * 1000000000000000 + 358781229358298) * 1000000000000000 + 305787114170699) * 1000000000000000 + 428318010825056) * 1000000000000000 + 855503466164776) * 1000000000000000 + 39783215594424) * 1000000000000000 + 501303237313963) * 1000000000000000 + 728286585193232) * 1000000000000000 + 127109328661094) * 1000000000000000 + 891989145485056)), (repeatRows 624 ((((((((((3432398 * 1000000000000000 + 830065304857490) * 1000000000000000 + 950399540527378) * 1000000000000000 + 306707346430321) * 1000000000000000 + 14378375340206) * 1000000000000000 + 575520099989170) * 1000000000000000 + 69142950239137) * 1000000000000000 + 29606091659991) * 1000000000000000 + 209180580688426) * 1000000000000000 + 886937338556008) * 1000000000000000 + 608165831639040))),
    ((repeatRows 624 ((((((((((((69617318 * 1000000000000000 + 929643131853826) * 1000000000000000 + 268105001463693) * 1000000000000000 + 176043511478321) * 1000000000000000 + 475188628921925) * 1000000000000000 + 739209649492288) * 1000000000000000 + 113628618991219) * 1000000000000000 + 811701801655833) * 1000000000000000 + 196056861343799) * 1000000000000000 + 748834134137555) * 1000000000000000 + 259593077920717) * 1000000000000000 + 847363887307117) * 1000000000000000 + 559971204562944)), (repeatRows 624 ((((((((((((69617318 * 1000000000000000 + 994479297159441) * 1000000000000000 + 705409241735522) * 1000000000000000 + 514363821860037) * 1000000000000000 + 287198001385594) * 1000000000000000 + 660680431553507) * 1000000000000000 + 602810265178540) * 1000000000000000 + 159600963366395) * 1000000000000000 + 240101263176119) * 1000000000000000 + 667326995128188) * 1000000000000000 + 862227875576399) * 1000000000000000 + 981994009030372) * 1000000000000000 + 990781111664640)))]
def g126C : List ColumnInfo := [(0,4,42,80,6), (2,0,124,0,7), (4,0,122,0,6), (8,0,118,0,7), (16,0,110,0,7), (64,0,62,0,7)]
def g126D7 (j : Nat) : Nat := if j = 0 then ((1 * 1000000000000000 + 92841143739111) * 1000000000000000 + 84127169410324) else 0
def g126D8 (j : Nat) : Nat := if j = 0 then 0x58d1033f else 0
def g126L : Nat → Packing
  | 7 => (2, 1, 3, 0, 0, 5, 0, g126D7)
  | 8 => (1, 0, 3, 0, 0, 1, 0, g126D8)
  | _ => emptyPacking
def g126I : Nat → Nat → Option (Nat × Nat)
  | 8, tag => lookupShort 1 3 1 3 1 0 (fun j => if j=0 then 0x18 else 0) tag
  | _, _ => none
def g126 : Forest := ⟨126, 8, fun i => (g126Y[i]?).getD (0,0), g126C, [[], [49, 100]], g126L, g126I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n0 : block g126 7 0 2 = true := by decide +kernel
theorem g126B7 : block g126 7 0 2 = true := g126P7n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P8n0 : block g126 8 0 1 = true := by decide +kernel
theorem g126B8 : block g126 8 0 1 = true := g126P8n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126T : checkedTables g126 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g126 0 0 0 = true)
  · exact (rfl : block g126 1 0 0 = true)
  · exact (rfl : block g126 2 0 0 = true)
  · exact (rfl : block g126 3 0 0 = true)
  · exact (rfl : block g126 4 0 0 = true)
  · exact (rfl : block g126 5 0 0 = true)
  · exact (rfl : block g126 6 0 0 = true)
  · exact g126B7
  · exact g126B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126G : graphValid g126 (boundsBefore K125) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low126 : Lower true (varsX 126) (graphGoal 126) 9 := lower_forest (g:=g126) (i:=0) (hints:=34673712) (before_sound K125 V125) g126G g126T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K126 := extendKnown K125 9 [(126,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V126 : Known true K126 := extend_ok (m:=126) V125 low126 (by decide +kernel)

def g127Y : Array (Bits × Bits) := #[(((((((((((((((((((((((((((((((((((1 * 1000000000000000 + 174225186141370) * 1000000000000000 + 471645583733064) * 1000000000000000 + 169472776784903) * 1000000000000000 + 83705687559658) * 1000000000000000 + 337273656259785) * 1000000000000000 + 833972607401965) * 1000000000000000 + 986357782762810) * 1000000000000000 + 278884421340255) * 1000000000000000 + 3624258083947) * 1000000000000000 + 349286255114737) * 1000000000000000 + 665214845607812) * 1000000000000000 + 656792353072356) * 1000000000000000 + 42046327913101) * 1000000000000000 + 299137913189484) * 1000000000000000 + 671722992881693) * 1000000000000000 + 65333383005763) * 1000000000000000 + 695817833698172) * 1000000000000000 + 992581566701512) * 1000000000000000 + 269730262253853) * 1000000000000000 + 749318468856738) * 1000000000000000 + 752723622186215) * 1000000000000000 + 81757148856887) * 1000000000000000 + 522288328692472) * 1000000000000000 + 365326322429521) * 1000000000000000 + 776634816131406) * 1000000000000000 + 479704703984632) * 1000000000000000 + 673816162131875) * 1000000000000000 + 444931804529136) * 1000000000000000 + 937150044741440) * 1000000000000000 + 530402207553742) * 1000000000000000 + 633678509902015) * 1000000000000000 + 165721650146115) * 1000000000000000 + 747529396166537) * 1000000000000000 + 556667992992475), ((((((((((((((((((135 * 1000000000000000 + 243399970730303) * 1000000000000000 + 66198984938628) * 1000000000000000 + 238245359226246) * 1000000000000000 + 781730602547412) * 1000000000000000 + 758371884006165) * 1000000000000000 + 465752192691733) * 1000000000000000 + 299201499401415) * 1000000000000000 + 5711185251496) * 1000000000000000 + 613647978213401) * 1000000000000000 + 880575939416925) * 1000000000000000 + 34601162186609) * 1000000000000000 + 931808748406160) * 1000000000000000 + 911496420912672) * 1000000000000000 + 458804389768511) * 1000000000000000 + 548876524900662) * 1000000000000000 + 242397478054255) * 1000000000000000 + 552322898243146) * 1000000000000000 + 684019505102848)),
    (((((((((((((((((((((((((((((((((((1 * 1000000000000000 + 409070223369644) * 1000000000000000 + 565363613680732) * 1000000000000000 + 202047790790447) * 1000000000000000 + 480093113204982) * 1000000000000000 + 686586494889403) * 1000000000000000 + 948802423761729) * 1000000000000000 + 930668447570931) * 1000000000000000 + 773987878613219) * 1000000000000000 + 788248148173122) * 1000000000000000 + 427053046046164) * 1000000000000000 + 246743630334864) * 1000000000000000 + 40362990997393) * 1000000000000000 + 93906697657173) * 1000000000000000 + 87236356739764) * 1000000000000000 + 8043979356037) * 1000000000000000 + 712872365104003) * 1000000000000000 + 736668824294360) * 1000000000000000 + 30944728849555) * 1000000000000000 + 765979823977098) * 1000000000000000 + 705279107248755) * 1000000000000000 + 18959812676709) * 1000000000000000 + 151372964716533) * 1000000000000000 + 263405505787091) * 1000000000000000 + 22095180323672) * 1000000000000000 + 588152686951997) * 1000000000000000 + 942550897705047) * 1000000000000000 + 858930973487502) * 1000000000000000 + 564825631253982) * 1000000000000000 + 618515639853570) * 1000000000000000 + 135429971201594) * 1000000000000000 + 777154266746449) * 1000000000000000 + 686761926319758) * 1000000000000000 + 281601169729191) * 1000000000000000 + 562437549732718), ((((((((((((((((((((((((((((((((((1 * 1000000000000000 + 761337779212055) * 1000000000000000 + 706895481723983) * 1000000000000000 + 453765202809079) * 1000000000000000 + 596537383937692) * 1000000000000000 + 974578411046270) * 1000000000000000 + 803279641259087) * 1000000000000000 + 366497935130441) * 1000000000000000 + 241424500964278) * 1000000000000000 + 423580744948480) * 1000000000000000 + 677864348820982) * 1000000000000000 + 666712627620802) * 1000000000000000 + 529733468757861) * 1000000000000000 + 477802097868043) * 1000000000000000 + 631451618753655) * 1000000000000000 + 786483151395708) * 1000000000000000 + 820917620213463) * 1000000000000000 + 941384311099034) * 1000000000000000 + 83192562355221) * 1000000000000000 + 538086129602562) * 1000000000000000 + 70477077753491) * 1000000000000000 + 840295553205382) * 1000000000000000 + 357500498565692) * 1000000000000000 + 633992277859275) * 1000000000000000 + 658799680179094) * 1000000000000000 + 562644492960183) * 1000000000000000 + 201906185856280) * 1000000000000000 + 317765828470963) * 1000000000000000 + 278889652248621) * 1000000000000000 + 492649596967961) * 1000000000000000 + 658201017779687) * 1000000000000000 + 623009707715736) * 1000000000000000 + 635815479187431) * 1000000000000000 + 104270019174773) * 1000000000000000 + 799685778833408)),
    (((((((((((((((((((((((((((((((((((1 * 1000000000000000 + 657729674552523) * 1000000000000000 + 18524168150348) * 1000000000000000 + 500183472567001) * 1000000000000000 + 327568437712941) * 1000000000000000 + 871193098947516) * 1000000000000000 + 662765663505297) * 1000000000000000 + 931955661589188) * 1000000000000000 + 996203670556299) * 1000000000000000 + 958550228880072) * 1000000000000000 + 530277646448152) * 1000000000000000 + 681506263780360) * 1000000000000000 + 913499711508744) * 1000000000000000 + 222104654400008) * 1000000000000000 + 106779825189059) * 1000000000000000 + 915624891096612) * 1000000000000000 + 670783062692174) * 1000000000000000 + 955633918598999) * 1000000000000000 + 827408882098520) * 1000000000000000 + 494824777957048) * 1000000000000000 + 267642808710458) * 1000000000000000 + 208438838117764) * 1000000000000000 + 89116398904680) * 1000000000000000 + 676892782488569) * 1000000000000000 + 738549472100377) * 1000000000000000 + 244102579493761) * 1000000000000000 + 571200237210387) * 1000000000000000 + 109451675339611) * 1000000000000000 + 717236300242783) * 1000000000000000 + 62539485980992) * 1000000000000000 + 182194021971158) * 1000000000000000 + 986566173009160) * 1000000000000000 + 294382744520344) * 1000000000000000 + 60553489185891) * 1000000000000000 + 999218375998579), (((((((((((((((((((((((((((((16332912 * 1000000000000000 + 310228701097717) * 1000000000000000 + 316802721868555) * 1000000000000000 + 972778002202972) * 1000000000000000 + 131436055778078) * 1000000000000000 + 948948838111550) * 1000000000000000 + 956278033581312) * 1000000000000000 + 430831506564530) * 1000000000000000 + 248321578761535) * 1000000000000000 + 679815137064903) * 1000000000000000 + 370670922774838) * 1000000000000000 + 670152310174427) * 1000000000000000 + 929315775433542) * 1000000000000000 + 171406082441391) * 1000000000000000 + 480027999606982) * 1000000000000000 + 176170989226733) * 1000000000000000 + 989319395629200) * 1000000000000000 + 230630535703919) * 1000000000000000 + 23821312152122) * 1000000000000000 + 786851758620986) * 1000000000000000 + 688660878291953) * 1000000000000000 + 8681468234045) * 1000000000000000 + 92366908921790) * 1000000000000000 + 380426221715) * 1000000000000000 + 886505970791275) * 1000000000000000 + 431157445767847) * 1000000000000000 + 113363118516181) * 1000000000000000 + 781671471352984) * 1000000000000000 + 175142081677267) * 1000000000000000 + 57918219386880)),
    (((((((((((((((((((((((((((((((((((1 * 1000000000000000 + 754484324818234) * 1000000000000000 + 478749314152844) * 1000000000000000 + 675579722173215) * 1000000000000000 + 62863816862514) * 1000000000000000 + 196900907870231) * 1000000000000000 + 702814809689699) * 1000000000000000 + 421851634422007) * 1000000000000000 + 814983595529751) * 1000000000000000 + 445931095324519) * 1000000000000000 + 397022669727328) * 1000000000000000 + 497611611857655) * 1000000000000000 + 151037348166685) * 1000000000000000 + 278793011305861) * 1000000000000000 + 618451167187440) * 1000000000000000 + 599102558116040) * 1000000000000000 + 767127425259528) * 1000000000000000 + 795132578296170) * 1000000000000000 + 731428115612008) * 1000000000000000 + 871313014404892) * 1000000000000000 + 350655754460279) * 1000000000000000 + 529366729147986) * 1000000000000000 + 323865980648069) * 1000000000000000 + 661540572400316) * 1000000000000000 + 984918445867309) * 1000000000000000 + 778082225145411) * 1000000000000000 + 36489871866264) * 1000000000000000 + 51314032819212) * 1000000000000000 + 880470693406135) * 1000000000000000 + 532422374897064) * 1000000000000000 + 523928594368704) * 1000000000000000 + 496272487868960) * 1000000000000000 + 373112568799153) * 1000000000000000 + 489794684360861) * 1000000000000000 + 564817431838844), ((((((((((((((((((((((((151455346999346 * 1000000000000000 + 498078742884206) * 1000000000000000 + 645023897986518) * 1000000000000000 + 633265493198128) * 1000000000000000 + 732255093586452) * 1000000000000000 + 239380633280514) * 1000000000000000 + 700507350886836) * 1000000000000000 + 149246950864322) * 1000000000000000 + 249450914520319) * 1000000000000000 + 282933711738249) * 1000000000000000 + 971498673519074) * 1000000000000000 + 107406391928682) * 1000000000000000 + 913789726250837) * 1000000000000000 + 882876116665828) * 1000000000000000 + 318324065091641) * 1000000000000000 + 280297630010689) * 1000000000000000 + 50995168107999) * 1000000000000000 + 894150879405060) * 1000000000000000 + 180782698379816) * 1000000000000000 + 269813840443796) * 1000000000000000 + 704717383162508) * 1000000000000000 + 741168884565686) * 1000000000000000 + 741330080483443) * 1000000000000000 + 200854726134734) * 1000000000000000 + 469686898982912)),
    (((((((((((((((((((((((((((((((((((1 * 1000000000000000 + 761310903740502) * 1000000000000000 + 49618915677312) * 1000000000000000 + 757912781372240) * 1000000000000000 + 604460195594816) * 1000000000000000 + 595157612330717) * 1000000000000000 + 853177149918392) * 1000000000000000 + 568783812154167) * 1000000000000000 + 18868848578410) * 1000000000000000 + 761537196503196) * 1000000000000000 + 751007762653108) * 1000000000000000 + 358304823376546) * 1000000000000000 + 5519249312256) * 1000000000000000 + 80315681025090) * 1000000000000000 + 967730001813389) * 1000000000000000 + 791309179160489) * 1000000000000000 + 747301158935755) * 1000000000000000 + 216599780547586) * 1000000000000000 + 142822794548230) * 1000000000000000 + 842901852517032) * 1000000000000000 + 145755273380681) * 1000000000000000 + 859240719216218) * 1000000000000000 + 193431154621651) * 1000000000000000 + 99413492751743) * 1000000000000000 + 218416933916408) * 1000000000000000 + 102060653564254) * 1000000000000000 + 218830217077229) * 1000000000000000 + 972202288819614) * 1000000000000000 + 90941173048857) * 1000000000000000 + 718937045543927) * 1000000000000000 + 644601870466106) * 1000000000000000 + 482919523829346) * 1000000000000000 + 170045732895375) * 1000000000000000 + 302599415433010) * 1000000000000000 + 702778584006528), ((((((((((((((((((((((((151455346999346 * 1000000000000000 + 498078742884206) * 1000000000000000 + 645038482605919) * 1000000000000000 + 813310972026652) * 1000000000000000 + 778009935159159) * 1000000000000000 + 912718037356651) * 1000000000000000 + 151489257769886) * 1000000000000000 + 8608129530791) * 1000000000000000 + 467911627948110) * 1000000000000000 + 675070027456516) * 1000000000000000 + 740278830896091) * 1000000000000000 + 785542212004263) * 1000000000000000 + 316867101043081) * 1000000000000000 + 856329161918607) * 1000000000000000 + 373054392605717) * 1000000000000000 + 197659912856398) * 1000000000000000 + 265003362715759) * 1000000000000000 + 483666985939125) * 1000000000000000 + 191639405669618) * 1000000000000000 + 361993375751588) * 1000000000000000 + 839254854296617) * 1000000000000000 + 429502552041253) * 1000000000000000 + 306356581358066) * 1000000000000000 + 165862962226800) * 1000000000000000 + 634412071387136)),
    (((((((((((((((((((((((((((((((((((1 * 1000000000000000 + 761337778801962) * 1000000000000000 + 298451590729308) * 1000000000000000 + 15777942280471) * 1000000000000000 + 290669013479429) * 1000000000000000 + 558355920091313) * 1000000000000000 + 520247493485509) * 1000000000000000 + 576911388769994) * 1000000000000000 + 274363751278632) * 1000000000000000 + 457961044911439) * 1000000000000000 + 879792029103891) * 1000000000000000 + 577920560094477) * 1000000000000000 + 613904820308343) * 1000000000000000 + 832229674746384) * 1000000000000000 + 696573080488598) * 1000000000000000 + 826321826387332) * 1000000000000000 + 431952949212391) * 1000000000000000 + 284541817479599) * 1000000000000000 + 175291149087354) * 1000000000000000 + 489309634678691) * 1000000000000000 + 557955044983898) * 1000000000000000 + 881975366432231) * 1000000000000000 + 715828321811178) * 1000000000000000 + 749703300296944) * 1000000000000000 + 911501892586247) * 1000000000000000 + 534243033921423) * 1000000000000000 + 960918853554655) * 1000000000000000 + 466844235560908) * 1000000000000000 + 386123747921812) * 1000000000000000 + 239944805639024) * 1000000000000000 + 839497897126325) * 1000000000000000 + 421416773684224) * 1000000000000000 + 566430417224248) * 1000000000000000 + 586157381148271) * 1000000000000000 + 315223400415232), (((((((((((((((((((((((((((((16332912 * 1000000000000000 + 310228701097717) * 1000000000000000 + 316802721870128) * 1000000000000000 + 775022868221080) * 1000000000000000 + 314403305773060) * 1000000000000000 + 134892669617636) * 1000000000000000 + 681427584413783) * 1000000000000000 + 221496301088412) * 1000000000000000 + 390292097874137) * 1000000000000000 + 889835912269682) * 1000000000000000 + 738188976337372) * 1000000000000000 + 16078491952629) * 1000000000000000 + 568544557052706) * 1000000000000000 + 359983464433847) * 1000000000000000 + 23993384730968) * 1000000000000000 + 643907040806244) * 1000000000000000 + 227665594550570) * 1000000000000000 + 782734140784386) * 1000000000000000 + 155360200039049) * 1000000000000000 + 33431768596753) * 1000000000000000 + 859855694741078) * 1000000000000000 + 508326124186260) * 1000000000000000 + 406840959078219) * 1000000000000000 + 219929089331601) * 1000000000000000 + 759830507159322) * 1000000000000000 + 539569936853418) * 1000000000000000 + 506305844721210) * 1000000000000000 + 138477454156208) * 1000000000000000 + 140678124002505) * 1000000000000000 + 903775105941504)),
    (((((((((((((((((((((((((((((((((((1 * 1000000000000000 + 761337779212055) * 1000000000000000 + 706513552474642) * 1000000000000000 + 953194905452269) * 1000000000000000 + 334712500945887) * 1000000000000000 + 536619430208533) * 1000000000000000 + 925153900377340) * 1000000000000000 + 62258641033620) * 1000000000000000 + 914919337930988) * 1000000000000000 + 182131895854359) * 1000000000000000 + 349470520738565) * 1000000000000000 + 593596271139019) * 1000000000000000 + 332463108976162) * 1000000000000000 + 663123058852413) * 1000000000000000 + 660372283591497) * 1000000000000000 + 313986793595571) * 1000000000000000 + 968265540917163) * 1000000000000000 + 368445673773928) * 1000000000000000 + 679281366973547) * 1000000000000000 + 978239093731077) * 1000000000000000 + 761453274532915) * 1000000000000000 + 140155205324331) * 1000000000000000 + 36835774103486) * 1000000000000000 + 953136698398) * 1000000000000000 + 773911126518725) * 1000000000000000 + 499569500118204) * 1000000000000000 + 562699817012260) * 1000000000000000 + 779175330202005) * 1000000000000000 + 462117696353343) * 1000000000000000 + 70147033657930) * 1000000000000000 + 669589221822199) * 1000000000000000 + 528184439154397) * 1000000000000000 + 976456758947230) * 1000000000000000 + 946843349041179) * 1000000000000000 + 69846889955328), ((((((((((((((((((((((((((((((((((1 * 1000000000000000 + 761337779212055) * 1000000000000000 + 706895481723983) * 1000000000000000 + 453934813467637) * 1000000000000000 + 847134841887575) * 1000000000000000 + 731831523969871) * 1000000000000000 + 75876173007894) * 1000000000000000 + 930001814798715) * 1000000000000000 + 289922873889227) * 1000000000000000 + 705796755159831) * 1000000000000000 + 577557291146601) * 1000000000000000 + 201321851533045) * 1000000000000000 + 527499666146509) * 1000000000000000 + 245561371257820) * 1000000000000000 + 686226239646839) * 1000000000000000 + 108651607852381) * 1000000000000000 + 749132559276538) * 1000000000000000 + 112101421719407) * 1000000000000000 + 712672763119298) * 1000000000000000 + 76956251838977) * 1000000000000000 + 791238745153937) * 1000000000000000 + 810494936629730) * 1000000000000000 + 173277587319186) * 1000000000000000 + 146827972502791) * 1000000000000000 + 34291540981146) * 1000000000000000 + 448550937699625) * 1000000000000000 + 100843442988585) * 1000000000000000 + 901735389166193) * 1000000000000000 + 318739344665112) * 1000000000000000 + 3736150731003) * 1000000000000000 + 170203949146837) * 1000000000000000 + 303566018867046) * 1000000000000000 + 736773236561265) * 1000000000000000 + 308654493232772) * 1000000000000000 + 960127031443456))]
def g127C : List ColumnInfo := [(1,0,126,0,9), (1,4,42,80,6), (2,0,125,0,10), (4,0,123,0,10), (8,0,119,0,10), (16,0,111,0,10), (32,0,95,0,9), (36,0,91,0,6), (64,0,63,0,10)]
def g127D8 (j : Nat) : Nat := if j = 0 then ((((((537815948176926 * 1000000000000000 + 769986437608660) * 1000000000000000 + 335834415235059) * 1000000000000000 + 28926823383637) * 1000000000000000 + 299061835324695) * 1000000000000000 + 465033090293247) * 1000000000000000 + 874145605424389) else 0
def g127D9 (j : Nat) : Nat := if j = 0 then ((((((240873040 * 1000000000000000 + 130675407849750) * 1000000000000000 + 259629451077228) * 1000000000000000 + 540250985666354) * 1000000000000000 + 63937240983724) * 1000000000000000 + 905337874963005) * 1000000000000000 + 727115169797381) else 0
def g127D10 (j : Nat) : Nat := if j = 0 then (((138 * 1000000000000000 + 206797154841191) * 1000000000000000 + 634577320181311) * 1000000000000000 + 2936495045893) else 0
def g127D11 (j : Nat) : Nat := if j = 0 then 0x21950c8077f else 0
def g127L : Nat → Packing
  | 8 => (3, 3, 4, 0, 0, 7, 0, g127D8)
  | 9 => (3, 2, 4, 0, 0, 8, 0, g127D9)
  | 10 => (2, 1, 4, 0, 0, 7, 0, g127D10)
  | 11 => (1, 0, 4, 0, 0, 1, 0, g127D11)
  | _ => emptyPacking
def g127I : Nat → Nat → Option (Nat × Nat)
  | 9, tag => lookupShort 2 5 1 4 2 0 (fun j => if j=0 then 0x2b0014 else 0) tag
  | 10, tag => lookupShort 2 5 1 4 2 0 (fun j => if j=0 then 0x242810 else 0) tag
  | 11, tag => lookupShort 1 3 1 3 1 0 (fun j => if j=0 then 0x7c else 0) tag
  | _, _ => none
def g127 : Forest := ⟨127, 11, fun i => (g127Y[i]?).getD (0,0), g127C, [[], [49, 100]], g127L, g127I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8n0 : block g127 8 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8n2 : block g127 8 2 1 = true := by decide +kernel
theorem g127B8 : block g127 8 0 3 = true := (@block_merge g127 8 0 2 1 g127P8n0 g127P8n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9n0 : block g127 9 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9n2 : block g127 9 2 1 = true := by decide +kernel
theorem g127B9 : block g127 9 0 3 = true := (@block_merge g127 9 0 2 1 g127P9n0 g127P9n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P10n0 : block g127 10 0 2 = true := by decide +kernel
theorem g127B10 : block g127 10 0 2 = true := g127P10n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P11n0 : block g127 11 0 1 = true := by decide +kernel
theorem g127B11 : block g127 11 0 1 = true := g127P11n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127T : checkedTables g127 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g127 0 0 0 = true)
  · exact (rfl : block g127 1 0 0 = true)
  · exact (rfl : block g127 2 0 0 = true)
  · exact (rfl : block g127 3 0 0 = true)
  · exact (rfl : block g127 4 0 0 = true)
  · exact (rfl : block g127 5 0 0 = true)
  · exact (rfl : block g127 6 0 0 = true)
  · exact (rfl : block g127 7 0 0 = true)
  · exact g127B8
  · exact g127B9
  · exact g127B10
  · exact g127B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127G : graphValid g127 (boundsBefore K126) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low127 : Lower true (varsX 127) (graphGoal 127) 12 := lower_forest (g:=g127) (i:=0) (hints:=4146) (before_sound K126 V126) g127G g127T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem restricted : Lower true sevenInputs graph 12 := by
  have e : graphGoal 127 = graph := by decide +kernel
  rw [← e]
  exact low127

theorem excludesEleven : Impossible true graph 11 sevenInputs.toFinset := by
  intro k small run
  have steps := list_run run sevenInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (sevenInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := restricted q bank built hit
  omega

end PEqualNP.Outside.L_meta_122992.SmallBody

namespace PEqualNP.Outside.L_meta_122992.SmallResult

theorem noSavings : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fit _ correct
  exact PEqualNP.Outside.L_meta_122992.SmallBody.replaceShort PEqualNP.Outside.L_meta_122992.SmallBody.excludesEleven gates o fit correct

end PEqualNP.Outside.L_meta_122992.SmallResult

namespace PEqualNP.Outside.L_meta_122992.TwinLift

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

def ren (i : Nat) : Nat := if i < 7 then ([4, 3, 2, 5, 6, 8, 7] : List ℕ).getD i 0 else i + 2

def merged (x : Fin 8 → Bool) : Fin 7 → Bool := ![x 4, x 3, x 2, x 5, x 6, x 0 || x 1, x 7]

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

end PEqualNP.Outside.L_meta_122992.TwinLift

namespace PEqualNP.Outside.L_meta_122992.Elim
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

end PEqualNP.Outside.L_meta_122992.Elim

namespace PEqualNP.Outside.L_meta_122992.Permute
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity TwinLift

def reorder (y : Fin 8 → Bool) : Fin 8 → Bool := ![y 5, y 7, y 2, y 1, y 0, y 3, y 4, y 6]
def perm (i : ℕ) : ℕ := if i < 8 then ([5, 7, 2, 1, 0, 3, 4, 6] : List ℕ).getD i 0 else i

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

end PEqualNP.Outside.L_meta_122992.Permute

namespace PEqualNP.Outside.L_meta_122992.Target

def edge {n : ℕ} (es : List ℕ) (x : Fin n → Bool) := decide (∃ i < es.length / 2,
    (List.ofFn x).getD (es.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (es.getD (2 * i + 1) 0) false = true)
def graph7 : (Fin 7 → Bool) → Bool := edge [0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6]
def graph8 : (Fin 8 → Bool) → Bool := edge [0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7]
def standard (x : Fin 8 → Bool) : Bool := graph8 (Permute.reorder x)

theorem dep : ∃ x : Fin 8 → Bool, standard (Function.update x (Fin.last 7) (!x (Fin.last 7))) ≠ standard x :=
  ⟨fun i => decide (i = 0), by decide +kernel⟩

theorem nonconst : ∃ y y' : Fin 7 → Bool,
    standard (Fin.snoc y false) ≠ standard (Fin.snoc y' false) :=
  ⟨fun _ => false, fun i => decide (i = 0 ∨ i = 2), by decide +kernel⟩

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
end PEqualNP.Outside.L_meta_122992.Target

open PEqualNP.Outside.L_meta_122992 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_122992 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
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
